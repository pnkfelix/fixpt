//! One checker for macros, step 2a (`docs/research/macros-one-checker.md`):
//! a clause's pattern variables' types as FX-26 types over worlds, under
//! the user's decision A (2026-12-17): the worlds a use's binders make are
//! unrelated to each other, so code of a world is placed only where that
//! world is wanted, as Herman's "no more and no fewer" has it.
//!
//! Each distinct environment the signature declares around a pattern
//! variable has a world, `w0` the use's. An environment is a list of levels,
//! outermost first, and a level a set of binders; its world is reached from
//! `w0` one binder at a time (the user's "Okay", 2026-12-18: a level is a
//! telescope, as higher-order abstract syntax binds), so the worlds form a
//! tree whose edges are single binders, and each binder of the use is bound
//! on one edge alone: its type `(binder from to)`. A binder found on two
//! edges has no one type, and the clause is not translated. Within a level,
//! what a definition exports comes first, so that the world after it, its
//! result's (`(form w0 wE)`), is on the way to its parts' worlds; the rest
//! in the order the pattern has them.
//!
//! Read-only: reported where `FIXPT_MACRO_WORLDS=1`, on standard error,
//! never refusing a macro. The shadow mode (step 3) builds on it. The FX-26
//! front end's twin is `macros-worlds.fx`, which says the same, character
//! for character (`tests/macros_both.rs`).

use super::{Atom, Level, PInfo, STy};
use fixpt_hash::HashMap;
use fixpt_read::{Interner, Sym};

/// Whether the translation is reported (`FIXPT_MACRO_WORLDS=1`, or a
/// caller collecting the reports, `fixpt_runtime::syscall::worlds_collect`).
pub(crate) fn reporting() -> bool {
    fixpt_runtime::syscall::macro_limit("WORLDS") == Ok(1)
}

/// What a macro's uses make.
#[derive(Clone, Copy)]
pub(crate) enum Made {
    Expr,
    Defn,
    Desc,
    /// A member of a family (step 2b): the family's own type, `shape0`,
    /// three-indexed if it exports.
    Part(bool),
}

/// The worlds of a clause, each a binder after the world it is in (`None`,
/// the use's); each binder of the use and the worlds it is bound between;
/// and each binder's rank, by which a level's are ordered: what the clause
/// exports first, then the rest, each in the order the pattern has it.
struct Worlds {
    edges: Vec<Option<(usize, Sym)>>,
    bound: HashMap<Sym, (usize, usize)>,
    rank: HashMap<Sym, (bool, usize)>,
}

impl Worlds {
    fn new(order: &[Sym], exported: &[Sym]) -> Worlds {
        let rank = order.iter().enumerate().map(|(i, s)| (*s, (!exported.contains(s), i))).collect();
        Worlds { edges: vec![None], bound: HashMap::default(), rank }
    }

    fn name(&self, w: usize) -> String {
        format!("w{w}")
    }

    /// The world after binder `s` from world `at`, made if new; refused if
    /// `s` is bound from another.
    fn step(&mut self, at: usize, s: Sym, interner: &Interner) -> Result<usize, String> {
        if let Some(w) = self.edges.iter().position(|e| *e == Some((at, s))) {
            return Ok(w);
        }
        if self.bound.contains_key(&s) {
            return Err(format!("`{}` is bound at two places of the declared environments", interner.name(s)));
        }
        let w = self.edges.len();
        self.edges.push(Some((at, s)));
        self.bound.insert(s, (at, w));
        Ok(w)
    }

    /// The world after binders `syms` from world `at`, in their ranks' order.
    fn steps(&mut self, at: usize, mut syms: Vec<Sym>, interner: &Interner) -> Result<usize, String> {
        syms.sort_by_key(|s| self.rank.get(s).copied().unwrap_or((true, usize::MAX)));
        syms.dedup();
        syms.into_iter().try_fold(at, |w, s| self.step(w, s, interner))
    }

    /// The world of environment `env` (innermost first, as declared).
    fn of(&mut self, env: &[Level], interner: &Interner) -> Result<usize, String> {
        let mut at = 0;
        for level in env.iter().rev() {
            let syms: Vec<Sym> = match level {
                Level::Rib(atoms) => atoms
                    .iter()
                    .map(|a| match a {
                        Atom::Var(s, _, _) | Atom::RibOf(s) => Ok(*s),
                        Atom::Lit(..) => Err("a template's own binder in a declared environment".to_string()),
                    })
                    .collect::<Result<_, _>>()?,
                Level::Cage(s) => vec![*s],
                Level::Earlier(_) => return Err("what earlier repetitions bound: not yet".to_string()),
                Level::Shape(_) => return Err("a module's names (`with`, `include`): not yet".to_string()),
            };
            at = self.steps(at, syms, interner)?;
        }
        Ok(at)
    }

    /// Every world named, the use's first.
    fn all(&self) -> Vec<String> {
        (0..self.edges.len()).map(|w| self.name(w)).collect()
    }
}

/// A syntax type written out, canonically: what names a part's family until
/// families are keyed by their graphs (`macros-one-checker.md`, problem 1).
pub(crate) fn sty_text(t: &STy, interner: &Interner) -> String {
    match t {
        STy::Expr => "expr".into(),
        STy::Lambda => "lambda".into(),
        STy::Bvar => "bvar".into(),
        STy::Id => "id".into(),
        STy::Data => "data".into(),
        STy::Type => "type".into(),
        STy::Label => "label".into(),
        STy::Dvar => "dvar".into(),
        STy::Kind => "kind".into(),
        STy::Defn => "defn".into(),
        STy::Rules => "rules".into(),
        STy::Item => "item".into(),
        STy::Nil => "()".into(),
        STy::Leaf(l) => l.name().into(),
        STy::Literal(s) => format!("(literal {})", interner.name(*s)),
        STy::Mark(s, _) => format!("(trailmark {})", interner.name(*s)),
        STy::Pair(a, d) => format!("({} . {})", sty_text(a, interner), sty_text(d, interner)),
        STy::Import(s, _) => format!("(import {})", sty_text(s, interner)),
        STy::Export(s, _) => format!("(export {})", sty_text(s, interner)),
        STy::Mu(s, _) => format!("(mu {})", sty_text(s, interner)),
        STy::Var(n) => format!("#{n}"),
        STy::Many(s) => format!("(many {})", sty_text(s, interner)),
        STy::Typed(s, _) => format!("(typed {})", sty_text(s, interner)),
        STy::Union(ms) => format!("(oneof {})", ms.iter().map(|m| sty_text(m, interner)).collect::<Vec<_>>().join(" ")),
    }
}

/// Whether syntax type `t` exports, at its top or in each choice's.
pub(crate) fn exports(t: &STy) -> bool {
    match t {
        STy::Export(..) => true,
        STy::Union(ms) => ms.iter().any(|m| exports(m)),
        STy::Mu(s, _) | STy::Import(s, _) | STy::Many(s) => exports(s),
        _ => false,
    }
}

/// Signature `t` with its words, `(literal else)`, `()` where a pattern
/// for it is read (`pattern_text`): a constructor writes them itself, and
/// takes nothing for them. Not inside its parts, whose families keep them.
pub(crate) fn words_out(t: &STy) -> STy {
    match t {
        STy::Pair(a, d) => STy::Pair(std::rc::Rc::new(words_out(a)), std::rc::Rc::new(words_out(d))),
        STy::Import(s, b) => STy::Import(std::rc::Rc::new(words_out(s)), b.clone()),
        STy::Export(s, b) => STy::Export(std::rc::Rc::new(words_out(s)), b.clone()),
        STy::Literal(_) => STy::Nil,
        _ => t.clone(),
    }
}

/// A pattern for a kernel form's signature `t` (step 2b): its pairs and `()`
/// as written, and each other part a pattern variable, `p0`, `p1`,
/// … in order from `k`, so that the form's constructor has a parameter per
/// part. Annotations stay in the signature the pattern is aligned with.
pub(crate) fn pattern_text(t: &STy, k: &mut usize) -> String {
    match t {
        STy::Pair(a, d) => {
            let a = pattern_text(a, k);
            let d = pattern_text(d, k);
            format!("({a} . {d})")
        }
        STy::Import(s, _) | STy::Export(s, _) => pattern_text(s, k),
        STy::Nil => "()".into(),
        _ => {
            *k += 1;
            format!("p{}", *k - 1)
        }
    }
}

/// A clause's pattern variables, in the order its pattern has them, each
/// with its FX-26 type over the clause's worlds; and what a use makes. Or
/// why not, the first reason found.
pub(crate) fn clause_worlds(order: &[Sym], pvars: &HashMap<Sym, PInfo>, made: Made, declared: Option<&(Vec<Atom>, Vec<Sym>)>, root: Option<Sym>, interner: &Interner) -> Result<String, String> {
    worlds_with(order, pvars, made, declared, root, &mut Vec::new(), false, interner)
}

/// A family's member (step 2b), as [`clause_worlds`] says a clause, the
/// family `family` its own type, `shape0`: what it exports chained from a
/// world of its own, apart from the one its parts are in (`let`'s
/// bindings: inits code of the first, binders from the second); or, where
/// its parts are in the scope of what it exports (`lambda`'s formals), from
/// that one. Its type, and the families its parts are of, itself first.
pub(crate) fn member_worlds(order: &[Sym], pvars: &HashMap<Sym, PInfo>, family: &STy, declared: Option<&(Vec<Atom>, Vec<Sym>)>, root: Option<Sym>, interner: &Interner) -> Result<(String, Vec<(String, STy)>), String> {
    let made = Made::Part(exports(family));
    let mut families = vec![(sty_text(family, interner), family.clone())];
    match worlds_with(order, pvars, made, declared, root, &mut families, true, interner) {
        Ok(t) => Ok((t, families)),
        Err(e) if e.contains("bound at two places") => {
            families.truncate(1);
            let t = worlds_with(order, pvars, made, declared, root, &mut families, false, interner)?;
            Ok((t, families))
        }
        Err(e) => Err(e),
    }
}

/// [`clause_worlds`], the families numbered from `families`' on, and, if
/// `separate`, what is exported chained from a world of its own.
#[allow(clippy::too_many_arguments)]
pub(crate) fn worlds_with(order: &[Sym], pvars: &HashMap<Sym, PInfo>, made: Made, declared: Option<&(Vec<Atom>, Vec<Sym>)>, root: Option<Sym>, families: &mut Vec<(String, STy)>, separate: bool, interner: &Interner) -> Result<String, String> {
    // What a use of a macro of definitions defines, its signature says: the
    // world after it is its result's, made first. Or, where the pattern is
    // one part whose shape exports (a `begin`'s definitions), what it does.
    let defines = matches!(made, Made::Defn | Made::Part(true));
    let exported: Vec<Sym> = match (declared, root) {
        (Some((atoms, cages)), _) if defines => atoms.iter().filter_map(|a| match a {
            Atom::Var(s, _, _) | Atom::RibOf(s) => Some(*s),
            Atom::Lit(..) => None,
        }).chain(cages.iter().copied()).collect(),
        (None, Some(r)) if defines && pvars.get(&r).is_some_and(|i| i.depth == 0 && exports(&i.core)) => vec![r],
        _ => Vec::new(),
    };
    let mut ws = Worlds::new(order, &exported);
    let start = if separate && matches!(made, Made::Part(true)) {
        ws.edges.push(None);
        1
    } else {
        0
    };
    let after = ws.steps(start, exported, interner)?;
    // Every declared environment's world next, so that each binder's edge
    // is known before its own type is written.
    let mut at: Vec<usize> = Vec::new();
    for s in order {
        at.push(ws.of(&pvars[s].declared, interner)?);
    }
    let mut params = Vec::new();
    for (s, &w) in order.iter().zip(&at) {
        let info = &pvars[s];
        if info.hole.is_some() {
            return Err(format!("`{}` is a typed hole: not yet", interner.name(*s)));
        }
        let mut core: &STy = &info.core;
        while let STy::Many(inner) = core {
            core = inner;
        }
        let here = ws.name(w);
        let t = match core {
            STy::Bvar | STy::Dvar => {
                let sort = if matches!(core, STy::Dvar) { "dbinder" } else { "binder" };
                match ws.bound.get(s) {
                    Some(&(f, t)) if info.depth == 0 => format!("({sort} {} {})", ws.name(f), ws.name(t)),
                    Some(&(f, t)) => format!("({sort}s {} {})", ws.name(f), ws.name(t)),
                    // Bound nowhere a part is: a world of its own after it.
                    None => {
                        let after = ws.step(w, *s, interner)?;
                        format!("({sort} {here} {})", ws.name(after))
                    }
                }
            }
            STy::Expr => format!("(code {here})"),
            STy::Lambda => format!("(lambda-code {here})"),
            STy::Id => format!("(ident {here})"),
            STy::Type => format!("(desc {here})"),
            STy::Label => "label".into(),
            STy::Kind => "kind".into(),
            STy::Data | STy::Nil => "datum".into(),
            STy::Leaf(l) => l.name().into(),
            STy::Literal(_) | STy::Mark(..) => "unit".into(),
            STy::Defn => format!("(form {here} {here})"),
            STy::Rules => return Err(format!("`{}` is a transformer a template writes: not yet", interner.name(*s))),
            STy::Item => return Err(format!("`{}` is a module's item: not yet", interner.name(*s))),
            STy::Typed(..) => return Err(format!("`{}` is a typed hole: not yet", interner.name(*s))),
            // A part of a compound shape: a family of its own, by its shape,
            // at its world; and, if it exports, the worlds its binders take
            // the one it is bound from to (`let`'s bindings: inits code of
            // the first, binders from the second to the third).
            STy::Pair(..) | STy::Union(_) | STy::Mu(..) | STy::Import(..) | STy::Export(..) | STy::Var(_) | STy::Many(_) => {
                let text = sty_text(core, interner);
                let k = match families.iter().position(|f| f.0 == text) {
                    Some(k) => k,
                    None => {
                        families.push((text, core.clone()));
                        families.len() - 1
                    }
                };
                match ws.bound.get(s) {
                    Some(&(f, t)) => format!("(shape{k} {here} {} {})", ws.name(f), ws.name(t)),
                    None => format!("(shape{k} {here})"),
                }
            }
        };
        // A list of binders by ellipsis is one chain, `binders`; any other
        // part under an ellipsis a list, a level per ellipsis.
        let gathered = usize::from(matches!(core, STy::Bvar | STy::Dvar) && info.depth > 0);
        let t = (gathered..info.depth).fold(t, |t, _| format!("(list-of {t})"));
        params.push(format!("({} {t})", interner.name(*s)));
    }
    let result = match made {
        Made::Expr => "(code w0)".to_string(),
        Made::Defn => format!("(form w0 {})", ws.name(after)),
        Made::Desc => "(desc w0)".to_string(),
        Made::Part(true) => format!("(shape0 w0 {} {})", ws.name(start), ws.name(after)),
        Made::Part(false) => "(shape0 w0)".to_string(),
    };
    let worlds = ws.all().into_iter().map(|w| format!("({w} world)")).collect::<Vec<_>>().join(" ");
    let mut out = format!("(poly ({worlds}) (subr pure ({}) {result}))", params.join(" "));
    for (k, (f, _)) in families.iter().enumerate() {
        out.push_str(&format!(" shape{k} = {f}"));
    }
    Ok(out)
}
