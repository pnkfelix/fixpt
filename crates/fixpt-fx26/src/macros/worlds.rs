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
//! never refusing a macro; and made, unreported, for shadow mode (step 3,
//! `macros/shadow.rs`). The FX-26
//! front end's twin is `macros-worlds.fx`, which says the same, character
//! for character (`tests/macros_both.rs`).

use super::{Atom, Level, Ns, PInfo, STy};
use fixpt_hash::HashMap;
use fixpt_read::{Interner, Sym};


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
    /// The use's descriptions, and whether what their `poly`s bind around a
    /// part is left out (a constructor's) or said not yet (a clause's).
    descs: Vec<Sym>,
    constructor: bool,
    /// Those whose `poly`s' rib a constructor's part left out.
    skipped: Vec<Sym>,
}

impl Worlds {
    fn new(order: &[Sym], exported: &[Sym], descs: Vec<Sym>, constructor: bool) -> Worlds {
        let rank = order.iter().enumerate().map(|(i, s)| (*s, (!exported.contains(s), i))).collect();
        Worlds { edges: vec![None], bound: HashMap::default(), rank, descs, constructor, skipped: Vec::new() }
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
                Level::Rib(atoms) if atoms.iter().any(|a| matches!(a, Atom::Lit(..))) => return Err("a template's own binder in a declared environment".to_string()),
                Level::Rib(atoms) => {
                    let mut syms = Vec::new();
                    for a in atoms.iter() {
                        match a {
                            // What a use's description's `poly`s bind
                            // around a part: a constructor's left out, the
                            // parameter marked (`Said::binding`), the
                            // description given there one with no binder a
                            // part names; a clause's part named by them, a
                            // description of two worlds, not yet
                            // (`CLAUDE_CHOICES.md` 294).
                            Atom::RibOf(s) if self.descs.contains(s) && self.constructor => self.skipped.push(*s),
                            Atom::RibOf(s) if self.descs.contains(s) => return Err(format!("a part in the scope of what `{}`'s `poly`s bind, a use's description: not yet", interner.name(*s))),
                            Atom::Var(s, _, _) | Atom::RibOf(s) => syms.push(*s),
                            Atom::Lit(..) => {}
                        }
                    }
                    syms
                }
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

/// Signature `t` with its words, `(literal else)` and trailmarks (by name,
/// the expander having matched them by binding), `()` where a pattern
/// for it is read (`pattern_text`): a constructor writes them itself, and
/// takes nothing for them. Not inside its parts, whose families keep them.
pub(crate) fn words_out(t: &STy) -> STy {
    match t {
        STy::Pair(a, d) => STy::Pair(std::rc::Rc::new(words_out(a)), std::rc::Rc::new(words_out(d))),
        STy::Import(s, b) => STy::Import(std::rc::Rc::new(words_out(s)), b.clone()),
        STy::Export(s, b) => STy::Export(std::rc::Rc::new(words_out(s)), b.clone()),
        STy::Literal(_) | STy::Mark(..) => STy::Nil,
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

/// What a clause's or a constructor's translation says: its worlds, its
/// parameters, each a name and its type, its result's type, and the
/// families its types are of, `shape0` the first.
#[derive(Clone)]
pub(crate) struct Said {
    pub(crate) worlds: Vec<String>,
    pub(crate) params: Vec<(String, String)>,
    pub(crate) result: String,
    pub(crate) families: Vec<(String, STy)>,
    /// A clause of a macro whose signature says `defn` and not what a use
    /// defines: its result `(form w0 w0)` says nothing of it.
    pub(crate) open: bool,
    /// Its binders bound nowhere a part is, whose worlds the signature does
    /// not say: a world of its own after the part's, here.
    pub(crate) loose: Vec<String>,
    /// Its groups, each a parameter, `%gN`, and its elements' pattern.
    pub(crate) groups: Vec<(String, String)>,
    /// Its pattern variables placed once at most (no `many`, and an
    /// expression may be in them), each with how many ellipses its
    /// pattern has it under: Herman's count, the elaborator's (problem 4).
    pub(crate) affine: Vec<(String, usize)>,
    /// Its description parameters whose `poly`s bind around another part,
    /// a rib its type leaves out: by their places among its parameters.
    pub(crate) binding: Vec<usize>,
}

/// A list by ellipsis in a clause's pattern, under no other (step 2b, the
/// user's "Okay", 2026-12-18): one value of the signature's family there,
/// a parameter of its own, whose elements' parts are the variables under
/// it. Its type, the environment it is in, those variables, and its
/// element's pattern.
pub(crate) struct Group {
    pub(crate) core: std::rc::Rc<STy>,
    pub(crate) env: Vec<Level>,
    pub(crate) vars: Vec<Sym>,
    pub(crate) elem: crate::heap_syn::Syn,
}

impl Said {
    /// As reported: `(poly ((w0 world) …) (subr pure ((x T) …) R)) shape0 = …`.
    pub(crate) fn text(&self) -> String {
        let worlds = self.worlds.iter().map(|w| format!("({w} world)")).collect::<Vec<_>>().join(" ");
        let params = self.params.iter().map(|(n, t)| format!("({n} {t})")).collect::<Vec<_>>().join(" ");
        let mut out = format!("(poly ({worlds}) (subr pure ({params}) {}))", self.result);
        for (k, (f, _)) in self.families.iter().enumerate() {
            out.push_str(&format!(" shape{k} = {f}"));
        }
        for (g, e) in &self.groups {
            out.push_str(&format!(" {g} = {e} ..."));
        }
        out
    }
}

/// A family's member (step 2b), as [`worlds_with`] says a clause, the
/// family `family` its own type, `shape0`: what it exports chained from a
/// world of its own, apart from the one its parts are in (`let`'s
/// bindings: inits code of the first, binders from the second); or, where
/// its parts are in the scope of what it exports (`lambda`'s formals), from
/// that one. Its type, and the families its parts are of, itself first.
pub(crate) fn member_worlds(order: &[Sym], pvars: &HashMap<Sym, PInfo>, groups: &[Group], family: &STy, declared: Option<&(Vec<Atom>, Vec<Sym>)>, root: Option<Sym>, interner: &Interner) -> Result<Said, String> {
    let made = Made::Part(exports(family));
    let mut families = vec![super::graph::key(family, interner)?];
    match worlds_with(order, pvars, groups, made, declared, root, &mut families, true, true, interner) {
        Err(e) if e.contains("bound at two places") => {
            families.truncate(1);
            worlds_with(order, pvars, groups, made, declared, root, &mut families, false, true, interner)
        }
        r => r,
    }
}

/// A clause's pattern variables, in the order its pattern has them, each
/// with its FX-26 type over the clause's worlds; and what a use makes. Or
/// why not, the first reason found. The families numbered from
/// `families`' on, and, if `separate`, what is exported chained from a
/// world of its own.
#[allow(clippy::too_many_arguments)]
pub(crate) fn worlds_with(order: &[Sym], pvars: &HashMap<Sym, PInfo>, groups: &[Group], made: Made, declared: Option<&(Vec<Atom>, Vec<Sym>)>, root: Option<Sym>, families: &mut Vec<(String, STy)>, separate: bool, constructor: bool, interner: &Interner) -> Result<Said, String> {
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
    // A clause of a description that says what its `poly`s bind, which a
    // definition's value sees: a description of two worlds, not yet
    // (`CLAUDE_CHOICES.md` 294).
    if !constructor && matches!(made, Made::Desc) && declared.is_some_and(|(a, c)| !a.is_empty() || !c.is_empty()) {
        return Err("a description that says what its `poly`s bind, `(desc d …)`: not yet".to_string());
    }
    let descs = order.iter().copied().filter(|s| matches!(&*pvars[s].core, STy::Type)).collect();
    let mut ws = Worlds::new(order, &exported, descs, constructor);
    let start = if separate && matches!(made, Made::Part(true)) {
        ws.edges.push(None);
        1
    } else {
        0
    };
    let after = ws.steps(start, exported, interner)?;
    // Every declared environment's world next, so that each binder's edge
    // is known before its own type is written.
    // A variable under an ellipsis is a part of its group's elements, its
    // world the group's family's, not the clause's.
    let mut at: Vec<usize> = Vec::new();
    for s in order {
        at.push(if pvars[s].depth > 0 { 0 } else { ws.of(&pvars[s].declared, interner)? });
    }
    // The places among the binders (`letrena`'s): each a name a rib binds
    // in both namespaces, a description and a value of it, a sort of its
    // own (`pbinder`), apart from a description's binder (`dbinder`).
    let mut places = Vec::new();
    for s in order {
        places_in(&pvars[s].declared, &mut places);
    }
    for g in groups {
        places_in(&g.env, &mut places);
    }
    if let Some((atoms, _)) = declared {
        places_of(atoms, &mut places);
    }
    let mut params = Vec::new();
    let mut loose = Vec::new();
    for (s, &w) in order.iter().zip(&at) {
        let info = &pvars[s];
        if info.depth > 0 {
            continue;
        }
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
                let sort = match core {
                    STy::Dvar if places.contains(s) => "pbinder",
                    STy::Dvar => "dbinder",
                    _ => "binder",
                };
                match ws.bound.get(s) {
                    Some(&(f, t)) if info.depth == 0 => format!("({sort} {} {})", ws.name(f), ws.name(t)),
                    Some(&(f, t)) => format!("({sort}s {} {})", ws.name(f), ws.name(t)),
                    // Bound nowhere a part is: a world of its own after it.
                    None => {
                        let after = ws.step(w, *s, interner)?;
                        loose.push(interner.name(*s).to_string());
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
            // A definition: from its world to what it exports's, if a
            // level binds it (a `begin`'s, each after the one before).
            STy::Defn => match ws.bound.get(s) {
                Some(&(f, t)) => format!("(form {} {})", ws.name(f), ws.name(t)),
                None => format!("(form {here} {here})"),
            },
            STy::Rules => return Err(format!("`{}` is a transformer a template writes: not yet", interner.name(*s))),
            STy::Item => return Err(format!("`{}` is a module's item: not yet", interner.name(*s))),
            STy::Typed(..) => return Err(format!("`{}` is a typed hole: not yet", interner.name(*s))),
            // A part of a compound shape: a family of its own, by its shape,
            // at its world; and, if it exports, the worlds its binders take
            // the one it is bound from to (`let`'s bindings: inits code of
            // the first, binders from the second to the third).
            STy::Pair(..) | STy::Union(_) | STy::Mu(..) | STy::Import(..) | STy::Export(..) | STy::Var(_) | STy::Many(_) => {
                let (text, canon) = super::graph::key(core, interner)?;
                let k = match families.iter().position(|f| f.0 == text) {
                    Some(k) => k,
                    None => {
                        families.push((text, canon));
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
        params.push((interner.name(*s).to_string(), t));
    }
    // Each group: its family at the world it is in; and, if it exports,
    // the worlds its binders take that one to, one after another (or, none
    // in scope of a part, a world of its own after it).
    let mut shown = Vec::new();
    for (i, g) in groups.iter().enumerate() {
        let name = format!("%g{i}");
        let here = ws.of(&g.env, interner)?;
        let (text, canon) = super::graph::key(&g.core, interner)?;
        let k = match families.iter().position(|f| f.0 == text) {
            Some(k) => k,
            None => {
                families.push((text, canon));
                families.len() - 1
            }
        };
        let t = if exports(&g.core) {
            let mut edges: Vec<(usize, usize)> = g.vars.iter().filter_map(|v| ws.bound.get(v).copied()).collect();
            edges.sort_unstable();
            edges.dedup();
            let (from, to) = match edges.first() {
                None => {
                    let Some(v) = g.vars.first() else { return Err(format!("`{name}` exports, and has no parts: not yet")) };
                    loose.push(name.clone());
                    (here, ws.step(here, *v, interner)?)
                }
                Some(&(from, _)) => {
                    let mut to = from;
                    for _ in 0..edges.len() {
                        match edges.iter().find(|(f, _)| *f == to) {
                            Some(&(_, t)) => to = t,
                            None => return Err(format!("`{name}`'s binders are not one after another")),
                        }
                    }
                    (from, to)
                }
            };
            format!("(shape{k} {} {} {})", ws.name(here), ws.name(from), ws.name(to))
        } else {
            format!("(shape{k} {})", ws.name(here))
        };
        params.push((name.clone(), t));
        shown.push((name, super::elaborate::shown(g.elem, interner)));
    }
    let result = match made {
        Made::Expr => "(code w0)".to_string(),
        Made::Defn => format!("(form w0 {})", ws.name(after)),
        Made::Desc => "(desc w0)".to_string(),
        Made::Part(true) => format!("(shape0 w0 {} {})", ws.name(start), ws.name(after)),
        Made::Part(false) => "(shape0 w0)".to_string(),
    };
    let open = matches!(made, Made::Defn) && after == 0;
    // Anything with an expression in it, placed twice, runs twice: placed
    // once, unless its signature says `many`, or it is a typed hole of no
    // effect, `pure` (as `Macros::clause` counts it).
    let affine = order
        .iter()
        .filter(|s| {
            let i = &pvars[*s];
            !i.many && !i.hole.as_ref().is_some_and(|h| h.pure(interner)) && !matches!(&*i.core, STy::Bvar | STy::Dvar | STy::Id | STy::Label | STy::Data | STy::Leaf(_) | STy::Type | STy::Kind)
        })
        .map(|s| (interner.name(*s).to_string(), pvars[s].depth))
        .collect();
    let binding = order.iter().enumerate().filter(|(_, s)| ws.skipped.contains(s)).map(|(i, _)| i).collect();
    Ok(Said { worlds: ws.all(), params, result, families: families.clone(), open, loose, groups: shown, affine, binding })
}

/// What a constructor of the library builds (step 2b): a kernel form, a
/// kernel definition, or a family's member, by the family's text and the
/// member's place.
pub(crate) enum Built {
    Form(String),
    Definition(String),
    Member(String, usize),
    /// A use of a macro (`u-m`), its name (`m/i` a choice's member).
    Use(String),
    /// A use of a macro a binder binds (step 2g), of the `i`th signature
    /// among the clause's (`m-macI-use`): its signature `(bvar . σ)`, the
    /// binder at its head.
    Mac(usize),
}

/// One constructor of the library: what it builds, its signature (its
/// words kept), and its translation.
pub(crate) struct Entry {
    pub(crate) built: Built,
    pub(crate) sig: STy,
    pub(crate) said: Said,
}

/// The family of lists of descriptions, by its text: a description written
/// with parts is one, made a description (`m-famK-desc`).
pub(crate) const DESCS: &str = "(mu (oneof () (type . #0)))";

/// The types each world-indexed kind of syntax is, sealed, over what the
/// expansion is made of: its name, how many worlds it takes, and what it is.
pub(crate) const SORTS: [(&str, usize, &str); 8] = [
    ("code", 1, "datum"),
    ("lambda-code", 1, "datum"),
    ("ident", 1, "datum"),
    ("desc", 1, "datum"),
    ("binder", 2, "symbol"),
    ("dbinder", 2, "symbol"),
    ("pbinder", 2, "symbol"),
    ("form", 2, "datum"),
];

/// A type as written in a translation, read: a word, or a list.
pub(crate) enum Tree {
    Word(String),
    List(Vec<Tree>),
}

pub(crate) fn tree(text: &str) -> Tree {
    fn go(toks: &[String], at: &mut usize) -> Tree {
        let t = &toks[*at];
        *at += 1;
        if t != "(" {
            return Tree::Word(t.clone());
        }
        let mut items = Vec::new();
        while toks[*at] != ")" {
            items.push(go(toks, at));
        }
        *at += 1;
        Tree::List(items)
    }
    let toks: Vec<String> = text.replace('(', " ( ").replace(')', " ) ").split_whitespace().map(str::to_string).collect();
    go(&toks, &mut 0)
}

/// Whether a part of syntax type `t` is data alone: literals, `()`,
/// trailmarks, labels and data, and pairs and choices of them; no binder,
/// expression, description or definition, and nothing it exports.
pub(crate) fn data_only(t: &STy) -> bool {
    match t {
        STy::Data | STy::Nil | STy::Leaf(_) | STy::Literal(_) | STy::Mark(..) | STy::Label | STy::Kind | STy::Var(_) => true,
        STy::Pair(a, d) => data_only(a) && data_only(d),
        STy::Mu(s, _) | STy::Many(s) => data_only(s),
        STy::Union(ms) => ms.iter().all(|m| data_only(m)),
        _ => false,
    }
}

/// Whether a part of type `w` is a datum to the library: a label, a kind,
/// data, or a literal of any kind (`CLAUDE_CHOICES.md` 292), whose kind is
/// the walk's to check, not binding shape.
pub(crate) fn datum_type(w: &str) -> bool {
    matches!(w, "label" | "kind" | "datum") || crate::macros::Leaf::ALL.iter().any(|l| l.name() == w)
}

/// Type `t` of a translation, `families` its `shapeK`s by text, as the
/// library writes it, `fam` naming a family by text; or why not.
pub(crate) fn lib_type(t: &Tree, families: &[(String, STy)], fam: &dyn Fn(&str) -> String) -> Result<String, String> {
    match t {
        Tree::Word(w) if datum_type(w) => Ok("datum".into()),
        Tree::Word(w) if w == "unit" => Ok("unit".into()),
        Tree::Word(w) => Err(format!("a part of type `{w}`: not yet")),
        Tree::List(items) => {
            let Some(Tree::Word(h)) = items.first() else { return Err("a type with no head".into()) };
            let args: Vec<String> = items[1..].iter().map(|a| match a {
                Tree::Word(w) => w.clone(),
                Tree::List(_) => String::new(),
            }).collect();
            if let Some(k) = h.strip_prefix("shape").and_then(|k| k.parse::<usize>().ok()) {
                let Some((text, _)) = families.get(k) else { return Err(format!("`{h}` is no family")) };
                return Ok(format!("({} {})", fam(text), args.join(" ")));
            }
            if SORTS.iter().any(|(n, _, _)| n == h) || is_mac(h) || is_mref(h) {
                return Ok(format!("(m-{h} {})", args.join(" ")));
            }
            Err(format!("a part of type `{h}`: not yet"))
        }
    }
}

/// Parameter `x` of type `t`, as what the expansion is made of.
fn unsealed(x: &str, t: &Tree, families: &[(String, STy)], fam: &dyn Fn(&str) -> String) -> String {
    match t {
        Tree::List(_) => {
            let lib = lib_type(t, families, fam).unwrap_or_default();
            let inner = lib.trim_start_matches('(').trim_end_matches(')');
            let (h, args) = inner.split_once(' ').unwrap_or((inner, ""));
            format!("((proj down-{h} {args}) {x})")
        }
        Tree::Word(_) => x.to_string(),
    }
}

/// What signature `sig` builds of its parts, `p0`, `p1`, … in order
/// (`pattern_text`'s), each of its type in `params`: pairs, `()` and
/// words as written.
fn built(sig: &STy, said: &Said, k: &mut usize, fam: &dyn Fn(&str) -> String, interner: &Interner) -> String {
    match sig {
        STy::Pair(a, d) => {
            let a = built(a, said, k, fam, interner);
            let d = built(d, said, k, fam, interner);
            format!("(cons {a} {d})")
        }
        STy::Import(s, _) | STy::Export(s, _) => built(s, said, k, fam, interner),
        STy::Nil => "'()".into(),
        STy::Literal(s) | STy::Mark(s, _) => format!("'{}", interner.name(*s)),
        _ => {
            let name = format!("p{k}");
            *k += 1;
            let t = said.params.iter().find(|(n, _)| *n == name).map(|(_, t)| tree(t)).unwrap_or(Tree::Word(String::new()));
            unsealed(&name, &t, &said.families, fam)
        }
    }
}

/// How the library names a family, by its text: `m-famN`, `N` its place
/// among the kernel's families' texts in order (those before `own`); a
/// macro's own, after them, `m-ownN`, by their texts' order.
pub(crate) fn fam_namer(families: &[(String, STy)], own: usize) -> impl Fn(&str) -> String {
    let sorted = |fs: &[(String, STy)]| {
        let mut texts: Vec<String> = fs.iter().map(|(t, _)| t.clone()).collect();
        texts.sort();
        texts
    };
    let (kernel, mine) = (sorted(&families[..own]), sorted(&families[own..]));
    move |t: &str| match kernel.iter().position(|x| x == t) {
        Some(i) => format!("m-fam{i}"),
        None => format!("m-own{}", mine.iter().position(|x| x == t).unwrap_or(usize::MAX)),
    }
}

/// The library (step 2b) as FX-26 text: each sort of syntax and each
/// family a sealed type over what the expansion is made of, and each
/// constructor a definition of its translated type that builds what the
/// transcriber builds. Families are named by their texts' order. Or why a
/// constructor cannot be written yet, each.
pub(crate) fn library(entries: &[Entry], families: &[(String, STy)], interner: &Interner) -> (String, Vec<String>) {
    let fam = fam_namer(families, families.len());
    let mut out = String::from(";; The library of syntax's types and constructors (`macros/worlds.rs`).\n");
    for (n, k, over) in SORTS {
        let ws: String = (0..k).map(|i| format!(" (w{i} type)")).collect();
        out.push_str(&format!("(define-generative (m-{n}{ws}) {over} #:seal up-m-{n} #:unseal down-m-{n})\n"));
    }
    // Worlds said equal, by an eliminator alone, where the datum shows it;
    // and a name the expansion is made of, taken apart.
    out.push_str("(define-generative (m-same (a type) (b type)) unit #:seal up-m-same #:unseal down-m-same)\n");
    out.push_str("(define* m-symbol (subr pure (datum) symbol) (lambda (x) (if (symbol? x) x '|?|)))\n");
    let (part, not) = families_part(entries, families, &fam, interner);
    out.push_str(&part);
    (out, not)
}

/// A macro's own families (those of `families` from `own` on), as the
/// library's are written, their members' constructors `entries`, to stand
/// after the library; or why a constructor cannot be written yet, each.
pub(crate) fn extension(entries: &[Entry], families: &[(String, STy)], own: usize, macs: &[String], interner: &Interner) -> (String, Vec<String>) {
    let fam = fam_namer(families, own);
    let mut out = macs_part(macs);
    let (part, not) = families_part(entries, &families[own..], &fam, interner);
    out.push_str(&part);
    // Each coercion of a family to one that includes it, in their texts' order.
    let mut subs: Vec<String> = coercions(families, own, interner).into_iter().map(|(x, y)| {
        let three = exports(&families.iter().find(|(t, _)| *t == x).expect("found").1);
        let (a, b) = (fam(&x), fam(&y));
        let ws = if three { "(h type) (a type) (b type)" } else { "(h type)" };
        let args = if three { "h a b" } else { "h" };
        format!("(define* {a}-as-{b} (poly ({ws}) (subr pure (({a} {args})) ({b} {args})))\n  (plambda ({ws}) (lambda (v) ((proj up-{b} {args}) ((proj down-{a} {args}) v)))))\n")
    }).collect();
    subs.sort();
    out.push_str(&subs.concat());
    (out, not)
}

/// Said `s`'s parameters `binders` names, each a binder of a macro of a
/// signature (step 2g), typed by it: `(binder a b)` made `(macI a b)`, `I`
/// its signature's place, `index`.
pub(crate) fn mac_typed(s: &mut Said, binders: &[(String, crate::heap_syn::Kept)], index: &dyn Fn(&crate::heap_syn::Kept) -> usize) {
    for (n, t) in s.params.iter_mut() {
        if let Some((_, k)) = binders.iter().find(|(b, _)| b == n)
            && let Some(rest) = t.strip_prefix("(binder ")
        {
            *t = format!("(mac{} {rest}", index(k));
        }
    }
}

/// Each name a rib of environment `levels` binds in both namespaces, a
/// place, onto `out`.
fn places_in(levels: &[Level], out: &mut Vec<Sym>) {
    for l in levels {
        if let Level::Rib(atoms) = l {
            places_of(atoms, out);
        }
    }
}

/// Each name rib `atoms` binds in both namespaces, onto `out`.
fn places_of(atoms: &[Atom], out: &mut Vec<Sym>) {
    for a in atoms {
        if let Atom::Var(s, Ns::Desc, _) = a
            && atoms.iter().any(|b| matches!(b, Atom::Var(t, Ns::Value, _) if t == s))
            && !out.contains(s)
        {
            out.push(*s);
        }
    }
}

/// Whether `h` is a macro binder's sort, `macI` (step 2g).
pub(crate) fn is_mac(h: &str) -> bool {
    h.strip_prefix("mac").is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether `h` is a reference's to a macro binder, `mrefI`, the head of a
/// use of it (step 2g).
pub(crate) fn is_mref(h: &str) -> bool {
    h.strip_prefix("mref").is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
}

/// The sorts of the binders of macros of the clause's signatures `macs`
/// (step 2g), the `i`th `m-macI`, sealed over the binder's name: what
/// defines one (`m-macI-define`, `…/sig`), and a template's own binder
/// made one (`m-own-macI`). Its uses' constructor, `m-macI-use`, is an
/// entry's (`Built::Mac`).
fn macs_part(macs: &[String]) -> String {
    let mut out = String::new();
    for (i, text) in macs.iter().enumerate() {
        let m = format!("m-mac{i}");
        let ab = "(plambda ((a type) (b type))";
        out.push_str(&format!(";; {text}\n(define-generative ({m} (a type) (b type)) symbol #:seal up-{m} #:unseal down-{m})\n"));
        out.push_str(&format!("(define* {m}-define (poly ((a type) (b type)) (subr pure (({m} a b) (m-rules a)) (m-form a b)))\n"));
        out.push_str(&format!("  {ab} (lambda (n r) ((proj up-m-form a b) (cons 'define-syntax (cons ((proj down-{m} a b) n) (cons ((proj down-m-rules a) r) '())))))))\n"));
        out.push_str(&format!("(define* {m}-define/sig (poly ((a type) (b type)) (subr pure (({m} a b) datum (m-rules a)) (m-form a b)))\n"));
        out.push_str(&format!("  {ab} (lambda (n s r) ((proj up-m-form a b) (cons 'define-syntax (cons ((proj down-{m} a b) n) (cons s (cons ((proj down-m-rules a) r) '()))))))))\n"));
        out.push_str(&format!("(define* m-own-mac{i} (poly ((a type) (b type)) (subr pure ((m-own a b)) ({m} a b)))\n  {ab} (lambda (x) ((proj up-{m} a b) ((proj down-m-own a b) x)))))\n"));
        // A use's head: a reference to the binder, of the world a use is
        // at; a binder's own just after it, a template's own binder's
        // wherever in its scope (`m-in`), past a use's binder too, which
        // cannot capture it; and through the template's own binders.
        let r = format!("m-mref{i}");
        out.push_str(&format!("(define-generative ({r} (w type)) symbol #:seal up-{r} #:unseal down-{r})\n"));
        out.push_str(&format!("(define* {m}-ref (poly ((a type) (b type)) (subr pure (({m} a b)) ({r} b)))\n  {ab} (lambda (x) ((proj up-{r} b) ((proj down-{m} a b) x)))))\n"));
        out.push_str(&format!("(define* m-own-mac{i}-ref (poly ((x type) (f type) (w type)) (subr pure ((m-own x f) (m-in f w)) ({r} w)))\n  (plambda ((x type) (f type) (w type)) (lambda (o e) ((proj up-{r} w) ((proj down-m-own x f) o)))))\n"));
        out.push_str(&format!("(define* m-weaken-mref{i} (poly ((a type) (b type)) (subr pure ((m-own a b) ({r} a)) ({r} b)))\n  {ab} (lambda (o x) ((proj up-{r} b) ((proj down-{r} a) x)))))\n"));
        // A use's binder placed past the template's own binders; and what
        // lies after it in the scope of what lies before.
        out.push_str(&format!("(define* m-weaken-mac{i} (poly ((a type) (f type) (b type)) (subr pure ((m-own a f) ({m} a b)) ({m} f b)))\n  (plambda ((a type) (f type) (b type)) (lambda (o x) ((proj up-{m} f b) ((proj down-{m} a b) x)))))\n"));
        out.push_str(&format!("(define* m-in-mac{i} (poly ((f type) (a type) (b type)) (subr pure (({m} a b) (m-in f a)) (m-in f b)))\n  (plambda ((f type) (a type) (b type)) (lambda (x e) ((proj up-m-in f b) ((proj down-m-in f a) e)))))\n"));
    }
    out
}

/// The pairs of families, by their texts, a macro's own (from `own` on)
/// among them, of which the first is included in the second, as a family
/// at the same worlds (`graph::includes`): a value of the one is a value
/// of the other, unsealed and sealed again.
pub(crate) fn coercions(families: &[(String, STy)], own: usize, interner: &Interner) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (i, (a, f)) in families.iter().enumerate() {
        for (j, (b, g)) in families.iter().enumerate() {
            if i != j && (i >= own || j >= own) && exports(f) == exports(g) && super::graph::includes(f, g, interner) {
                out.push((a.clone(), b.clone()));
            }
        }
    }
    out
}

/// Families `families`, each a sealed type, the constructors `entries`,
/// and each family's cast and eliminator.
fn families_part(entries: &[Entry], families: &[(String, STy)], fam: &dyn Fn(&str) -> String, interner: &Interner) -> (String, Vec<String>) {
    let mut texts: Vec<&String> = families.iter().map(|(t, _)| t).collect();
    texts.sort();
    let mut out = String::new();
    for t in &texts {
        let f = &families.iter().find(|(x, _)| x == *t).expect("found").1;
        let ws = if exports(f) { " (h type) (a type) (b type)" } else { " (h type)" };
        let n = fam(t);
        out.push_str(&format!(";; {t}\n(define-generative ({n}{ws}) datum #:seal up-{n} #:unseal down-{n})\n"));
        // A list of descriptions is a description (`elaborate`'s `desc_parts`).
        if *t == DESCS {
            out.push_str(&format!("(define* {n}-desc (poly ((h type)) (subr pure (({n} h)) (m-desc h)))\n  (plambda ((h type)) (lambda (v) ((proj up-m-desc h) ((proj down-{n} h) v)))))\n"));
        }
    }
    let mut defs = Vec::new();
    let mut not = Vec::new();
    for e in entries {
        let (name, head) = match &e.built {
            Built::Form(n) => (format!("k-{n}"), Some(n.split('/').next().unwrap_or(n).to_string())),
            Built::Definition(n) => (format!("kd-{n}"), Some(n.split('/').next().unwrap_or(n).to_string())),
            Built::Member(f, j) => (format!("{}-{j}", fam(f)), None),
            Built::Use(n) => (format!("u-{n}"), Some(n.split('/').next().unwrap_or(n).to_string())),
            Built::Mac(i) => (format!("m-mac{i}-use"), None),
        };
        let params: Result<Vec<String>, String> = e.said.params.iter().map(|(_, t)| lib_type(&tree(t), &e.said.families, &fam)).collect();
        let result = lib_type(&tree(&e.said.result), &e.said.families, &fam);
        let (params, result) = match (params, result) {
            (Ok(p), Ok(r)) => (p, r),
            (Err(why), _) | (_, Err(why)) => {
                not.push(format!("{name}: {why}"));
                continue;
            }
        };
        let body = built(&e.sig, &e.said, &mut 0, &fam, interner);
        let body = match head {
            Some(h) => format!("(cons '{h} {body})"),
            None => body,
        };
        let inner = result.trim_start_matches('(').trim_end_matches(')');
        let (rh, rargs) = inner.split_once(' ').unwrap_or((inner, ""));
        let ws = e.said.worlds.iter().map(|w| format!("({w} type)")).collect::<Vec<_>>().join(" ");
        let names = e.said.params.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>().join(" ");
        defs.push(format!(
            "(define* {name} (poly ({ws}) (subr pure ({}) {result}))\n  (plambda ({ws}) (lambda ({names}) ((proj up-{rh} {rargs}) {body}))))\n",
            params.join(" ")
        ));
    }
    defs.sort();
    not.sort();
    for d in defs {
        out.push_str(&d);
    }
    for t in &texts {
        let members: Vec<&Entry> = {
            let mut ms: Vec<(usize, &Entry)> = entries.iter().filter_map(|e| match &e.built {
                Built::Member(f, j) if f == *t => Some((*j, e)),
                _ => None,
            }).collect();
            ms.sort_by_key(|(j, _)| *j);
            ms.into_iter().map(|(_, e)| e).collect()
        };
        let f = &families.iter().find(|(x, _)| x == *t).expect("found").1;
        out.push_str(&family_tools(&fam(t), exports(f), &members, fam, interner));
    }
    (out, not)
}

/// Type `t` with each world renamed by `m`.
fn renamed(t: &Tree, m: &dyn Fn(&str) -> String) -> Tree {
    match t {
        Tree::Word(w) => Tree::Word(m(w)),
        Tree::List(items) => Tree::List(items.iter().enumerate().map(|(i, x)| if i == 0 { match x {
            Tree::Word(w) => Tree::Word(w.clone()),
            x => renamed(x, m),
        } } else { renamed(x, m) }).collect()),
    }
}

/// Where each part of signature `sig` is in the datum at `at`, in order
/// (`built`'s), and what tells the datum is of it: its pairs, `()`, words
/// and binders where they are.
fn taken_apart(sig: &STy, at: &str, parts: &mut Vec<String>, tests: &mut Vec<String>, interner: &Interner) {
    match sig {
        STy::Pair(a, d) => {
            tests.push(format!("(pair? {at})"));
            taken_apart(a, &format!("(car {at})"), parts, tests, interner);
            taken_apart(d, &format!("(cdr {at})"), parts, tests, interner);
        }
        STy::Import(s, _) | STy::Export(s, _) => taken_apart(s, at, parts, tests, interner),
        STy::Nil => tests.push(format!("(null? {at})")),
        STy::Literal(w) | STy::Mark(w, _) => tests.push(format!("(eq? {at} '{})", interner.name(*w))),
        _ => {
            if matches!(sig, STy::Bvar | STy::Dvar) {
                tests.push(format!("(symbol? {at})"));
            }
            parts.push(at.to_string());
        }
    }
}

/// Family `name`'s cast and eliminator (ellipses, step 2b), its members
/// `members` in order. The cast: a value of the family at worlds said
/// equal (`m-same`) is one at the others. The eliminator: a value taken
/// apart by which member it is, each member's arm given its parts and,
/// where the member's own type repeats a world, that the value's worlds
/// there are one (no refinement in FX-26: said by the library, which
/// alone sees the datum); a world of the member's own a world of the
/// arm's (rank 2).
fn family_tools(name: &str, three: bool, members: &[&Entry], fam: &dyn Fn(&str) -> String, interner: &Interner) -> String {
    let n = if three { 3 } else { 1 };
    let s: Vec<String> = (0..n).map(|k| format!("s{k}")).collect();
    let t: Vec<String> = (0..n).map(|k| format!("t{k}")).collect();
    let binders = |xs: &[String]| xs.iter().map(|x| format!("({x} type)")).collect::<Vec<_>>().join(" ");
    let mut out = String::new();
    let sames: Vec<String> = s.iter().zip(&t).map(|(a, b)| format!("(m-same {a} {b})")).collect();
    let qs: Vec<String> = (0..n).map(|k| format!("q{k}")).collect();
    out.push_str(&format!(
        "(define* {name}-cast (poly ({} {}) (subr pure ({} ({name} {})) ({name} {})))\n  (plambda ({0} {1}) (lambda ({} v) ((proj up-{name} {4}) ((proj down-{name} {3}) v)))))\n",
        binders(&s), binders(&t), sames.join(" "), s.join(" "), t.join(" "), qs.join(" ")
    ));
    let mut arms = Vec::new();
    let mut calls = Vec::new();
    for e in members {
        let Tree::List(r) = tree(&e.said.result) else { return out };
        let mut sigma: Vec<(String, String)> = Vec::new();
        let mut same = Vec::new();
        for (k, w) in r[1..].iter().enumerate() {
            let Tree::Word(w) = w else { return out };
            match sigma.iter().find(|(x, _)| x == w) {
                Some((_, to)) => same.push((s[k].clone(), to.clone())),
                None => sigma.push((w.clone(), s[k].clone())),
            }
        }
        let xs: Vec<(String, String)> = e.said.worlds.iter().filter(|w| !sigma.iter().any(|(x, _)| x == *w)).enumerate().map(|(i, w)| (w.clone(), format!("x{i}"))).collect();
        let named = |w: &str, inst: bool| -> String {
            if let Some((_, to)) = sigma.iter().find(|(x, _)| x == w) {
                return to.clone();
            }
            match xs.iter().find(|(x, _)| x == w) {
                Some(_) if inst => s[0].clone(),
                Some((_, to)) => to.clone(),
                None => w.to_string(),
            }
        };
        let mut params: Vec<String> = same.iter().map(|(a, b)| format!("(m-same {a} {b})")).collect();
        let mut args: Vec<String> = same.iter().map(|(a, b)| format!("((proj up-m-same {a} {b}) #u)")).collect();
        let (mut parts, mut tests) = (Vec::new(), Vec::new());
        taken_apart(&e.sig, "d", &mut parts, &mut tests, interner);
        for ((_, ty), at) in e.said.params.iter().zip(&parts) {
            let arm_ty = renamed(&tree(ty), &|w| named(w, false));
            let Ok(lib) = lib_type(&arm_ty, &e.said.families, fam) else { return out };
            params.push(lib);
            let inst = lib_type(&renamed(&tree(ty), &|w| named(w, true)), &e.said.families, fam).unwrap_or_default();
            args.push(if inst == "datum" {
                at.clone()
            } else if inst == "unit" {
                "#u".into()
            } else {
                let inner = inst.trim_start_matches('(').trim_end_matches(')');
                let (h, ws) = inner.split_once(' ').unwrap_or((inner, ""));
                let over = if matches!(h, "m-binder" | "m-dbinder" | "m-pbinder") { format!("(m-symbol {at})") } else { at.clone() };
                format!("((proj up-{h} {ws}) {over})")
            });
        }
        let sub = format!("(subr e ({}) t)", params.join(" "));
        let xnames: Vec<String> = xs.iter().map(|(_, x)| x.clone()).collect();
        arms.push(if xs.is_empty() { sub } else { format!("(poly ({}) {sub})", binders(&xnames)) });
        let a = format!("a{}", calls.len());
        let f = if xs.is_empty() { a } else { format!("(proj {a} {})", vec![s[0].clone(); xs.len()].join(" ")) };
        let test = if tests.is_empty() { "#t".to_string() } else { format!("(and {})", tests.join(" ")) };
        calls.push((tests.len(), test, format!("({f}{}{})", if args.is_empty() { "" } else { " " }, args.join(" "))));
    }
    // Members tried those of more tests first, else in their order: one
    // whose parts are told apart further (a word where another has an
    // expression) before one it would be taken for; the last untested.
    let mut order: Vec<usize> = (0..calls.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(calls[i].0));
    let Some(&last) = order.last() else { return out };
    let body = order[..order.len() - 1].iter().rev().fold(calls[last].2.clone(), |acc, &i| format!("(if {} {} {acc})", calls[i].1, calls[i].2));
    let anames: Vec<String> = (0..arms.len()).map(|i| format!("a{i}")).collect();
    out.push_str(&format!(
        "(define* {name}-case\n  (poly ({} (t type) (e effect)) (subr e (({name} {}) {}) t))\n  (plambda ({0} (t type) (e effect))\n    (lambda (v {}) (let ((d ((proj down-{name} {1}) v))) {body}))))\n",
        binders(&s), s.join(" "), arms.join(" "), anames.join(" ")
    ));
    out
}
