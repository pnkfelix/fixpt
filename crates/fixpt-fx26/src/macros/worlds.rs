//! One checker for macros, step 2a (`docs/research/macros-one-checker.md`):
//! a clause's pattern variables' types as FX-26 types over worlds, under
//! the user's decision A (2026-12-17): the worlds a use's binders make are
//! unrelated to each other, so code of a world is placed only where that
//! world is wanted, as Herman's "no more and no fewer" has it.
//!
//! Each distinct environment the signature declares around a pattern
//! variable is a world, `w0` the use's. An environment is a list of levels,
//! outermost first; one is the next with a level added, so the worlds form
//! a tree, each edge a level, and each binder of the use is bound on one
//! edge alone: its type `(binder from to)`. A binder found on two edges has
//! no one type, and the clause is not translated.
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
}

/// The worlds of a clause: each an environment, outermost level first, and
/// the world it is inside of (`None`, the use's).
struct Worlds {
    envs: Vec<Vec<Level>>,
    parent: Vec<Option<usize>>,
    /// Each binder of the use, and what binds it: the worlds it is bound
    /// between, and whether a level binds several, gathered by ellipsis.
    bound: HashMap<Sym, (usize, usize)>,
    /// The worlds made inside a level of several binders, one per binder
    /// after the first, as a rib's are chained.
    extra: usize,
}

impl Worlds {
    fn new() -> Worlds {
        Worlds { envs: vec![Vec::new()], parent: vec![None], bound: HashMap::default(), extra: 0 }
    }

    fn name(&self, w: usize) -> String {
        format!("w{w}")
    }

    /// The world of environment `env` (innermost first, as declared), made
    /// with every world outside it if new.
    fn of(&mut self, env: &[Level], interner: &Interner) -> Result<usize, String> {
        let outer_first: Vec<Level> = env.iter().rev().cloned().collect();
        let mut at = 0;
        for n in 1..=outer_first.len() {
            let prefix = &outer_first[..n];
            at = match self.envs.iter().position(|e| e[..] == *prefix) {
                Some(w) => w,
                None => {
                    let w = self.envs.len();
                    self.envs.push(prefix.to_vec());
                    self.parent.push(Some(at));
                    self.edge(at, w, &prefix[n - 1], interner)?;
                    w
                }
            };
        }
        Ok(at)
    }

    /// What the level from world `from` to world `to` binds.
    fn edge(&mut self, from: usize, to: usize, level: &Level, interner: &Interner) -> Result<(), String> {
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
        // A binder in both namespaces (a place, a description and a value
        // of it) is one binding: each name once, as first found.
        let mut syms = syms;
        let mut seen = Vec::new();
        syms.retain(|s| if seen.contains(s) { false } else { seen.push(*s); true });
        // Several in one level: chained, each after the one before.
        let mut at = from;
        for (i, s) in syms.iter().enumerate() {
            let next = if i + 1 == syms.len() {
                to
            } else {
                self.extra += 1;
                1_000_000 + self.extra
            };
            if self.bound.get(s).is_some_and(|&ft| ft != (at, next)) {
                return Err(format!("`{}` is bound at two places of the declared environments", interner.name(*s)));
            }
            self.bound.insert(*s, (at, next));
            at = next;
        }
        Ok(())
    }

    fn world_name(&self, w: usize) -> String {
        if w >= 1_000_000 {
            format!("v{}", w - 1_000_000)
        } else {
            self.name(w)
        }
    }

    /// Every world named, the use's first.
    fn all(&self) -> Vec<String> {
        let mut out: Vec<String> = (0..self.envs.len()).map(|w| self.name(w)).collect();
        let mut chained: Vec<usize> = self.bound.values().flat_map(|&(f, t)| [f, t]).filter(|&w| w >= 1_000_000).collect();
        chained.sort_unstable();
        chained.dedup();
        out.extend(chained.into_iter().map(|w| self.world_name(w)));
        out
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

/// A pattern for a kernel form's signature `t` (step 2b): its pairs, `()`
/// and words as written, and each other part a pattern variable, `p0`, `p1`,
/// … in order from `k`, so that the form's constructor has a parameter per
/// part. Annotations stay in the signature the pattern is aligned with.
pub(crate) fn pattern_text(t: &STy, interner: &Interner, k: &mut usize) -> String {
    match t {
        STy::Pair(a, d) => {
            let a = pattern_text(a, interner, k);
            let d = pattern_text(d, interner, k);
            format!("({a} . {d})")
        }
        STy::Import(s, _) | STy::Export(s, _) => pattern_text(s, interner, k),
        STy::Nil => "()".into(),
        STy::Literal(s) | STy::Mark(s, _) => interner.name(*s).into(),
        _ => {
            *k += 1;
            format!("p{}", *k - 1)
        }
    }
}

/// A clause's pattern variables, in the order its pattern has them, each
/// with its FX-26 type over the clause's worlds; and what a use makes. Or
/// why not, the first reason found.
pub(crate) fn clause_worlds(order: &[Sym], pvars: &HashMap<Sym, PInfo>, made: Made, interner: &Interner) -> Result<String, String> {
    let mut ws = Worlds::new();
    // Every declared environment's world first, so that each binder's edge
    // is known before its own type is written.
    let mut at: Vec<usize> = Vec::new();
    for s in order {
        at.push(ws.of(&pvars[s].declared, interner)?);
    }
    let mut params = Vec::new();
    let mut families: Vec<String> = Vec::new();
    for (s, &w) in order.iter().zip(&at) {
        let info = &pvars[s];
        if info.hole.is_some() {
            return Err(format!("`{}` is a typed hole: not yet", interner.name(*s)));
        }
        let mut core: &STy = &info.core;
        while let STy::Many(inner) = core {
            core = inner;
        }
        let here = ws.world_name(w);
        let t = match core {
            STy::Bvar | STy::Dvar => {
                let sort = if matches!(core, STy::Dvar) { "dbinder" } else { "binder" };
                match ws.bound.get(s) {
                    Some(&(f, t)) if info.depth == 0 => format!("({sort} {} {})", ws.world_name(f), ws.world_name(t)),
                    Some(&(f, t)) => format!("({sort}s {} {})", ws.world_name(f), ws.world_name(t)),
                    // Bound nowhere a part is: a world of its own after it.
                    None => {
                        ws.extra += 1;
                        let after = 1_000_000 + ws.extra;
                        ws.bound.insert(*s, (w, after));
                        format!("({sort} {here} {})", ws.world_name(after))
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
            // at its world, and to the world it exports to if it does.
            STy::Pair(..) | STy::Union(_) | STy::Mu(..) | STy::Import(..) | STy::Export(..) | STy::Var(_) | STy::Many(_) => {
                let text = sty_text(core, interner);
                let k = match families.iter().position(|f| *f == text) {
                    Some(k) => k,
                    None => {
                        families.push(text);
                        families.len() - 1
                    }
                };
                match ws.bound.get(s) {
                    Some(&(f, t)) => format!("(shape{k} {} {})", ws.world_name(f), ws.world_name(t)),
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
        Made::Expr => "(code w0)",
        Made::Defn => "(form w0 w0)",
        Made::Desc => "(desc w0)",
    };
    let worlds = ws.all().into_iter().map(|w| format!("({w} world)")).collect::<Vec<_>>().join(" ");
    let mut out = format!("(poly ({worlds}) (subr pure ({}) {result}))", params.join(" "));
    for (k, f) in families.iter().enumerate() {
        out.push_str(&format!(" shape{k} = {f}"));
    }
    Ok(out)
}
