//! Code a build leaves out (`docs/fx26.md`, "Code only tests run", "Code
//! only proofs see"; `TODO.md` §362): `(tempest e …)`, which `fixpt test`
//! runs, and `(ghost e …)`, which nothing runs. `fixpt verify` proves a
//! program with both kept in (`docs/research/verified-specs.md`, §4). So
//! what either does must make no difference to the code around it:
//!
//! - what it does ([`Checker::marked_kept`]): it may read and allocate
//!   anywhere, and write its own regions alone, those named `@tempest` or
//!   `@tempest/…`, `@ghost` or `@ghost/…`. No other write, no jump, wait,
//!   message, I/O or loop;
//! - who sees it: a variable whose type has storage at such a region is
//!   named only in code of its kind; a test's own, in `ghost` code too. So
//!   other code has no way to a cell such code writes: each way starts from
//!   a variable.
//!
//! Such code is where its mark ([`Kind::mark`]) is bound: the parser binds
//! it around each body, and a program cannot write it. As the FX-26
//! checker's, in `check-close.fx`.

use crate::ast::*;
use crate::check::Checker;
use crate::error::{FxError, R};
use crate::logic::Formula;

/// The code a build leaves out: a test's own, or a proof's.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Tempest,
    Ghost,
}

/// Which of it is kept, to run or to be proved.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Kept {
    /// A build's: none.
    None,
    /// `fixpt test`'s: `tempest` code.
    Tempest,
    /// `fixpt verify`'s: both.
    Both,
}

impl Kind {
    /// The form's name, and its regions', less the `@`.
    pub(crate) fn word(self) -> &'static str {
        match self {
            Kind::Tempest => "tempest",
            Kind::Ghost => "ghost",
        }
    }

    /// The variable bound in its code.
    pub(crate) fn mark(self) -> &'static str {
        match self {
            Kind::Tempest => "§tempest",
            Kind::Ghost => "§ghost",
        }
    }

    pub(crate) fn kept(self, kept: Kept) -> bool {
        kept >= if self == Kind::Tempest { Kept::Tempest } else { Kept::Both }
    }

    /// Whose region `name` is, if one of these.
    pub(crate) fn of(name: &str) -> Option<Kind> {
        [Kind::Tempest, Kind::Ghost].into_iter().find(|k| name.strip_prefix('@').and_then(|n| n.strip_prefix(k.word())).is_some_and(|rest| rest.is_empty() || rest.starts_with('/')))
    }
}

impl Checker {
    fn kind_at(&self, r: Region) -> Option<Kind> {
        if let Region::Const(s) = r { Kind::of(self.interner.name(s)) } else { None }
    }

    pub(crate) fn at_ghost(&self, r: Region) -> bool {
        self.kind_at(r) == Some(Kind::Ghost)
    }

    /// The kind of code `e` is the body of, its mark bound around it.
    fn marked_body(&self, e: ExpId) -> Option<Kind> {
        let Exp::Let { bindings, .. } = self.arena.exp_at(e) else { return None };
        let [(n, _)] = &bindings[..] else { return None };
        [Kind::Tempest, Kind::Ghost].into_iter().find(|k| self.interner.name(*n) == k.mark())
    }

    /// Whether what is checked is `k`'s code.
    fn in_marked(&self, k: Kind) -> bool {
        self.interner.get(k.mark()).is_some_and(|m| self.lookup(m).is_some())
    }

    /// `e`, of effect `eff`, held to the two rules above.
    pub(crate) fn marked_kept(&mut self, e: ExpId, eff: &Effect) -> R<()> {
        match self.arena.exp_at(e) {
            // One not kept is compiled as the `#u` beside it.
            Exp::If { test, then, els } if self.marked_body(*then).is_some() && matches!(self.arena.exp_at(*test), Exp::Bool(false)) => {
                self.facts.fx_plain.insert(e, *els);
                Ok(())
            }
            Exp::Let { .. } => {
                let Some(kind) = self.marked_body(e) else { return Ok(()) };
                let bad = eff.0.iter().find(|a| match a {
                    Atom::Read(_) | Atom::Alloc(_) | Atom::Gensym => false,
                    Atom::Write(r) | Atom::Init(r) => self.kind_at(*r) != Some(kind),
                    _ => true,
                });
                let Some(a) = bad else { return Ok(()) };
                let (word, why) = (kind.word(), if kind == Kind::Tempest { "runs only in tests" } else { "never runs" });
                Err(FxError::at(
                    self.arena.span_of(e),
                    format!(
                        "`{word}` code {why}, so it may read, allocate, and write regions `@{word}` and `@{word}/…` alone; this has the effect {}",
                        self.show_effect(&Effect::atom(*a))
                    ),
                ))
            }
            Exp::Var(s) if self.marked_regions.get() && !self.marked_open => {
                let Some(t) = self.lookup(*s) else { return Ok(()) };
                let mut regions = Vec::new();
                self.storage_regions(t, &mut Default::default(), &mut regions);
                let ghost = self.in_marked(Kind::Ghost);
                let seen = |k: Kind| ghost || k == Kind::Tempest && self.in_marked(k);
                let Some((r, k)) = regions.into_iter().rev().find_map(|r| self.kind_at(r).filter(|k| !seen(*k)).map(|k| (r, k))) else { return Ok(()) };
                let (holds, who) = match k {
                    Kind::Tempest => ("a test's own state", "`tempest` code"),
                    Kind::Ghost => ("ghost state", "`ghost` code and specifications"),
                };
                Err(FxError::at(self.arena.span_of(e), format!("`{}` holds {holds}, at `{}`, which only {who} may name", self.interner.name(*s), self.show_region(r))))
            }
            _ => Ok(()),
        }
    }

    /// `f`, of a procedure of parameters `params`, less each conjunct that
    /// reads a ghost cell, which only a proof can say anything of.
    pub(crate) fn less_ghost(&self, f: &Formula<Named>, params: &[TyId]) -> Formula<Named> {
        let ghost = |c: SpecCell| {
            let t = match c {
                SpecCell::Param(i) => params.get(i).copied(),
                SpecCell::Global(g) => self.global_type(g),
            };
            t.is_some_and(|t| matches!(self.arena.get(self.arena.resolve(t)), Ty::Ref(_, r) if self.at_ghost(*r)))
        };
        match f {
            Formula::And(ps) => Formula::And(ps.iter().map(|p| self.less_ghost(p, params)).collect()),
            f if crate::specs::gets(f).iter().any(|(c, _)| ghost(*c)) => Formula::True,
            f => f.clone(),
        }
    }
}
