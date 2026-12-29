//! `(tempest e …)`: code run only in tests (`docs/fx26.md`, "Code only
//! tests run"; `TODO.md` §362). `fixpt test` runs it; anywhere else it is
//! checked and never runs, so what it does must make no difference to the
//! code around it:
//!
//! - what it does ([`Checker::tempest_kept`]): it may read and allocate
//!   anywhere, and write regions named `@tempest` or `@tempest/…`, a
//!   test's own. No other write, no jump, wait, message, I/O or loop;
//! - who sees it: outside tempest code, no variable is named whose type has
//!   storage at such a region. So other code has no way to a cell tempest
//!   code writes: each way starts from a variable.
//!
//! Tempest code is where `§tempest` ([`MARK`]) is bound: the parser binds
//! it around each `tempest`'s body, and a program cannot write it. As the
//! FX-26 checker's, in `check-close.fx`.

use crate::ast::*;
use crate::check::Checker;
use crate::error::{FxError, R};

/// The variable bound in tempest code.
pub(crate) const MARK: &str = "§tempest";

/// Whether region `name` is a test's own.
pub(crate) fn is_tempest(name: &str) -> bool {
    name.strip_prefix("@tempest").is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

impl Checker {
    fn at_tempest(&self, r: Region) -> bool {
        matches!(r, Region::Const(s) if is_tempest(self.interner.name(s)))
    }

    /// Whether `e` is a `tempest`'s body, [`MARK`] bound around it.
    fn is_tempest_body(&self, e: ExpId) -> bool {
        matches!(self.arena.exp_at(e), Exp::Let { bindings, .. } if matches!(&bindings[..], [(n, _)] if self.interner.name(*n) == MARK))
    }

    /// `e`, of effect `eff`, held to the two rules above.
    pub(crate) fn tempest_kept(&mut self, e: ExpId, eff: &Effect) -> R<()> {
        match self.arena.exp_at(e) {
            // One that does not run is compiled as the `#u` beside it.
            Exp::If { test, then, els } if self.is_tempest_body(*then) => {
                if matches!(self.arena.exp_at(*test), Exp::Bool(false)) {
                    self.facts.fx_plain.insert(e, *els);
                }
                Ok(())
            }
            Exp::Let { .. } if self.is_tempest_body(e) => {
                let bad = eff.0.iter().find(|a| match a {
                    Atom::Read(_) | Atom::Alloc(_) | Atom::Gensym => false,
                    Atom::Write(r) | Atom::Init(r) => !self.at_tempest(*r),
                    _ => true,
                });
                match bad {
                    None => Ok(()),
                    Some(a) => Err(FxError::at(
                        self.arena.span_of(e),
                        format!(
                            "`tempest` code runs only in tests, so it may read, allocate, and write regions `@tempest` and `@tempest/…` alone; this has the effect {}",
                            self.show_effect(&Effect::atom(*a))
                        ),
                    )),
                }
            }
            Exp::Var(s) if self.tempest_regions.get() => {
                let Some(t) = self.lookup(*s) else { return Ok(()) };
                let mut regions = Vec::new();
                self.storage_regions(t, &mut Default::default(), &mut regions);
                let Some(r) = regions.into_iter().rev().find(|r| self.at_tempest(*r)) else { return Ok(()) };
                if self.interner.get(MARK).is_some_and(|m| self.lookup(m).is_some()) {
                    return Ok(());
                }
                Err(FxError::at(
                    self.arena.span_of(e),
                    format!("`{}` holds a test's own state, at `{}`, which only `tempest` code may name", self.interner.name(*s), self.show_region(r)),
                ))
            }
            _ => Ok(()),
        }
    }
}
