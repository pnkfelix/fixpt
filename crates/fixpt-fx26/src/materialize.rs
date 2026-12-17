//! A value made from a type where it is checked, which no program writes
//! (`TODO.md` §360): `Exp::Materialize`, of a kind.
//!
//! Each kind says what is made of the type and what type the value has, a
//! generative type nothing else makes, so that a value of it is one this
//! made: `identity`, how a table compares keys of type `T` (`keys.rs`), an
//! `(identity T)`, writing the region of each part compared by identity
//! (§324); `rep`, how values of type `T` print (`shown.rs`), a `(rep T E)`,
//! `E` the reads printing does.
//!
//! What is made is a constant noted at the node (`NodeFacts::shown`), and
//! every machine runs the node as it, `(%identity-of 'd)`: nothing past
//! the node, its fact and that rule says which phase made it.

use crate::ast::{Atom, D, Effect, ExpId, MatKind, Ty, TyId};
use crate::check::Checker;
use crate::error::R;

impl Checker {
    /// `Exp::Materialize` `e` of `kind`, of type `ty` as written.
    pub(crate) fn synth_materialize(&mut self, e: ExpId, kind: MatKind, ty: TyId) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let t = self.resolve_selects(ty, span)?;
        match kind {
            MatKind::Identity => {
                let writes = self.identity_desc(e, t, span)?;
                let made = self.arena.ty(Ty::Named { which: crate::check::IDENTITY_INDEX, args: vec![D::Type(t)] });
                Ok((made, Effect(writes.into_iter().map(Atom::Write).collect())))
            }
            MatKind::Rep => {
                let reads = self.note_shown(e, t, span)?;
                let eff = Effect(reads.into_iter().map(Atom::Read).collect());
                let made = self.arena.ty(Ty::Named { which: crate::check::REP_INDEX, args: vec![D::Type(t), D::Effect(eff)] });
                Ok((made, Effect::pure()))
            }
        }
    }
}
