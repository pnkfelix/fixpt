//! A value made from a type where it is checked, which no program writes
//! (`TODO.md` §360): `Exp::Materialize`, of a kind.
//!
//! Each kind says what is made of the type and what type the value has, a
//! generative type nothing else makes, so that a value of it is one this
//! made: `identity`, how a table compares keys of type `T` (`keys.rs`), an
//! `(identity T)`, writing the region of each part compared by identity
//! (§324); `rep`, how values of type `T` print (`shown.rs`), a `(rep T E)`,
//! `E` the reads printing does; `data`, how data of type `T` is written as
//! bytes (`keys.rs`), a `(datarep T)`.
//!
//! The parsers make a node of each form below, its kind the form's: written
//! of a type (`identity-of`, `rep-of`, the data forms), or of `_`, a type
//! its call tells it (`display`, `write`, `eqv?`). The operations they are
//! given to take the value as an ordinary operand, of its type.
//!
//! What is made is a constant noted at the node (`NodeFacts::shown`), and
//! every machine runs the node as it, `(%identity-of 'd)`: nothing past
//! the node, its fact and that rule says which phase made it.

use crate::ast::{Atom, D, Effect, ExpId, MatKind, Ty, TyId};
use crate::check::Checker;
use crate::error::R;

/// The forms that make a node, each with its kind.
pub(crate) const FORMS: [(&str, MatKind); 13] = [
    ("identity-of", MatKind::Identity),
    ("eqv?", MatKind::Identity),
    ("rep-of", MatKind::Rep),
    ("display", MatKind::Rep),
    ("write", MatKind::Rep),
    ("data->bytes", MatKind::Data),
    ("bytes->data", MatKind::Data),
    ("mapping->file", MatKind::Data),
    ("mmap-mapping-file", MatKind::Data),
    ("mmap-mapping-store", MatKind::Data),
    ("mapping-store-add!", MatKind::Data),
    ("mapping-store-merge!", MatKind::Data),
    ("mapping-store-commit!", MatKind::Data),
];

/// Form `name`'s own name and its kind, if it makes a node.
pub(crate) fn form_of(name: &str) -> Option<(&'static str, MatKind)> {
    FORMS.iter().find(|(f, _)| *f == name).copied()
}

impl Checker {
    /// `Exp::Materialize` `e` of `kind`, of type `ty` as written, or, of
    /// none, the one its call tells it (`told_materialize`).
    pub(crate) fn synth_materialize(&mut self, e: ExpId, kind: MatKind, ty: Option<TyId>, form: &'static str) -> R<(TyId, Effect)> {
        let made = self.materialized(e, kind, ty, form)?;
        // The type it was made at, as an operation's instantiation, for the
        // verifier (`cellular`'s `note_op`): an `allof`'s body's, at each
        // member (`MemberFacts::insts`).
        if self.record_types {
            self.facts.insts.insert(e, vec![D::Type(made.0)]);
        }
        Ok(made)
    }

    fn materialized(&mut self, e: ExpId, kind: MatKind, ty: Option<TyId>, form: &'static str) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let t = match ty {
            Some(ty) => self.resolve_selects(ty, span)?,
            None => match self.told_materialize.get(&e) {
                Some(&t) => t,
                None => return Err(crate::error::FxError::at(span, format!("what `{form}` describes is not known here"))),
            },
        };
        match kind {
            MatKind::Identity => {
                let writes = self.identity_desc(e, form, t, span)?;
                // `eqv?`'s compares and keeps nothing, so writes none, as
                // before it was a node.
                let writes = if form == "eqv?" { Vec::new() } else { writes };
                let made = self.arena.ty(Ty::Named { which: crate::check::IDENTITY_INDEX, args: vec![D::Type(t)] });
                Ok((made, Effect(writes.into_iter().map(Atom::Write).collect())))
            }
            MatKind::Data => {
                self.data_desc(e, form, t, span)?;
                Ok((self.arena.ty(Ty::Named { which: crate::check::DATAREP_INDEX, args: vec![D::Type(t)] }), Effect::pure()))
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
