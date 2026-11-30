//! `(identity-of T)`: how a table compares keys of type `T` (`TODO.md`
//! §317, `docs/fx26.md`, "Identity"), derived from `T` where it is checked.
//!
//! Two keys are one entry by the program's values alone, never by what a
//! compiler shared: an atom by value, as `eqv?` compares (an `int`, a float
//! by its bits, a `char`, `bool`, `symbol` or `keyword`); frozen data (at
//! `const` or `acyclic`) by its structure, a string, `utf8` or bytevector
//! by its contents, a product by its fields, a sum by its tag and value, a
//! list by its elements; a mutable object (a pair, ref, array or i-cell, a
//! string or bytevector at a region) by identity, at the table's key
//! region, which the table's operations write, so that it is never frozen.
//! Every part so compared is at one region, that one. A procedure, a type
//! variable, an abstract type and the rest are refused.
//!
//! What is derived is the description `fixpt_runtime::eqtable` reads, a
//! constant (its comment says how it is written).

use crate::ast::{D, Exp, ExpId, Region, Ty, TyId};
use crate::check::Checker;
use crate::error::{FxError, R};
use crate::heap_syn::Syn;
use fixpt_read::{Num, Span, Sym};

/// A key's description, as `fixpt_runtime::eqtable` reads it.
enum Desc {
    /// Compared whole: 0 by identity, 1 by value, 2 a string's contents, 3
    /// a `utf8`'s, 4 a bytevector's.
    Whole(i64),
    Product(Vec<Desc>),
    Sum(Vec<(Sym, Desc)>),
    /// A pair or `nil`.
    Pair(Box<Desc>, Box<Desc>),
    /// `d` named `n`, for a `Name(n)` within it.
    Named(i64, Box<Desc>),
    Name(i64),
}

/// A description written out, for the facts the compiler written in FX-26
/// reads (`rust_facts.rs`, `n-keys`): its lists' bounds, integers and
/// symbols, in order.
#[derive(Clone, Debug, PartialEq)]
pub enum KeyTok {
    Open,
    Close,
    Int(i64),
    Sym(String),
}

const BY_IDENTITY: i64 = 0;
/// `(identity k r)`'s generative index (`check::IDENTITY`).
const IDENTITY_INDEX: u32 = 3;
const BY_VALUE: i64 = 1;

/// What a derivation keeps: the types it is inside, outermost first, each
/// with whether a part within it is it again (so it is named by its depth
/// there, as the checker written in FX-26 names it, `k-key-desc`); and the
/// region of the parts compared by identity, with the first such part.
struct Walk {
    inside: Vec<(TyId, bool)>,
    region: Option<(Region, TyId)>,
    /// What is derived for, as its refusals name it.
    what: &'static str,
}

impl Checker {
    /// A call of `(proj %identity-of T)`, as `(identity-of T)` is read:
    /// its operand made `T`'s description, a constant; and, if a part is
    /// compared by identity, the type the call must be, `(identity T r)`,
    /// `r` that part's region, so that a table of it writes that region.
    /// So whatever a program writes there, a witness says what `T` is.
    /// `fun` and `args` are the call's.
    pub(crate) fn identity_of_call(&mut self, fun: ExpId, args: &[ExpId]) -> R<Option<TyId>> {
        let span = self.arena.span_of(fun);
        let (inner, given) = match self.arena.exp_at(fun).clone() {
            Exp::Proj { body, .. } if self.is_identity_of(body) => (fun, None),
            Exp::Proj { body, args: ds } => match self.arena.exp_at(body).clone() {
                Exp::Proj { body: op, .. } if self.is_identity_of(op) => (body, Some(ds)),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let Exp::Proj { args: ds, .. } = self.arena.exp_at(inner).clone() else { return Ok(None) };
        let [D::Type(t)] = &ds[..] else { return Ok(None) };
        let t = self.resolve_selects(*t, span)?;
        let [arg] = args else {
            return Err(FxError::at(span, "`(identity-of type)`"));
        };
        let mut walk = Walk { inside: Vec::new(), region: None, what: "identity-of" };
        let d = self.key_desc(t, t, &mut walk, span)?;
        let datum = self.desc_syn(&d, span);
        let Some(ty) = self.standard_datum() else { unreachable!("`datum` is standard") };
        self.arena.replace_exp(*arg, Exp::Quote { datum: crate::heap_syn::Form::new(datum), ty });
        let mut toks = Vec::new();
        self.desc_toks(&d, &mut toks);
        self.facts.keys.insert(*arg, toks);
        match (walk.region, given) {
            // Its region the part's: what the call is checked as, solving
            // the region binder, so that the tree keeps the shape both
            // parsers gave it (`ids.rs` numbers it so).
            (Some((r, _)), None) => Ok(Some(self.arena.ty(Ty::Named { which: IDENTITY_INDEX, args: vec![D::Type(t), D::Region(r)] }))),
            (Some((r, part)), Some(ds)) => match &ds[..] {
                [D::Region(g)] if *g == r => Ok(None),
                _ => Err(FxError::at(span, format!("`identity-of`: `{}` is compared by identity, so the table's keys are at its region", self.show_ty(part)))),
            },
            (None, _) => Ok(None),
        }
    }

    /// A call of `%eqv?`, as `(eqv? a b)` is read, `k` the type it is
    /// instantiated at: its first operand, `w`, made `k`'s description, a
    /// constant, whatever a program wrote there. Noted as a code fact, so
    /// that a body checked again (an `allof`'s, under each member) is so
    /// only where each check finds it the same.
    pub(crate) fn eqv_keys(&mut self, w: ExpId, k: TyId, span: Span) -> R<()> {
        let mut walk = Walk { inside: Vec::new(), region: None, what: "eqv?" };
        let d = self.key_desc(k, k, &mut walk, span)?;
        let datum = self.desc_syn(&d, span);
        let Some(ty) = self.standard_datum() else { unreachable!("`datum` is standard") };
        self.arena.replace_exp(w, Exp::Quote { datum: crate::heap_syn::Form::new(datum), ty });
        let mut toks = Vec::new();
        self.desc_toks(&d, &mut toks);
        self.facts.keys.insert(w, toks);
        Ok(())
    }

    /// Whether `e` names the standard `%identity-of`.
    fn is_identity_of(&self, e: ExpId) -> bool {
        self.standard_ref(e).is_some_and(|s| self.interner.name(s) == "%identity-of")
    }

    /// The description of keys of type `t`, a part of keys of type `whole`.
    fn key_desc(&mut self, t: TyId, whole: TyId, walk: &mut Walk, span: Span) -> R<Desc> {
        let t = self.arena.resolve(t);
        if let Some(i) = walk.inside.iter().rposition(|(u, _)| *u == t) {
            walk.inside[i].1 = true;
            return Ok(Desc::Name(i as i64));
        }
        let what = walk.what;
        let refused = |c: &Self, why: &str| {
            let (w, p) = (c.show_ty(whole), c.show_ty(t));
            let part = if w == p { String::new() } else { format!(": `{p}` is {why}") };
            let part = if part.is_empty() { format!(", {why}") } else { part };
            Err(FxError::at(span, format!("`{}`: no table compares keys of type `{w}`{part}", what)))
        };
        let frozen = |r: Region| matches!(r, Region::Frozen(..));
        let whole_by = |c: &mut Self, walk: &mut Walk, r: Region, frozen_by: i64| -> R<Desc> {
            if frozen(r) {
                return Ok(Desc::Whole(frozen_by));
            }
            c.by_identity(t, r, walk, span)
        };
        match self.arena.get(t).clone() {
            Ty::Base(s) => match self.interner.name(s) {
                "int" | "bool" | "char" | "unit" | "symbol" | "keyword" | "f64" | "f32" | "i8" | "u8" | "i32" | "u32" | "i64" | "u64" => {
                    Ok(Desc::Whole(BY_VALUE))
                }
                "string" => Ok(Desc::Whole(2)),
                "utf8" => Ok(Desc::Whole(3)),
                "bytevector" => Ok(Desc::Whole(4)),
                _ => refused(self, "of no comparison yet"),
            },
            Ty::Nat(_) | Ty::Nil | Ty::False => Ok(Desc::Whole(BY_VALUE)),
            Ty::Named { which: crate::check::STRINGOF_INDEX, args } => match args.first() {
                Some(D::Region(r)) => whole_by(self, walk, *r, 2),
                _ => refused(self, "of no comparison yet"),
            },
            Ty::Named { which: crate::check::BYTEVECTOROF_INDEX, args } => match args.first() {
                Some(D::Region(r)) => whole_by(self, walk, *r, 4),
                _ => refused(self, "of no comparison yet"),
            },
            Ty::Ref(_, r) | Ty::ICell(_, r) | Ty::Array(_, _, r) if !frozen(r) => self.by_identity(t, r, walk, span),
            Ty::Pair(_, _, r, _) if !frozen(r) => self.by_identity(t, r, walk, span),
            Ty::Pair(a, b, _, _) => self.within(t, walk, |c, walk| {
                let a = c.key_desc(a, whole, walk, span)?;
                let b = c.key_desc(b, whole, walk, span)?;
                Ok(Desc::Pair(Box::new(a), Box::new(b)))
            }),
            // A frozen list of `e`: `(9 n (7 e (10 n)))`.
            Ty::NList { elem, .. } => {
                let n = walk.inside.len() as i64;
                walk.inside.push((t, false));
                let e = self.key_desc(elem, whole, walk, span);
                walk.inside.pop();
                let e = e?;
                Ok(Desc::Named(n, Box::new(Desc::Pair(Box::new(e), Box::new(Desc::Name(n))))))
            }
            Ty::Product(fields) => self.within(t, walk, |c, walk| {
                let ds = fields.iter().map(|(_, f)| c.key_desc(*f, whole, walk, span)).collect::<R<Vec<_>>>()?;
                Ok(Desc::Product(ds))
            }),
            Ty::Sum(arms) => self.within(t, walk, |c, walk| {
                let ds = arms.iter().map(|(tag, a)| Ok((*tag, c.key_desc(*a, whole, walk, span)?))).collect::<R<Vec<_>>>()?;
                Ok(Desc::Sum(ds))
            }),
            // A union of atoms: by value, as `eqv?` tells them apart.
            Ty::Union(ms) => {
                for m in ms {
                    if !matches!(self.key_desc(m, whole, walk, span)?, Desc::Whole(BY_VALUE)) {
                        return refused(self, "a union of more than atoms");
                    }
                }
                Ok(Desc::Whole(BY_VALUE))
            }
            Ty::Subr { .. } | Ty::AllOf(_) | Ty::Composable { .. } => refused(self, "a procedure"),
            Ty::Var(_) => refused(self, "a type variable"),
            Ty::Named { .. } => refused(self, "abstract, or of no comparison yet"),
            _ => refused(self, "of no comparison yet"),
        }
    }

    /// A part `t` at region `r` compared by identity: `r` the region of
    /// every such part.
    fn by_identity(&mut self, t: TyId, r: Region, walk: &mut Walk, span: Span) -> R<Desc> {
        match walk.region {
            None => walk.region = Some((r, t)),
            Some((q, first)) if q != r => {
                return Err(FxError::at(
                    span,
                    format!(
                        "`{}`: the parts of a key compared by identity are at one region, and `{}` and `{}` are not",
                        walk.what,
                        self.show_ty(first),
                        self.show_ty(t)
                    ),
                ));
            }
            Some(_) => {}
        }
        Ok(Desc::Whole(BY_IDENTITY))
    }

    /// `f`'s description of compound `t`, named if a part within it is `t`
    /// again.
    fn within(&mut self, t: TyId, walk: &mut Walk, f: impl FnOnce(&mut Self, &mut Walk) -> R<Desc>) -> R<Desc> {
        let n = walk.inside.len() as i64;
        walk.inside.push((t, false));
        let d = f(self, walk);
        let (_, named) = walk.inside.pop().expect("pushed");
        let d = d?;
        Ok(if named { Desc::Named(n, Box::new(d)) } else { d })
    }

    /// `d` written out onto `out`.
    fn desc_toks(&self, d: &Desc, out: &mut Vec<KeyTok>) {
        let list = |head: i64, out: &mut Vec<KeyTok>, rest: &dyn Fn(&Self, &mut Vec<KeyTok>)| {
            out.push(KeyTok::Open);
            out.push(KeyTok::Int(head));
            rest(self, out);
            out.push(KeyTok::Close);
        };
        match d {
            Desc::Whole(c) => out.push(KeyTok::Int(*c)),
            Desc::Product(ds) => list(5, out, &|c, out| ds.iter().for_each(|d| c.desc_toks(d, out))),
            Desc::Sum(arms) => list(6, out, &|c, out| {
                for (tag, d) in arms {
                    out.push(KeyTok::Open);
                    out.push(KeyTok::Sym(c.interner.name(*tag).to_string()));
                    c.desc_toks(d, out);
                    out.push(KeyTok::Close);
                }
            }),
            Desc::Pair(a, b) => list(7, out, &|c, out| {
                c.desc_toks(a, out);
                c.desc_toks(b, out);
            }),
            Desc::Named(n, d) => list(9, out, &|c, out| {
                out.push(KeyTok::Int(*n));
                c.desc_toks(d, out);
            }),
            Desc::Name(n) => list(10, out, &|_, out| out.push(KeyTok::Int(*n))),
        }
    }

    /// `d` as the datum `fixpt_runtime::eqtable` reads.
    fn desc_syn(&mut self, d: &Desc, span: Span) -> Syn {
        let num = |n: i64| Syn::datum(span, crate::heap_syn::V::Number(Num::Int(n)));
        let list = |head: i64, rest: Vec<Syn>| {
            let mut items = vec![num(head)];
            items.extend(rest);
            Syn::lst(span, items)
        };
        match d {
            Desc::Whole(c) => num(*c),
            Desc::Product(ds) => {
                let parts = ds.iter().map(|d| self.desc_syn(d, span)).collect();
                list(5, parts)
            }
            Desc::Sum(arms) => {
                let mut parts = Vec::new();
                for (tag, d) in arms {
                    let tag = Syn::symbol(span, *tag, &self.interner);
                    let d = self.desc_syn(d, span);
                    parts.push(Syn::lst(span, vec![tag, d]));
                }
                list(6, parts)
            }
            Desc::Pair(a, b) => {
                let (a, b) = (self.desc_syn(a, span), self.desc_syn(b, span));
                list(7, vec![a, b])
            }
            Desc::Named(n, d) => {
                let d = self.desc_syn(d, span);
                list(9, vec![num(*n), d])
            }
            Desc::Name(n) => list(10, vec![num(*n)]),
        }
    }
}
