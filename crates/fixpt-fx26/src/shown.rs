//! `(display e)` and `(write e)` (`TODO.md` §357): how a value of the type
//! `T` the call is instantiated at is printed, derived from `T` where it is
//! checked, as `eqv?`'s operands' type is described (`keys.rs`).
//!
//! What is printed depends on the value and on the labels of its type,
//! never on a binder's name: reader data as Scheme writes it, by the
//! runtime's writer; a sum, a product, a tuple as the expression that makes
//! it; a box `#<ref v>`, an array `#(v …)`; a procedure `#<procedure>`, a
//! module `#<module>`; a value of a type a module made abstract, outside
//! it, `#<t>`, `t` the label the module declares, and of a generative type
//! `#<name>`; a value of a type variable `#<?>`.
//!
//! The description is a datum, which `fixpt_runtime::show` and the
//! evaluator written in FX-26 (`eval-show.fx`) read: `1` a value written
//! whole by the runtime's writer (`write` or `display`), its type reader
//! data; `(2 name)` one shown `#<name>`; `(5 (label d) …)` a product, its
//! fields in order, a tuple's labels `1` to `n`; `(6 (tag d) …)` a sum;
//! `(7 a d)` a pair, or `nil`; `(9 n d)` names `d` `n`, for `(10 n)` within
//! it to stand for; `(11 d)` a box; `(12 d)` an array; `(14)` reader data
//! of a union (`datum`, `(datumof r)`), walked: a pair as a list, a vector by
//! its elements, each `(14)`, an atom written whole, so that a cycle in data
//! at a region ends as every other walk does.
//!
//! Printing reads what it prints: each region a part read is at is read by
//! the call (`Atom::Read`), as `car` and `get` read theirs.
//!
//! `(rep-of T)` makes the description a value, a `(rep T E)`, `E` those
//! reads, which `display/type` and `write/type` print by.

use crate::ast::{D, Exp, ExpId, Region, Ty, TyId};
use crate::check::Checker;
use crate::error::R;
use crate::heap_syn::Syn;
use crate::keys::KeyTok;
use fixpt_read::{Num, Span, Sym};

/// A description, as `fixpt_runtime::show` reads it.
enum Shown {
    Whole,
    Opaque(String),
    Product(Vec<(Sym, Shown)>),
    Sum(Vec<(Sym, Shown)>),
    Pair(Box<Shown>, Box<Shown>),
    Named(i64, Box<Shown>),
    Name(i64),
    Box(Box<Shown>),
    Array(Box<Shown>),
    Datum,
}

impl Shown {
    /// Whether what it describes is reader data, which the runtime's
    /// writer writes as this would: written whole, a pair or an array of
    /// such, or the type it is inside (`k-shown-reader?`).
    fn reader(&self) -> bool {
        match self {
            Shown::Whole | Shown::Name(_) | Shown::Datum => true,
            Shown::Pair(a, b) => a.reader() && b.reader(),
            Shown::Array(a) | Shown::Named(_, a) => a.reader(),
            _ => false,
        }
    }
}

/// What a derivation keeps: the types it is inside, outermost first, each
/// with whether a part within it is it again (so it is named by its depth
/// there); and the regions read.
struct Walk {
    inside: Vec<(TyId, bool)>,
    regions: Vec<Region>,
}

/// The atoms the runtime's writer writes as reader data.
const ATOMS: [&str; 18] = [
    "int", "bool", "char", "unit", "symbol", "keyword", "f64", "f32", "i8", "u8", "i32", "u32", "i64", "u64", "string", "utf8", "bytevector", "vector",
];

impl Checker {
    /// A call `e` of the standard `display` or `write`, its operand `arg`
    /// of type `t` as the call is instantiated: `t`'s description, a
    /// quote, made the call's first operand where the compilers run it
    /// (`facts.shown`, `cellular::run_as`), and noted for the compiler
    /// written in FX-26 (`n-shown`). The regions printing it reads.
    pub(crate) fn note_shown(&mut self, e: ExpId, t: TyId, span: Span) -> R<Vec<Region>> {
        let mut walk = Walk { inside: Vec::new(), regions: Vec::new() };
        let d = self.shown_desc(t, &mut walk);
        let datum = self.shown_syn(&d, span);
        let mut toks = Vec::new();
        self.shown_toks(&d, &mut toks);
        self.note_described(e, datum, toks, span);
        Ok(walk.regions)
    }

    /// Call `e` given a description first by the compilers, `datum`, `toks`
    /// written out (`NodeFacts::shown`): `display`'s, `rep-of`'s, and
    /// `identity-of`'s and the rest of `keys.rs` (`TODO.md` §358). Checked
    /// again (an `allof`'s body, under each member): the quote made once
    /// (`shown_quotes`), its description the last. The quote.
    pub(crate) fn note_described(&mut self, e: ExpId, datum: Syn, toks: Vec<crate::keys::KeyTok>, span: Span) -> ExpId {
        let Some(ty) = self.standard_datum() else { unreachable!("`datum` is standard") };
        let q = match self.shown_quotes.get(&e) {
            Some(q) => {
                self.arena.replace_exp(*q, Exp::Quote { datum: crate::heap_syn::Form::new(datum), ty });
                *q
            }
            None => {
                let q = self.arena.exp(span, Exp::Quote { datum: crate::heap_syn::Form::new(datum), ty });
                self.shown_quotes.insert(e, q);
                q
            }
        };
        self.facts.shown.insert(e, (toks, q));
        q
    }

    /// A call `e` of `(proj %rep-of T)`, as `(rep-of T)` is read, on no
    /// operand: `T`'s description noted at the call, as `display`'s is,
    /// which the compilers give it (`cellular::run_as`), so that no program
    /// writes it; its type `(rep T E)`, `E` the reads printing through it
    /// does. None, if it is no such call (another is refused as any call).
    pub(crate) fn rep_of_call(&mut self, e: ExpId, fun: ExpId, args: &[ExpId]) -> R<Option<TyId>> {
        let Exp::Proj { body, args: ds } = self.arena.exp_at(fun).clone() else { return Ok(None) };
        let Some(op) = self.standard_ref(body).filter(|op| self.interner.name(*op) == "%rep-of") else { return Ok(None) };
        let ([D::Type(t)], []) = (&ds[..], args) else { return Ok(None) };
        let span = self.arena.span_of(e);
        let t = self.resolve_selects(*t, span)?;
        let reads = self.note_shown(e, t, span)?;
        self.facts.standard_operator.insert(e, op);
        let eff = crate::ast::Effect(reads.into_iter().map(crate::ast::Atom::Read).collect());
        Ok(Some(self.arena.ty(Ty::Named { which: crate::check::REP_INDEX, args: vec![D::Type(t), D::Effect(eff)] })))
    }

    /// The description of values of type `t`.
    fn shown_desc(&mut self, t: TyId, walk: &mut Walk) -> Shown {
        let t = self.arena.resolve(t);
        if let Some(i) = walk.inside.iter().rposition(|(u, _)| *u == t) {
            walk.inside[i].1 = true;
            return Shown::Name(i as i64);
        }
        let opaque = |s: &str| Shown::Opaque(s.to_string());
        match self.arena.get(t).clone() {
            Ty::Base(s) => {
                let n = self.interner.name(s);
                if ATOMS.contains(&n) || n == "datum" { Shown::Whole } else { Shown::Opaque(n.to_string()) }
            }
            Ty::Nat(_) | Ty::Nil | Ty::False => Shown::Whole,
            Ty::Named { which, args } if which == crate::check::STRINGOF_INDEX || which == crate::check::BYTEVECTOROF_INDEX || crate::check::VIEWS.iter().any(|(_, v)| *v == which) => {
                if let Some(D::Region(r)) = args.first() {
                    self.shown_read(*r, walk);
                }
                Shown::Whole
            }
            // A generative type, never unfolded: by what it shows
            // (`#:show`, `TODO.md` §359), else its declared name.
            Ty::Named { which, .. } => {
                let name = self.generatives.get(which as usize).map_or("?".to_string(), |g| g.show.clone().unwrap_or_else(|| self.interner.name(g.name).to_string()));
                Shown::Opaque(name)
            }
            Ty::Ref(a, r) => {
                self.shown_read(r, walk);
                Shown::Box(Box::new(self.shown_desc(a, walk)))
            }
            Ty::Array(a, _, r) => {
                self.shown_read(r, walk);
                Shown::Array(Box::new(self.shown_desc(a, walk)))
            }
            Ty::Pair(a, b, r, _) => {
                self.shown_read(r, walk);
                self.shown_within(t, walk, |c, walk| {
                    let a = c.shown_desc(a, walk);
                    let b = c.shown_desc(b, walk);
                    Shown::Pair(Box::new(a), Box::new(b))
                })
            }
            // A frozen list of `e`: `(9 n (7 e (10 n)))`.
            Ty::NList { elem, region, .. } => {
                self.shown_read(region, walk);
                let n = walk.inside.len() as i64;
                walk.inside.push((t, false));
                let e = self.shown_desc(elem, walk);
                walk.inside.pop();
                Shown::Named(n, Box::new(Shown::Pair(Box::new(e), Box::new(Shown::Name(n)))))
            }
            Ty::Product(fields, r) => {
                self.shown_read(r, walk);
                self.shown_within(t, walk, |c, walk| Shown::Product(fields.iter().map(|(l, f)| (*l, c.shown_desc(*f, walk))).collect()))
            }
            Ty::Sum(arms, r) => {
                self.shown_read(r, walk);
                self.shown_within(t, walk, |c, walk| Shown::Sum(arms.iter().map(|(l, a)| (*l, c.shown_desc(*a, walk))).collect()))
            }
            // A union: of `nil` and one other, that other's (whose walk
            // prints `nil` as `()`); of reader data (`datum`), written whole.
            Ty::Union(ms) => {
                let ds: Vec<Shown> = ms.iter().map(|m| self.shown_desc(*m, walk)).collect();
                let others: Vec<Shown> = ms.iter().zip(ds).filter(|(m, _)| !matches!(self.arena.get(self.arena.resolve(**m)), Ty::Nil)).map(|(_, d)| d).collect();
                match <[Shown; 1]>::try_from(others) {
                    Ok([d]) => d,
                    Err(ds) if ds.iter().all(Shown::reader) => Shown::Datum,
                    Err(_) => opaque("?"),
                }
            }
            Ty::Subr { .. } | Ty::AllOf(_) | Ty::Composable { .. } | Ty::Poly { .. } => opaque("procedure"),
            Ty::Module { .. } => opaque("module"),
            Ty::ICell(..) => opaque("icell"),
            Ty::PromptTag { .. } => opaque("prompt-tag"),
            Ty::MarkKey(..) => opaque("mark-key"),
            Ty::Place(_) => opaque("place"),
            Ty::Bloblet { .. } => opaque("bloblet"),
            // A type variable or an abstract type given `#:show` (§359):
            // that text. A module's abstract type, outside it: its
            // variable named `m..t` for the binding of the module
            // (`Ty::Module`), shown by the label `t` the module declares,
            // never by a binder's name; a type variable, `?`.
            Ty::Var(v) if let Some(s) = self.arena.show_of(v) => opaque(s),
            Ty::Var(v) => {
                let name = self.interner.name(self.arena.dvar_name(v));
                match name.rsplit_once("..") {
                    Some((_, label)) if !label.is_empty() => opaque(label),
                    _ => opaque("?"),
                }
            }
            _ => opaque("?"),
        }
    }

    /// A read of region `r`, noted.
    /// Frozen data's none: nothing writes it, so reading it is pure, as
    /// `car` of a frozen list is (`TODO.md` §359, found by its test).
    fn shown_read(&mut self, r: Region, walk: &mut Walk) {
        if !matches!(r, Region::Frozen(..)) && !walk.regions.contains(&r) {
            walk.regions.push(r);
        }
    }

    /// `f`'s description of compound `t`, named if a part within it is `t`
    /// again.
    fn shown_within(&mut self, t: TyId, walk: &mut Walk, f: impl FnOnce(&mut Self, &mut Walk) -> Shown) -> Shown {
        let n = walk.inside.len() as i64;
        walk.inside.push((t, false));
        let d = f(self, walk);
        let (_, named) = walk.inside.pop().expect("pushed");
        if named { Shown::Named(n, Box::new(d)) } else { d }
    }

    /// `d` written out onto `out`, for the compiler written in FX-26.
    fn shown_toks(&self, d: &Shown, out: &mut Vec<KeyTok>) {
        let open = |head: i64, out: &mut Vec<KeyTok>| {
            out.push(KeyTok::Open);
            out.push(KeyTok::Int(head));
        };
        match d {
            Shown::Whole => out.push(KeyTok::Int(1)),
            Shown::Opaque(s) => {
                open(2, out);
                out.push(KeyTok::Sym(s.clone()));
                out.push(KeyTok::Close);
            }
            Shown::Product(fs) | Shown::Sum(fs) => {
                open(if matches!(d, Shown::Product(_)) { 5 } else { 6 }, out);
                for (l, f) in fs {
                    out.push(KeyTok::Open);
                    out.push(KeyTok::Sym(self.interner.name(*l).to_string()));
                    self.shown_toks(f, out);
                    out.push(KeyTok::Close);
                }
                out.push(KeyTok::Close);
            }
            Shown::Pair(a, b) => {
                open(7, out);
                self.shown_toks(a, out);
                self.shown_toks(b, out);
                out.push(KeyTok::Close);
            }
            Shown::Named(n, d) => {
                open(9, out);
                out.push(KeyTok::Int(*n));
                self.shown_toks(d, out);
                out.push(KeyTok::Close);
            }
            Shown::Name(n) => {
                open(10, out);
                out.push(KeyTok::Int(*n));
                out.push(KeyTok::Close);
            }
            Shown::Box(e) | Shown::Array(e) => {
                open(if matches!(d, Shown::Box(_)) { 11 } else { 12 }, out);
                self.shown_toks(e, out);
                out.push(KeyTok::Close);
            }
            Shown::Datum => {
                open(14, out);
                out.push(KeyTok::Close);
            }
        }
    }

    /// `d` as the datum `fixpt_runtime::show` reads.
    fn shown_syn(&mut self, d: &Shown, span: Span) -> Syn {
        let num = |n: i64| Syn::datum(span, crate::heap_syn::V::Number(Num::Int(n)));
        let list = |head: i64, rest: Vec<Syn>| {
            let mut items = vec![num(head)];
            items.extend(rest);
            Syn::lst(span, items)
        };
        match d {
            Shown::Whole => num(1),
            Shown::Opaque(s) => {
                let s = self.interner.intern(s);
                list(2, vec![Syn::symbol(span, s, &self.interner)])
            }
            Shown::Product(fs) | Shown::Sum(fs) => {
                let mut parts = Vec::new();
                for (l, f) in fs {
                    let l = Syn::symbol(span, *l, &self.interner);
                    let f = self.shown_syn(f, span);
                    parts.push(Syn::lst(span, vec![l, f]));
                }
                list(if matches!(d, Shown::Product(_)) { 5 } else { 6 }, parts)
            }
            Shown::Pair(a, b) => {
                let (a, b) = (self.shown_syn(a, span), self.shown_syn(b, span));
                list(7, vec![a, b])
            }
            Shown::Named(n, d) => {
                let d = self.shown_syn(d, span);
                list(9, vec![num(*n), d])
            }
            Shown::Name(n) => list(10, vec![num(*n)]),
            Shown::Box(e) => {
                let e = self.shown_syn(e, span);
                list(11, vec![e])
            }
            Shown::Array(e) => {
                let e = self.shown_syn(e, span);
                list(12, vec![e])
            }
            Shown::Datum => list(14, Vec::new()),
        }
    }
}
