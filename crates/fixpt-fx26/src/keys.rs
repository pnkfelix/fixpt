//! `(identity-of T)`: how a table compares keys of type `T` (`TODO.md`
//! §317, `docs/fx26.md`, "Identity"), derived from `T` where it is checked.
//!
//! Two keys are one entry by the program's values alone, never by what a
//! compiler shared: an atom by value, as `eqv?` compares (an `int`, a float
//! by its bits, a `char`, `bool`, `symbol` or `keyword`); frozen data (at
//! `const` or `acyclic`) by its structure, a string, `utf8` or bytevector
//! by its contents, a product by its fields, a sum by its tag and value, a
//! list by its elements; a mutable object (a pair, ref, array or i-cell, a
//! string or bytevector at a region) by identity, never at a frozen one:
//! `(identity-of T)` writes the region of each part so compared (`TODO.md`
//! §324), so that a region variable there is never `const`. A procedure, a
//! type variable, an abstract type and the rest are refused.
//!
//! What is derived is the description `fixpt_runtime::eqtable` reads, a
//! constant (its comment says how it is written).

use crate::ast::{D, DVar, Exp, ExpId, Region, Ty, TyId};
use crate::check::{Checker, EqualAs};
use crate::error::{FxError, R};
use crate::heap_syn::Syn;
use fixpt_read::{Num, Span, Sym};

/// The prefix of the component of a module's type that says how its
/// abstract type `t`, declared `#:identity-via-rep`, compares: `%keys-t`, a
/// transparent component, its representation (`TODO.md` §324). A module
/// that has it is one without it too, by width.
pub(crate) const KEYS_PREFIX: &str = "%keys-";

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
    /// A data description's union of atoms, their kinds (`(8 k …)`).
    Kinds(Vec<i64>),
    /// A data description's product, its fields labeled (`(5 (label d) …)`),
    /// as the evaluator's products are and the shape names them.
    Fields(Vec<(Sym, Desc)>),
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
const BY_VALUE: i64 = 1;

/// A data description's atoms (`fixpt_runtime::data`, `TODO.md` §337, 3):
/// each kind its own code, so that decoding gives what the type says.
fn atom_kind(name: &str) -> Option<i64> {
    let kinds = [
        "int", "i8", "u8", "i32", "u32", "i64", "u64", "nat", "f64", "f32", "char", "bool", "false", "unit", "symbol", "keyword", "nil",
    ];
    kinds.iter().position(|k| *k == name).map(|i| 11 + i as i64)
}

/// What a derivation keeps: the types it is inside, outermost first, each
/// with whether a part within it is it again (so it is named by its depth
/// there, as the checker written in FX-26 names it, `k-key-desc`); and the
/// regions of the parts compared by identity.
struct Walk {
    inside: Vec<(TyId, bool)>,
    regions: Vec<Region>,
    /// What is derived for, as its refusals name it.
    what: &'static str,
    /// A data description (`data->bytes`, `bytes->data`): atoms by kind,
    /// no part mutable or abstract.
    data: bool,
}

/// How a mapping's store's forms are written: opened, a layer added,
/// merged, a layer committed.
pub(crate) const STORE_USAGE: [&str; 4] = [
    "`(mmap-mapping-store key-type value-type directory)`",
    "`(mapping-store-add! key-type value-type directory changes removed)`",
    "`(mapping-store-merge! key-type value-type directory)`",
    "`(mapping-store-commit! key-type value-type snapshot changes removed)`",
];

impl Checker {
    /// A call `e` of a data form, `(data->bytes T x)` read as `((proj
    /// %data->bytes T) x)` and the rest: `T`'s data description noted at
    /// the call (`NodeFacts::shown`), which the compilers give it first
    /// (`cellular::run_as`), so that no program writes it (`TODO.md` §358);
    /// none of its parts compared by identity, so no regions written.
    /// `fun` and `args` are the call's; none, if it is no such call. And
    /// the types the `proj` gives, which begin the call's instantiation
    /// (`described_inst`).
    pub(crate) fn identity_of_call(&mut self, e: ExpId, fun: ExpId, args: &[ExpId]) -> R<(Vec<Region>, Vec<TyId>)> {
        let span = self.arena.span_of(fun);
        let none = || Ok((Vec::new(), Vec::new()));
        let Exp::Proj { body, args: ds } = self.arena.exp_at(fun).clone() else { return none() };
        // `(data->bytes T x)` and `(bytes->data T b)` (`TODO.md` §337, 3),
        // read as `((proj %data->bytes T) x)`: `T`'s data description, so.
        // A mapping's file (§337, 5), `((proj %mmap-mapping-file K V)
        // path)`: the pair of `K`'s and `V`'s, `(7 k v)`.
        let name = self.standard_ref(body).map(|s| self.interner.name(s).to_string());
        // Each: its name, whether its description is data's, its shape, how
        // many types and operands it has.
        let (what, data, usage, types, operands) = match name.as_deref() {
            Some("%data->bytes") => ("data->bytes", true, "`(data->bytes type value)`", 1, 1),
            Some("%bytes->data") => ("bytes->data", true, "`(bytes->data type bytes)`", 1, 1),
            Some("%mmap-mapping-file") => ("mmap-mapping-file", true, "`(mmap-mapping-file key-type value-type path)`", 2, 1),
            Some("%mapping->file") => ("mapping->file", true, "`(mapping->file key-type value-type mapping path)`", 2, 2),
            Some("%mmap-mapping-store") => ("mmap-mapping-store", true, STORE_USAGE[0], 2, 1),
            Some("%mapping-store-add!") => ("mapping-store-add!", true, STORE_USAGE[1], 2, 3),
            Some("%mapping-store-merge!") => ("mapping-store-merge!", true, STORE_USAGE[2], 2, 1),
            Some("%mapping-store-commit!") => ("mapping-store-commit!", true, STORE_USAGE[3], 2, 3),
            _ => return none(),
        };
        let mut ts = Vec::new();
        for d in &ds {
            let D::Type(t) = d else { return none() };
            ts.push(self.resolve_selects(*t, span)?);
        }
        if ts.len() != types {
            return none();
        }
        if args.len() != operands {
            return Err(FxError::at(span, usage));
        }
        let mut walk = Walk { inside: Vec::new(), regions: Vec::new(), what, data };
        let mut parts = Vec::new();
        for t in &ts {
            parts.push(self.key_desc(*t, *t, &mut walk, span)?);
        }
        let d = match <[Desc; 2]>::try_from(parts) {
            Ok([k, v]) => Desc::Pair(Box::new(k), Box::new(v)),
            Err(mut one) => one.pop().expect("one type"),
        };
        self.note_keys(e, &d, span);
        if let Some(op) = self.standard_ref(body) {
            self.facts.standard_operator.insert(e, op);
        }
        // Checked again (an `allof`'s body, a binding's): its instantiation
        // made anew (`described_inst`).
        self.facts.insts.remove(&e);
        Ok((walk.regions, ts))
    }

    /// `(identity-of T)`, materialized at `e` (`materialize.rs`): `t`'s
    /// description noted at it, and the regions of the parts compared by
    /// identity, which making it writes (§324), so that a witness never
    /// compares frozen data by identity: where such a region is a
    /// variable, whatever instantiates it `const` writes frozen data, and
    /// is refused.
    pub(crate) fn identity_desc(&mut self, e: ExpId, t: TyId, span: Span) -> R<Vec<Region>> {
        let mut walk = Walk { inside: Vec::new(), regions: Vec::new(), what: "identity-of", data: false };
        let d = self.key_desc(t, t, &mut walk, span)?;
        self.note_keys(e, &d, span);
        Ok(walk.regions)
    }

    /// A described call `e` whose `proj` gave `ts`: its instantiation, for
    /// the verifier (`facts.insts`), those first, then what was inferred
    /// at the call (an inner `poly`'s regions), as `binders_of` orders a
    /// standard operation's binders. A call of a standard operation through
    /// a `proj` is otherwise compiled as a value's.
    pub(crate) fn described_inst(&mut self, e: ExpId, ts: Vec<TyId>) {
        if !self.record_types || ts.is_empty() {
            return;
        }
        let mut inst: Vec<D> = ts.into_iter().map(D::Type).collect();
        inst.extend(self.facts.insts.get(&e).cloned().unwrap_or_default());
        self.facts.insts.insert(e, inst);
    }

    /// Description `d` noted at call `e`, which the compilers give it first
    /// (`NodeFacts::shown`, as `display`'s is): its quote made once
    /// (`Checker::note_described`). The quote.
    fn note_keys(&mut self, e: ExpId, d: &Desc, span: Span) -> ExpId {
        let datum = self.desc_syn(d, span);
        let mut toks = Vec::new();
        self.desc_toks(d, &mut toks);
        self.note_described(e, datum, toks, span)
    }

    /// A call `e` of `%eqv?`, as `(eqv? a b)` is read, `k` the type it is
    /// instantiated at: `k`'s description noted at the call, given first,
    /// as `(identity-of k)`'s (`TODO.md` §358), and made its plan
    /// (`eqv_plans`). Noted as a code fact, so that a body checked again
    /// (an `allof`'s, under each member) is so only where each check finds
    /// it the same; and the call noted as what it runs as (`eqv_as`).
    pub(crate) fn eqv_keys(&mut self, e: ExpId, k: TyId, span: Span) -> R<()> {
        let mut walk = Walk { inside: Vec::new(), regions: Vec::new(), what: "eqv?", data: false };
        let d = self.key_desc(k, k, &mut walk, span)?;
        let q = self.note_keys(e, &d, span);
        self.facts.eqv_plans.insert(q);
        let ran = self.eqv_as(&d, k);
        self.facts.note_equal(e, ran);
        Ok(())
    }

    /// What `eqv?` of values of type `k`, described `d`, runs as (`TODO.md`
    /// §326, 3, as `equal?` does by its operands' types; the FX-26
    /// checker's `k-eqv-as`): compared whole by identity, `eq?`; by value,
    /// `eq?` where every value is an atom equal to itself alone and `=` of
    /// integers (`equal_kind`; a float's bits, a keyword, as itself); a
    /// string's contents `string=?`, a `utf8`'s `utf8=?`, a bytevector's
    /// `bytevector=?`, as `same_whole` compares them. A compound, as itself.
    fn eqv_as(&self, d: &Desc, k: TyId) -> Option<EqualAs> {
        match d {
            Desc::Whole(BY_IDENTITY) => Some(EqualAs::Eq),
            Desc::Whole(BY_VALUE) => self.equal_kind(k).filter(|j| matches!(j, EqualAs::Eq | EqualAs::Int)),
            Desc::Whole(2) => Some(EqualAs::String),
            Desc::Whole(3) => Some(EqualAs::Utf8),
            Desc::Whole(4) => Some(EqualAs::Bytevector),
            _ => None,
        }
    }

    /// The description of keys of type `t`, a part of keys of type `whole`.
    fn key_desc(&mut self, t: TyId, whole: TyId, walk: &mut Walk, span: Span) -> R<Desc> {
        let t = self.arena.resolve(t);
        if let Some(i) = walk.inside.iter().rposition(|(u, _)| *u == t) {
            walk.inside[i].1 = true;
            return Ok(Desc::Name(i as i64));
        }
        let what = walk.what;
        let of = if walk.data { "no bytes hold data of type" } else { "no table compares keys of type" };
        let refused = |c: &Self, why: &str| {
            let (w, p) = (c.show_ty(whole), c.show_ty(t));
            let part = if w == p { String::new() } else { format!(": `{p}` is {why}") };
            let part = if part.is_empty() { format!(", {why}") } else { part };
            Err(FxError::at(span, format!("`{what}`: {of} `{w}`{part}")))
        };
        let frozen = |r: Region| matches!(r, Region::Frozen(..));
        let data = walk.data;
        // A part compared by identity: none in data.
        let identity = |c: &mut Self, walk: &mut Walk, r: Region| -> R<Desc> {
            if walk.data {
                return refused(c, "mutable");
            }
            c.by_identity(r, walk)
        };
        let whole_by = |c: &mut Self, walk: &mut Walk, r: Region, frozen_by: i64| -> R<Desc> {
            if frozen(r) {
                return Ok(Desc::Whole(frozen_by));
            }
            identity(c, walk, r)
        };
        match self.arena.get(t).clone() {
            Ty::Base(s) if data && let Some(k) = atom_kind(self.interner.name(s)) => Ok(Desc::Whole(k)),
            Ty::Nat(z) if data => match z {
                crate::ast::Size::Finite => Ok(Desc::Whole(atom_kind("nat").expect("a kind"))),
                _ => refused(self, "a natural of a size, which no bytes hold yet"),
            },
            Ty::Nil if data => Ok(Desc::Whole(atom_kind("nil").expect("a kind"))),
            Ty::False if data => Ok(Desc::Whole(atom_kind("false").expect("a kind"))),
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
            Ty::Ref(_, r) | Ty::ICell(_, r) | Ty::Array(_, _, r) if !frozen(r) => identity(self, walk, r),
            Ty::Pair(_, _, r, _) if !frozen(r) => identity(self, walk, r),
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
            Ty::Product(fields, _) if data => self.within(t, walk, |c, walk| {
                let ds = fields.iter().map(|(l, f)| Ok((*l, c.key_desc(*f, whole, walk, span)?))).collect::<R<Vec<_>>>()?;
                Ok(Desc::Fields(ds))
            }),
            Ty::Product(fields, _) => self.within(t, walk, |c, walk| {
                let ds = fields.iter().map(|(_, f)| c.key_desc(*f, whole, walk, span)).collect::<R<Vec<_>>>()?;
                Ok(Desc::Product(ds))
            }),
            Ty::Sum(arms, _) => self.within(t, walk, |c, walk| {
                let ds = arms.iter().map(|(tag, a)| Ok((*tag, c.key_desc(*a, whole, walk, span)?))).collect::<R<Vec<_>>>()?;
                Ok(Desc::Sum(ds))
            }),
            // A union of atoms, in data each one's kind.
            Ty::Union(ms) if data => {
                let mut ks = Vec::new();
                for m in ms {
                    match self.key_desc(m, whole, walk, span)? {
                        Desc::Whole(k) if k >= 11 => ks.push(k),
                        _ => return refused(self, "a union of more than atoms"),
                    }
                }
                Ok(Desc::Kinds(ks))
            }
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
            // Abstract: in data, refused, since bytes from outside would make
            // one its own operations never made.
            Ty::Var(_) | Ty::Named { .. } if data => refused(self, "abstract, which bytes may not make"),
            // Abstract, declared `#:identity-via-rep`: as its representation.
            Ty::Var(v) if let Some(&rep) = self.keyed.get(&v) => self.key_desc(rep, whole, walk, span),
            Ty::Named { which, ref args } if args.is_empty() && self.generatives.get(which as usize).is_some_and(|g| g.via_rep) => {
                let rep = self.generatives[which as usize].rep;
                self.key_desc(rep, whole, walk, span)
            }
            Ty::Var(_) => refused(self, "a type variable"),
            Ty::Named { .. } => refused(self, "abstract, or of no comparison yet"),
            _ => refused(self, "of no comparison yet"),
        }
    }

    /// The `define-generative` just made, said `#:identity-via-rep`
    /// (`TODO.md` §324): its values compare as its representation's,
    /// wherever the type is seen; so its representation must be compared,
    /// with no part by identity (whose region an importer would write), and
    /// it must have no parameters (whose own comparisons it would need).
    pub(crate) fn generative_via_rep(&mut self, span: Span) -> R<()> {
        let g = self.generatives.len() - 1;
        if !self.generatives[g].params.is_empty() {
            return Err(FxError::at(span, "`#:identity-via-rep`: a generative type of parameters, not yet"));
        }
        let rep = self.generatives[g].rep;
        self.via_rep_checked(rep, span)?;
        self.generatives[g].via_rep = true;
        Ok(())
    }

    /// A module's abstract type `name`, its variable `var`, said
    /// `#:identity-via-rep`: noted as comparing as `rep`, and the component
    /// its module's type has to say so, `(%keys-name rep)` (`KEYS_PREFIX`),
    /// which each binding of the module reads (`modules.rs`'s
    /// `name_module`, `path_opened`).
    pub(crate) fn abs_via_rep(&mut self, name: Sym, var: DVar, rep: TyId, span: Span) -> R<(Sym, TyId)> {
        if matches!(self.arena.get(rep), Ty::Lam { .. }) {
            return Err(FxError::at(span, "`#:identity-via-rep`: a generative type of parameters, not yet"));
        }
        self.via_rep_checked(rep, span)?;
        self.keyed.insert(var, rep);
        let key = self.interner.intern(&format!("{KEYS_PREFIX}{}", self.interner.name(name)));
        Ok((key, rep))
    }

    /// The abstract types `abs` of a module's type, renamed `fresh` for a
    /// binding of it, its components `descs` already renamed: each one said
    /// `#:identity-via-rep` noted as comparing as its component says.
    pub(crate) fn keyed_renamed(&mut self, abs: &[(Sym, DVar)], fresh: &[DVar], descs: &[(Sym, TyId)]) {
        for ((a, _), w) in abs.iter().zip(fresh) {
            let key = format!("{KEYS_PREFIX}{}", self.interner.name(*a));
            if let Some((_, t)) = descs.iter().find(|(d, _)| self.interner.name(*d) == key) {
                self.keyed.insert(*w, *t);
            }
        }
    }

    /// That `rep` is compared, no part by identity.
    fn via_rep_checked(&mut self, rep: TyId, span: Span) -> R<()> {
        let mut walk = Walk { inside: Vec::new(), regions: Vec::new(), what: "#:identity-via-rep", data: false };
        self.key_desc(rep, rep, &mut walk, span)?;
        if !walk.regions.is_empty() {
            return Err(FxError::at(span, "`#:identity-via-rep`: a part compared by identity, not yet (an importer would write its region)"));
        }
        Ok(())
    }

    /// A part at region `r` compared by identity: `r` noted.
    fn by_identity(&mut self, r: Region, walk: &mut Walk) -> R<Desc> {
        if !walk.regions.contains(&r) {
            walk.regions.push(r);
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
            Desc::Sum(arms) | Desc::Fields(arms) => list(if matches!(d, Desc::Sum(_)) { 6 } else { 5 }, out, &|c, out| {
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
            Desc::Kinds(ks) => list(8, out, &|_, out| ks.iter().for_each(|k| out.push(KeyTok::Int(*k)))),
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
            Desc::Sum(arms) | Desc::Fields(arms) => {
                let mut parts = Vec::new();
                for (tag, d) in arms {
                    let tag = Syn::symbol(span, *tag, &self.interner);
                    let d = self.desc_syn(d, span);
                    parts.push(Syn::lst(span, vec![tag, d]));
                }
                list(if matches!(d, Desc::Sum(_)) { 6 } else { 5 }, parts)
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
            Desc::Kinds(ks) => list(8, ks.iter().map(|k| num(*k)).collect()),
        }
    }
}
