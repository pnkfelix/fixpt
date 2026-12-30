//! Syntax to the kernel.
//!
//! The forms are FX-87's (`docs/fx26.md`, "The kernel"): n-ary forms, binder
//! lists in parentheses — `(plambda ((t type)) …)` — and `@name` for a region
//! constant. The lexical syntax is FX-26's own, `SyntaxProfile::FX26`. `let` and `begin` are derived forms, and `lambda` and `letrec`
//! bodies are implicit `begin`s. A `lambda` parameter may be a bare name, when
//! the `lambda` is checked against a type that says what it is.

use crate::ast::{Arm, ArmBind, Atom, BlobletOp, Conv, D, DVar, Effect, Exp, ExpId, IoKind, Kind, ModItem, Region, RegionForm, Size, Ty, TyId, Variance};
use crate::check::Checker;
use crate::error::{FxError, R};
use crate::heap_syn::{Syn, V};
use fixpt_read::Sym;

/// A fixnum's range, as the heap's (`fixpt_heap::Value::try_fixnum`): an
/// integer literal past it is a bignum, made by arithmetic.
const FIXNUM_MAX: i64 = (1 << 60) - 1;
const FIXNUM_MIN: i64 = -(1 << 60);

/// A type family's body: syntax held in the table it was read in, or, a
/// standard family's (`check::STANDARD_FAMILIES`), its text, read where it
/// is used, in whatever table that checker's syntax is then held (a checker
/// may take a table of its own after the standard ones are defined:
/// `Checker::own_kept`).
#[derive(Clone, Debug)]
pub enum FamilyBody {
    Kept(crate::heap_syn::Kept),
    Text(&'static str),
}

/// What a description name means where it is used.
#[derive(Clone, Debug)]
pub enum DScope {
    Var(DVar, Kind),
    /// A name bound by `dletrec`: a type.
    Rec(TyId),
    /// A name bound by `define-type` with parameters: a type abbreviation
    /// with holes, expanded at each use by parsing its body with the
    /// parameters bound to the descriptions given.
    Abbrev { params: Vec<(Sym, Kind)>, body: FamilyBody },
    /// A region given for an abbreviation's region parameter.
    Region(Region),
    /// A size given for an abbreviation's size parameter.
    SizeVal(Size),
    /// A convention given for an abbreviation's convention parameter.
    ConvVal(Conv),
    /// A name bound by `define-effect`: an effect.
    Eff(crate::ast::Effect),
    /// A name bound by `define-generative`: the `n`th generative type.
    Generative(u32),
    /// A name for a description function: `define-type` of a `dlambda`,
    /// or a type family's parameter of an arrow kind given one.
    Fun(TyId),
    /// A `(with m …)` body's start, under the name `%with`: a type name
    /// bound before it is `m`'s, if `m` gives it (`with_selected`); and,
    /// where the expander wrote what it relied on of `m` (`#:relied`), the
    /// frame that holds it and what is read past it (`withs_reading`).
    With(Sym, Option<usize>),
}

/// A description given a type family, as a key for its knot.
#[derive(Clone, PartialEq, Debug)]
pub enum FamilyArg {
    Ty(TyId),
    Region(Region),
    Eff(crate::ast::Effect),
    Size(Size),
    Conv(Conv),
    Fun(TyId),
}

/// What `(abs (f (name kind) …) type)` is, when it is not.
/// What `placing-in` says of a value it gives that it does not build
/// (`parse_placing_in_form`): it never copies.
pub(crate) const PLACING_NONE: &str = "`placing-in` makes in its place the sums, products and pairs it builds, and this \
     value is not built here: build it here, or pass the place to what builds it";
const ABS_CTOR_USAGE: &str = "an abstract type constructor is `(abs (f (name kind) …) type)`";

/// Where `->*` is not a definition's signature.
const ARROW_STAR_ONLY: &str = "`(->* (param …) result)` is only the type a definition declares (`define`, `define-rec`, `letrec`), \
     its effect found from its `lambda`: here, write `->` or `subr`";

/// The heads of the effect forms `parse_effect_list` reads: as the type
/// forms' names, each read by its name alone in head position, never looked
/// up (`docs/research/typed-macros.md`, "Decided: a template's free
/// description names, one qualified name each").
pub const EFFECT_HEADS: &[&str] = &["read", "write", "alloc", "goto", "comefrom", "await", "init", "send", "receive", "io", "maxeff"];

/// Where a `(modnames …)` may not be written: no value supplies its types.
pub(crate) const MODNAMES_WHERE: &str = "`(modnames …)` names no types: it is written as a `define`'s or `the`'s type, whose value supplies them; here a `moduleof` is needed";

/// The heads of the type forms `parse_type_node` reads, each read by its
/// name alone in head position, `(listof T)`, never looked up: what binds a
/// name of one does not change what the form is.
pub const TYPE_FORMS: &[&str] = &[
    "arrayof", "narrayof", "bloblet", "composable", "dletrec", "icell", "listof", "mark-key", "moduleof", "mu", "nat", "nlist", "oneshot", "pairof", "place",
    "poly", "productof", "prompt-tag", "proves", "ref", "select", "subr", "sumof", "tupleof", "bool", "oneof", "union", "anyof", "allof", "->", "->*", "restrict",
    "modnames",
];

impl Checker {
    /// The `allof` of `members`, each a `subr` or a product (`allof`s among
    /// them already flattened): of `subr`s of one convention, the `allof`;
    /// of products of the same labels in order, the product whose field is
    /// what every member's is, where they are the same, and their `allof`
    /// where not, so that only procedures differ (`logical-types.md` §8.5:
    /// the intersection distributes over products).
    pub(crate) fn allof_of(&mut self, members: &[TyId], span: fixpt_read::Span) -> R<TyId> {
        let products: Vec<(Vec<(Sym, TyId)>, Region)> = members
            .iter()
            .filter_map(|m| match self.arena.get(self.arena.resolve(*m)) {
                Ty::Product(fs, r) => Some((fs.clone(), *r)),
                _ => None,
            })
            .collect();
        if products.is_empty() {
            let conv = |c: &Self, m: TyId| match c.arena.get(m) {
                Ty::Subr { conv, .. } => *conv,
                _ => unreachable!("a subr"),
            };
            if let Some(m) = members.iter().find(|m| conv(self, **m) != conv(self, members[0])) {
                return Err(FxError::at(
                    span,
                    format!("an `allof`'s members have one convention: a {} and a {} do not", self.show_ty(members[0]), self.show_ty(*m)),
                ));
            }
            return Ok(self.arena.ty(Ty::AllOf(members.to_vec())));
        }
        let (first, region) = products[0].clone();
        // The first member that is not a product of the first's labels, at
        // its region.
        let unlike = members.iter().copied().find(|m| match self.arena.get(self.arena.resolve(*m)) {
            Ty::Product(fs, r) => *r != region || fs.len() != first.len() || fs.iter().zip(&first).any(|((l, _), (k, _))| l != k),
            _ => true,
        });
        if let Some(other) = unlike {
            let p0 = members.iter().copied().find(|m| matches!(self.arena.get(self.arena.resolve(*m)), Ty::Product(..))).expect("a product");
            return Err(FxError::at(
                span,
                format!(
                    "an `allof` of products: its members are products of the same labels, in order, at one region, and a {} and a {} are not",
                    self.show_ty(p0),
                    self.show_ty(other)
                ),
            ));
        }
        let mut fields = Vec::new();
        for (i, (l, t0)) in first.iter().enumerate() {
            let at: Vec<TyId> = products.iter().map(|(fs, _)| fs[i].1).collect();
            if at.iter().all(|t| self.same_ty(*t0, *t, &mut Vec::new())) {
                fields.push((*l, *t0));
                continue;
            }
            let mut flat = Vec::new();
            for t in &at {
                let t = self.arena.resolve(*t);
                match self.arena.get(t).clone() {
                    Ty::AllOf(ms) => flat.extend(ms),
                    Ty::Subr { .. } | Ty::Product(..) => flat.push(t),
                    _ => {
                        let other = at.iter().copied().find(|u| !self.same_ty(*t0, *u, &mut Vec::new())).unwrap_or(t);
                        return Err(FxError::at(
                            span,
                            format!(
                                "an `allof`'s members differ at `{}`, a {} and a {}: only procedures, and products of them, may",
                                self.interner.name(*l),
                                self.show_ty(*t0),
                                self.show_ty(other)
                            ),
                        ));
                    }
                }
            }
            fields.push((*l, self.allof_of(&flat, span)?));
        }
        Ok(self.arena.ty(Ty::Product(fields, region)))
    }
}

/// Why a `define-datatype` variant may not be named `form`, a type form,
/// in the datatype `name` (`TODO.md` §190).
pub(crate) fn variant_type_form(form: &str, name: &str) -> String {
    format!("`{form}` is a type form: this would be a variant named `{form}`, not the type; to name a type, write `(define-type {name} ({form} …))`")
}

impl Checker {
    pub(crate) fn name(&self, s: Sym) -> &str {
        self.interner.name(s)
    }

    /// The region `@name` stands for: the constant of that name.
    pub(crate) fn region_constant(&self, sym: Sym) -> Region {
        if crate::tempest::Kind::of(self.interner.name(sym)).is_some() {
            self.marked_regions.set(true);
        }
        Region::Const(sym)
    }

    /// The modules of the `with`s whose bodies `s` is read in since it was
    /// last bound, innermost first: each shadows what `s` was before it.
    fn withs_over(&self, s: Sym) -> Vec<Sym> {
        let hidden = self.hidden.map(|(_, d)| d);
        let mut out = Vec::new();
        if self.with_depth == 0 {
            return out;
        }
        for i in (0..self.dscope.len()).rev() {
            if hidden.is_some_and(|(a, b)| (a..b).contains(&i)) {
                continue;
            }
            match &self.dscope[i] {
                (n, _) if *n == s => break,
                (_, DScope::With(m, _)) => out.push(*m),
                _ => {}
            }
        }
        out
    }

    /// The `with`s description name `s` is read through, innermost first,
    /// as `withs_over`, up to the first whose module the expander found
    /// gives it (`#:relied`), which it is that module's: the `with`s before
    /// it of no such record, whose modules may give it (`with_selected`
    /// falls back through them), and that module. Each `with` with a record
    /// it is read past notes it there, its module's type held not to give
    /// it (`Checker::shape_held`).
    fn withs_reading(&mut self, s: Sym) -> (Vec<Sym>, Option<Sym>) {
        let hidden = self.hidden.map(|(_, d)| d);
        let mut out = Vec::new();
        if self.with_depth == 0 {
            return (out, None);
        }
        for i in (0..self.dscope.len()).rev() {
            if hidden.is_some_and(|(a, b)| (a..b).contains(&i)) {
                continue;
            }
            match &self.dscope[i] {
                (n, _) if *n == s => break,
                (_, DScope::With(m, None)) => out.push(*m),
                (_, DScope::With(m, Some(f))) => {
                    let (m, f) = (*m, *f);
                    let frame = &mut self.arena.withs.frames[f];
                    if frame.0.descs.contains(&s) {
                        return (out, Some(m));
                    }
                    if !frame.1.contains(&s) {
                        frame.1.push(s);
                    }
                }
                _ => {}
            }
        }
        (out, None)
    }

    /// Type name `sym`, read in the bodies of `with`s of modules `withs`
    /// (innermost first): `(select m sym)` of the innermost, which, where
    /// `m` does not give it, is the next's, and so on out to what `sym`
    /// means here otherwise, `outer` (FX-91 §2.3.19: `with` shadows).
    fn with_selected(&mut self, withs: &[Sym], sym: Sym, outer: Option<TyId>) -> TyId {
        let mut t = outer;
        for m in withs.iter().rev() {
            let node = self.arena.ty(Ty::Select(*m, sym));
            self.arena.withs.with_fallback.insert(node, t);
            t = Some(node);
        }
        t.expect("a `with`")
    }

    /// `(f d …)`, `s`, read in the bodies of `with`s of modules `withs`
    /// (innermost first): `((select m f) d …)` of the innermost, which,
    /// where `m` does not give `f`, is the next's, and so on out to what
    /// `s` means here otherwise, `outer`; as `with_selected` for a name.
    fn with_applied(&mut self, s: &Syn, withs: &[Sym], f: Sym, outer: Option<TyId>) -> R<TyId> {
        let args = &self.items(s, "a type")?.to_vec()[1..];
        let mut t = outer;
        for m in withs.iter().rev() {
            let fun = self.arena.ty(Ty::Select(*m, f));
            let ds = args.iter().map(|a| self.parse_d(a)).collect::<R<Vec<_>>>()?;
            let app = self.arena.ty(Ty::App { fun, args: ds });
            self.arena.withs.with_fallback.insert(fun, t);
            self.arena.withs.with_applied.insert(fun, app);
            t = Some(app);
        }
        Ok(t.expect("a `with`"))
    }

    /// What `read` reads, in the body of a `(with m …)`: `m`'s type names
    /// shadowing those before (`withs_over`); `#%fx`'s and `#%toplevel`'s
    /// body is one name, of no type.
    /// With what the expander relied on of `m`, `relied`, its names `m`'s
    /// where it gives them and the rest outside; and the descriptions read
    /// past it, given back.
    fn with_types_of<T>(&mut self, m: Sym, relied: Option<crate::ast::Relied>, read: impl FnOnce(&mut Self) -> R<T>) -> R<(T, Vec<Sym>)> {
        if self.name(m) == "#%fx" || self.name(m) == "#%toplevel" {
            return read(self).map(|t| (t, Vec::new()));
        }
        let depth = self.dscope.len();
        let mark = self.interner.intern("§with");
        let frame = relied.map(|r| {
            self.arena.withs.frames.push((r, Vec::new()));
            self.arena.withs.frames.len() - 1
        });
        self.dscope.push((mark, DScope::With(m, frame)));
        self.with_depth += 1;
        let r = read(self);
        self.with_depth -= 1;
        self.dscope.truncate(depth);
        let past = frame.map(|f| self.arena.withs.frames.split_off(f).swap_remove(0).1).unwrap_or_default();
        r.map(|t| (t, past))
    }

    pub(crate) fn lookup_desc(&self, s: Sym) -> Option<DScope> {
        let hidden = self.hidden.map(|(_, d)| d);
        (0..self.dscope.len())
            .rev()
            .find(|i| self.dscope[*i].0 == s && !hidden.is_some_and(|(a, b)| (a..b).contains(i)))
            .map(|i| self.dscope[i].1.clone())
    }

    /// `read` of `s`, or, `s` being `#%toplevel:n`, of `n` as the top level
    /// reads it ([`Checker::at_toplevel`]).
    /// `(select m n)`, a type or a description function: found where the
    /// type it is in is checked (`resolve_selects`); or, `m` being
    /// `#%toplevel:x`, the top level's `x`'s, found here, as the top level
    /// reads it.
    pub(crate) fn select_of(&mut self, m: Sym, n: Sym, span: fixpt_read::Span) -> R<TyId> {
        match self.toplevel_unqualified(m) {
            Some(p) => {
                let t = self.arena.ty(Ty::Select(p, n));
                self.at_toplevel(|c| c.resolve_selects(t, span))
            }
            None => Ok(self.arena.ty(Ty::Select(m, n))),
        }
    }

    pub(crate) fn read_qualified<T>(&mut self, s: &Syn, read: impl FnOnce(&mut Self, &Syn) -> R<T>) -> Option<R<T>> {
        // (A procedural macro's alias is resolved as it is expanded:
        // `Macros::aliases_resolved`.)
        let n = self.toplevel_unqualified(s.sym()?)?;
        Some(self.at_toplevel(|c| read(c, &Syn::symbol(s.span(), n, &c.interner))))
    }

    fn items(&self, s: &Syn, what: &str) -> R<Vec<Syn>> {
        s.list().ok_or_else(|| FxError::at(s.span(), format!("{what}: expected a list")))
    }

    fn literal_int(&self, s: &Syn) -> Option<i64> {
        match &s.view() {
            V::Number(fixpt_read::Num::Int(n)) => Some(*n),
            _ => None,
        }
    }

    /// `s`, `(#%fx::w …)`, `w` a type form's word and a kernel's, written `(w …)`: a
    /// kernel word's path is the word, in a type as in an expression, as a
    /// renamed template writes a word at a list's head in a `with`'s body
    /// (`template_words_qualified`). None if `s` is not one.
    pub(crate) fn type_word_plain(&mut self, s: &Syn) -> Option<Syn> {
        let items = s.list()?;
        let h = items.first()?.sym()?;
        let w = crate::macros::kernel_path(self.name(h)).filter(|w| TYPE_FORMS.contains(w))?.to_string();
        let mut plain = items.to_vec();
        let w = self.interner.intern(&w);
        plain[0] = Syn::symbol(items[0].span(), w, &self.interner);
        Some(Syn::lst(s.span(), plain))
    }

    pub(crate) fn head(&self, items: &[Syn]) -> Option<&str> {
        items.first().and_then(|h| h.sym()).map(|h| self.name(h))
    }

    // --------------------------------------------------------------- kinds
    pub(crate) fn parse_kind(&mut self, s: &Syn) -> R<Kind> {
        let usage = "a kind is `region`, `place`, `effect`, `type`, `data`, `sendable`, `flat`, `size`, `conv` or `(=> (kind …) kind)`";
        // `(=> (k1 … kn) k)`: a description function's (`crate::kinds`).
        if let Some([head, ks, result]) = s.list().as_deref()
            && head.sym().is_some_and(|h| self.name(h) == "=>")
            && let Some(ks) = ks.list().as_deref()
            && !ks.is_empty()
        {
            let params = ks.iter().map(|k| self.parse_kind(k)).collect::<R<Vec<_>>>()?;
            let at = result.span();
            let result = self.parse_kind(result)?;
            if matches!(result, Kind::Region | Kind::Place | Kind::Size | Kind::Conv) {
                return Err(FxError::at(at, "a description function gives a type, an effect, or another description function"));
            }
            if result == Kind::Effect && params.iter().any(|k| matches!(k, Kind::Type | Kind::Data | Kind::Sendable | Kind::Flat | Kind::Arrow(_))) {
                return Err(FxError::at(s.span(), "a description function to an effect takes regions, places, effects, sizes and conventions"));
            }
            return Ok(self.arena.arrow(params, result));
        }
        match s.sym().map(|k| self.name(k)) {
            Some("region") => Ok(Kind::Region),
            Some("place") => Ok(Kind::Place),
            Some("effect") => Ok(Kind::Effect),
            Some("type") => Ok(Kind::Type),
            Some("data") => Ok(Kind::Data),
            Some("sendable") => Ok(Kind::Sendable),
            Some("flat") => Ok(Kind::Flat),
            Some("size") => Ok(Kind::Size),
            Some("conv") => Ok(Kind::Conv),
            _ => Err(FxError::at(s.span(), usage)),
        }
    }

    /// `(conv C)`: the convention `C`.
    fn parse_conv_form(&mut self, s: &Syn) -> R<Conv> {
        match self.items(s, "`(conv convention)`")?.as_slice() {
            [_, c] => self.parse_conv(c),
            _ => Err(FxError::at(s.span(), "`(conv convention)`")),
        }
    }

    /// A convention: `cellular`, `native`, `fx`, or a name bound as one.
    pub(crate) fn parse_conv(&mut self, s: &Syn) -> R<Conv> {
        if let Some(r) = self.read_qualified(s, Self::parse_conv) {
            return r;
        }
        let Some(sym) = s.sym() else {
            return Err(FxError::at(s.span(), "a convention is `cellular`, `native`, `fx`, or a name bound as one"));
        };
        match self.name(sym) {
            "cellular" => Ok(Conv::Cellular),
            "native" => Ok(Conv::Native),
            "fx" => Ok(Conv::Fx),
            _ => match self.lookup_desc(sym) {
                Some(DScope::Var(v, Kind::Conv)) => Ok(Conv::Var(v)),
                Some(DScope::ConvVal(c)) => Ok(c),
                _ => Err(FxError::at(s.span(), format!("`{}` is not a convention", self.name(sym)))),
            },
        }
    }

    /// `((I K) …)`, binding each name for the rest of the parse.
    pub(crate) fn parse_binders(&mut self, s: &Syn) -> R<Vec<(DVar, Kind)>> {
        let mut out = Vec::new();
        for b in &self.items(s, "binders")? {
            let pair = &self.items(b, "a binder")?[..];
            // `(t type #:show "text")`: what a value of `t` prints as where
            // it is known only as `t` (`TODO.md` §359).
            let (pair, show) = match pair {
                [rest @ .., k, t] if rest.len() >= 2 && matches!(k.view(), V::Keyword(w) if self.name(w) == "show") => match t.view() {
                    V::Str(t) => (rest, Some(t)),
                    _ => return Err(FxError::at(t.span(), "`#:show` gives a string")),
                },
                _ => (pair, None),
            };
            // A region binder marked `distinct`, last: one that aliases no
            // other region its procedure sees (`docs/research/
            // region-anti-aliasing.md`, (C)).
            let (pair, distinct) = match pair.split_last() {
                Some((last, rest)) if rest.len() >= 2 && last.sym().is_some_and(|x| self.name(x) == "distinct") => (rest, true),
                _ => (pair, false),
            };
            let (name, kind, bound) = match pair {
                [name, kind] => (name, kind, None),
                [name, kind, bound] => (name, kind, Some(bound)),
                _ => return Err(FxError::at(b.span(), "a binder is `(name kind)`, `(name region place)` or `(name data place)`, a region's perhaps `distinct` last")),
            };
            let at = name.span();
            let name = name.sym().ok_or_else(|| FxError::at(at, "a binder's name"))?;
            self.bindable(name, at)?;
            let kind = self.parse_kind(kind)?;
            // `(r region p)`: a region that won't outlive `p`, a place
            // bound before it. `(t data p)`: data at `p` or the heap
            // (`docs/research/shapes.md`; F13).
            // `(e effect (within E))`: an effect within `E`, which may name
            // the binders before it (`TODO.md` §226).
            let mut within = None;
            let bound = match bound {
                Some(p) if matches!(kind, Kind::Region | Kind::Data) => Some(self.parse_place(p)?),
                Some(p) if kind == Kind::Effect => {
                    let form = &self.items(p, "an effect binder's bound")?[..];
                    match form {
                        [head, e] if head.sym().is_some_and(|h| self.name(h) == "within") => within = Some(self.parse_effect(e)?),
                        _ => return Err(FxError::at(p.span(), "an effect binder's bound is `(within effect)`: `(name effect (within effect))`")),
                    }
                    None
                }
                Some(p) => {
                    return Err(FxError::at(
                        p.span(),
                        "only a region, data or effect binder has a bound: `(name region place)`, `(name data place)` or `(name effect (within effect))`",
                    ));
                }
                None => None,
            };
            if distinct && kind != Kind::Region {
                return Err(FxError::at(b.span(), "only a region binder is `distinct`"));
            }
            let v = self.arena.dvar_of(name, kind);
            if let Some(p) = bound {
                self.arena.set_bound(v, p);
            }
            if let Some(e) = within {
                self.arena.set_effect_bound(v, e);
            }
            if distinct {
                self.arena.set_distinct(v);
            }
            if let Some(t) = show {
                if kind != Kind::Type || distinct || bound.is_some() {
                    return Err(FxError::at(b.span(), SHOW_TYPE_ONLY));
                }
                self.arena.set_show(v, t);
            }
            self.dscope.push((name, DScope::Var(v, kind)));
            out.push((v, kind));
        }
        Ok(out)
    }

    // ------------------------------------------------------------- regions
    /// `@globals`, or `(globals g …)` as the regions of each `g`; `None` if
    /// `s` is neither.
    fn globals_region(&self, s: &Syn) -> R<Option<Vec<Region>>> {
        if s.sym().is_some_and(|x| self.name(x) == "@globals") {
            return Ok(Some(vec![Region::Globals]));
        }
        let listed = s.list();
        let Some([head, names @ ..]) = listed.as_deref() else { return Ok(None) };
        if !head.sym().is_some_and(|h| self.name(h) == "globals") {
            return Ok(None);
        }
        if names.is_empty() {
            return Err(FxError::at(s.span(), "`(globals name …)`: at least one global"));
        }
        names.iter().map(|n| n.sym().map(Region::Global).ok_or_else(|| FxError::at(n.span(), "a global's name"))).collect::<R<_>>().map(Some)
    }

    pub(crate) fn parse_region(&self, s: &Syn) -> R<Region> {
        if self.globals_region(s)?.is_some() {
            return Err(FxError::at(s.span(), "globals are a region only in effects: `(read @globals)`, `(write (globals g))`"));
        }
        // `(const r)`: the part of region `r` that is frozen, its lifetime
        // `r`'s (TODO.md §367); `(acyclic r)`, and never written, so with
        // no cycle through it. Of a region that never ends, the heap's.
        if let Some([head, r]) = s.list().as_deref()
            && let Some(h) = head.sym()
            && matches!(self.name(h), "const" | "acyclic")
        {
            let acyclic = self.name(h) == "acyclic";
            return match self.parse_region(r)? {
                Region::Var(v) => Ok(Region::Frozen(Some(v), acyclic)),
                Region::Heap | Region::Const(_) => Ok(Region::Frozen(None, acyclic)),
                f => Err(FxError::at(r.span(), format!("`{}` is frozen already", self.show_region(f)))),
            };
        }
        let Some(sym) = s.sym() else {
            return Err(FxError::at(s.span(), "expected a region"));
        };
        if self.name(sym).starts_with('@') {
            return Ok(self.region_constant(sym));
        }
        match self.name(sym) {
            "const" => return Ok(Region::Frozen(None, false)),
            "acyclic" => return Ok(Region::Frozen(None, true)),
            "finite" => return Err(FxError::at(s.span(), "`finite` is a size; data with no cycle through it is at `acyclic`")),
            "heap" => return Ok(Region::Heap),
            _ => {}
        }
        match self.lookup_desc(sym) {
            Some(DScope::Var(v, Kind::Region | Kind::Place)) => Ok(Region::Var(v)),
            Some(DScope::Region(r)) => Ok(r),
            _ => Err(FxError::at(s.span(), format!("`{}` is not a region", self.name(sym)))),
        }
    }

    /// A place: a region that is one.
    pub(crate) fn parse_place(&self, s: &Syn) -> R<Region> {
        let r = self.parse_region(s)?;
        if !self.arena.is_place(r) {
            return Err(FxError::at(s.span(), format!("`{}` is not a place", self.show_region(r))));
        }
        Ok(r)
    }

    /// `(subr effect (param …) result)`, or with a convention first,
    /// `(subr (conv C) effect (param …) result)`; left out, it is the
    /// program's (`docs/research/native-conventions.md`). Or `(-> (param …)
    /// result)`: `(subr pure (param …) result)`. `clauses`, its
    /// specification's, if it has one.
    fn parse_subr_form(&mut self, s: &Syn, items: &[Syn], clauses: &[Syn]) -> R<TyId> {
        if self.head(items) == Some("->") {
            let [_, params, result] = items else {
                return Err(FxError::at(s.span(), "`(-> (param …) result)`"));
            };
            return self.parse_subr_type(self.conv_default, Effect::pure(), params, result, clauses);
        }
        let (conv, rest) = match items {
            [_, c, rest @ ..] if rest.len() == 3 && self.head(&self.items(c, "a convention").unwrap_or_default()) == Some("conv") => {
                (self.parse_conv_form(c)?, rest)
            }
            [_, rest @ ..] => (self.conv_default, rest),
            [] => unreachable!("a head"),
        };
        let [effect, params, result] = rest else {
            return Err(FxError::at(s.span(), "`(subr effect (param …) result)`"));
        };
        let effect = self.parse_effect(effect)?;
        self.parse_subr_type(conv, effect, params, result, clauses)
    }

    /// A procedure type's parameters and result, after its convention and
    /// effect: `(subr …)`'s and `(-> …)`'s.
    fn parse_subr_type(&mut self, conv: Conv, effect: Effect, params: &Syn, result: &Syn, clauses: &[Syn]) -> R<TyId> {
        let ps = match &params.view() {
            V::Nil => Vec::new(),
            _ => self.items(params, "parameter types")?.to_vec(),
        };
        // A parameter may be named, `(name : type)`, for the types after
        // it to select from (a dependent procedure, M5), and for a
        // specification's clauses.
        let mut names: Vec<Option<Sym>> = Vec::new();
        let mut params = Vec::new();
        for (i, p) in ps.iter().enumerate() {
            let later: Vec<&Syn> = ps[i + 1..].iter().chain([result]).chain(clauses).collect();
            self.misnamed_param(p, &later)?;
            let (name, t) = match self.named_param(p) {
                Some((n, t)) => (Some(n), t),
                None => (None, p.clone()),
            };
            let read = self.parse_type_syn(&t)?;
            let read = self.select_params(read, &names, &params, t.span())?;
            params.push(read);
            names.push(name);
        }
        let result_span = result.span();
        // A test's result, `(bool …)`: here, and only here, a `bool` and
        // what it proves, an `ensures` of it.
        let listed = result.list();
        let (result, spec) = match listed.as_deref().and_then(|l| l.first()).and_then(|h| h.sym()) {
            Some(h) if self.name(h) == "bool" => {
                let ensures = self.parse_proving(result, params.len())?;
                let spec = crate::ast::Spec { params: names.clone(), result: None, requires: crate::logic::Formula::True, ensures };
                (self.bool_, Some(std::rc::Rc::new(spec)))
            }
            _ => (self.parse_type_syn(result)?, None),
        };
        let result = self.select_params(result, &names, &params, result_span)?;
        Ok(self.arena.ty(Ty::Subr { conv, effect, params, result, spec }))
    }

    // ------------------------------------------------------------- effects
    pub(crate) fn parse_effect(&mut self, s: &Syn) -> R<Effect> {
        if let Some(r) = self.read_qualified(s, Self::parse_effect) {
            return r;
        }
        if let Some(sym) = s.sym() {
            if self.name(sym) == "pure" {
                return Ok(Effect::pure());
            }
            if self.name(sym) == "spin" {
                return Ok(Effect::atom(Atom::Spin));
            }
            if self.name(sym) == "nondet" {
                return Ok(Effect::atom(Atom::Nondet));
            }
            if self.name(sym) == "stage" {
                return Ok(Effect::atom(Atom::Stage));
            }
            if self.name(sym) == "gensym" {
                return Ok(Effect::atom(Atom::Gensym));
            }
            if self.name(sym) == "flush" {
                return Ok(Effect::atom(Atom::Flush));
            }
            let (withs, given) = self.withs_reading(sym);
            if let Some(m) = given {
                let e = Effect::atom(Atom::Var(self.effect_select(m, sym)));
                return Ok(if withs.is_empty() { e } else { self.with_effect_selected(&withs, sym, Some(e)) });
            }
            if !withs.is_empty() {
                let outer = if self.lookup_desc(sym).is_some() || self.include_scope > 0 { Some(self.effect_name_read(s, sym)?) } else { None };
                return Ok(self.with_effect_selected(&withs, sym, outer));
            }
            return self.effect_name_read(s, sym);
        }
        self.parse_effect_list(s)
    }

    /// Effect name `sym`, as `with_selected` makes a type name: an effect
    /// variable for `(select m sym)` of each `with`'s module `m`, not shared
    /// (`effect_select`'s are), each falling back to the next, out to `outer`.
    fn with_effect_selected(&mut self, withs: &[Sym], sym: Sym, outer: Option<Effect>) -> Effect {
        let mut e = outer;
        for m in withs.iter().rev() {
            let shown = format!("(select {} {})", self.name(*m), self.name(sym));
            let v = self.arena.dvar_of(self.interner.intern(&shown), Kind::Effect);
            self.effect_selects.push(((*m, sym), v));
            self.with_effect_fallback.insert(v, e);
            e = Some(Effect::atom(Atom::Var(v)));
        }
        e.expect("a `with`")
    }

    /// Effect name `sym`, as the description scope and `include`s say.
    fn effect_name_read(&mut self, s: &Syn, sym: Sym) -> R<Effect> {
        match self.lookup_desc(sym) {
            Some(DScope::Var(v, Kind::Effect)) => Ok(Effect::atom(Atom::Var(v))),
            Some(DScope::Eff(e)) => Ok(e),
            // In a module with `include`s, the modules included's, as a
            // type's (`include_scope`).
            _ if self.include_scope > 0 => {
                let inc = self.interner.intern("§include");
                Ok(Effect::atom(Atom::Var(self.effect_select(inc, sym))))
            }
            _ => Err(FxError::at(s.span(), format!("`{}` is not an effect", self.name(sym)))),
        }
    }

    fn parse_effect_list(&mut self, s: &Syn) -> R<Effect> {
        if let Some(plain) = self.type_word_plain(s) {
            return self.parse_effect_list(&plain);
        }
        let items = self.items(s, "an effect")?.to_vec();
        // `(select m e)`: module `m`'s effect `e`, found where the type it
        // is in is checked, as a type's `select` is (`resolve_selects`).
        if self.head(&items) == Some("select") {
            let [_, m, e] = &items[..] else {
                return Err(FxError::at(s.span(), "`(select module name)`: a module's name, or a path to one, and a component's"));
            };
            let (Some(m), Some(e)) = (self.selected_module(m)?, e.sym()) else {
                return Err(FxError::at(s.span(), "`(select module name)`: a module's name, or a path to one, and a component's"));
            };
            // `(select #%toplevel:m e)`: the top level's `m`'s, found here.
            if let Some(p) = self.toplevel_unqualified(m) {
                return self.at_toplevel(|c| c.selected_effect(p, e, s.span()));
            }
            return Ok(Effect::atom(Atom::Var(self.effect_select(m, e))));
        }
        // `(e d …)`: a description function to an effect, applied.
        if let Some(e) = self.effect_app(s, &items)? {
            return Ok(e);
        }
        let items = &items[..];
        let head = self.head(items).unwrap_or("");
        let atom = |c: fn(Region) -> Atom| -> R<Effect> {
            let [_, r] = items else {
                return Err(FxError::at(s.span(), format!("`({head} region)`")));
            };
            // Globals' bindings, which are only read and written.
            if let Some(gs) = self.globals_region(r)? {
                if !matches!(head, "read" | "write") {
                    return Err(FxError::at(r.span(), format!("globals are only read and written, not `{head}`")));
                }
                return Ok(Effect(gs.into_iter().map(c).collect()));
            }
            Ok(Effect::atom(c(self.parse_region(r)?)))
        };
        match head {
            "read" => atom(Atom::Read),
            "write" => atom(Atom::Write),
            "alloc" => atom(Atom::Alloc),
            "goto" => atom(Atom::Goto),
            "comefrom" => atom(Atom::Comefrom),
            "await" => atom(Atom::Await),
            "init" => atom(Atom::Init),
            "send" => atom(Atom::Send),
            "receive" => atom(Atom::Receive),
            // `(io k)`, `k` one of the fixed family (`TODO.md` §84).
            "io" => {
                let kinds = || IoKind::ALL.map(|k| format!("`{}`", k.name())).join(", ");
                let [_, k] = items else {
                    return Err(FxError::at(s.span(), format!("`(io kind)`, the kind one of {}", kinds())));
                };
                match k.sym().and_then(|k| IoKind::named(self.name(k))) {
                    Some(k) => Ok(Effect::atom(Atom::Io(k))),
                    None => Err(FxError::at(k.span(), format!("an I/O effect's kind is one of {}", kinds()))),
                }
            }
            "maxeff" => {
                let mut e = Effect::pure();
                for part in &items[1..] {
                    e = e.union(&self.parse_effect(part)?);
                }
                Ok(e)
            }
            _ => Err(FxError::at(s.span(), "expected an effect")),
        }
    }

    // --------------------------------------------------------------- types
    pub(crate) fn parse_type_syn(&mut self, s: &Syn) -> R<TyId> {
        let t = match std::mem::take(&mut self.arrow_star) {
            true => {
                let t = self.parse_arrow_star(s)?;
                self.arrow_star_tys.insert(t);
                t
            }
            false => self.parse_type_node(s)?,
        };
        // Storage written: a procedure kept there may not reach itself
        // unsaid (`spin`).
        if matches!(self.head(&self.items(s, "a type").unwrap_or_default()), Some("ref" | "icell" | "pairof" | "listof" | "oneof" | "union" | "anyof" | "bloblet" | "arrayof" | "mark-key" | "mu")) {
            self.no_knot(t, s.span())?;
        }
        Ok(t)
    }

    /// The evidence a staging form is given, `(given g …)`, as the product
    /// its operator takes, `(product (1 g) …)`; none given, the empty one.
    fn given(&mut self, given: Option<&Syn>, span: fixpt_read::Span, usage: &str) -> R<Syn> {
        let sym = |p: &mut Self, s: &str| Syn::named(span, s, &mut p.interner);
        let mut fields = vec![sym(self, "product")];
        if let Some(g) = given {
            let listed = g.list();
            let items = match listed.as_deref() {
                Some([head, items @ ..]) if head.sym().is_some_and(|h| self.name(h) == "given") => items.to_vec(),
                _ => return Err(FxError::at(g.span(), format!("evidence is given as `(given variable …)`: {usage}"))),
            };
            for (i, x) in items.iter().enumerate() {
                if x.sym().is_none() {
                    return Err(FxError::at(x.span(), "evidence is given as `(given variable …)`"));
                }
                fields.push(Syn::lst(x.span(), vec![sym(self, &(i + 1).to_string()), x.clone()]));
            }
        }
        Ok(Syn::lst(span, fields))
    }

    /// Whether signature `s` is `(->* …)`, under any `poly`s.
    pub(crate) fn written_arrow_star(&self, s: &Syn) -> bool {
        let listed = s.list();
        let items = listed.as_deref().unwrap_or(&[]);
        match (self.head(items), items) {
            (Some("->*"), _) => true,
            (Some("poly"), [_, _, body]) => self.written_arrow_star(body),
            _ => false,
        }
    }

    /// A definition's signature that may be `(->* (param …) result)`, under
    /// any `poly`s: read as `(subr pure (param …) result)`, the effect the
    /// definition then finds standing in for its own (`top.rs`).
    fn parse_arrow_star(&mut self, s: &Syn) -> R<TyId> {
        let items = self.items(s, "a type")?.to_vec();
        match (self.head(&items), &items[..]) {
            (Some("->*"), [_, params, result]) => self.parse_subr_type(self.conv_default, Effect::pure(), params, result, &[]),
            (Some("->*"), _) => Err(FxError::at(s.span(), "`(->* (param …) result)`")),
            (Some("poly"), _) => {
                self.arrow_star = true;
                let t = self.parse_type_node(s);
                self.arrow_star = false;
                t
            }
            _ => self.parse_type_node(s),
        }
    }

    fn parse_type_node(&mut self, s: &Syn) -> R<TyId> {
        // `#%toplevel:t`, its `select`s found there too, as `(select
        // #%toplevel t)`'s are.
        if let Some(r) = self.read_qualified(s, |c, n| c.parse_type_node(n).and_then(|t| c.resolve_selects(t, n.span()))) {
            return r;
        }
        if let Some(sym) = s.sym() {
            let name = self.name(sym);
            if name == "void" {
                return Ok(self.void);
            }
            // The empty list's own type (`docs/research/logical-types.md`, L1).
            if name == "nil" && self.lookup_desc(sym).is_none() {
                return Ok(self.arena.ty(Ty::Nil));
            }
            // `#f`'s own type, below `bool` (L1's stage 3).
            if name == "false" && self.lookup_desc(sym).is_none() {
                return Ok(self.arena.ty(Ty::False));
            }
            if name == "nat" && self.lookup_desc(sym).is_none() {
                return Ok(self.arena.ty(Ty::Nat(Size::Finite)));
            }
            // A module a `with` opens gives it, as the expander found
            // (`#:relied`): that module's, whatever is outside, a standard
            // type too (`with` shadows, types as values).
            let (withs, given) = self.withs_reading(sym);
            if let Some(m) = given {
                let t = self.arena.ty(Ty::Select(m, sym));
                return Ok(if withs.is_empty() { t } else { self.with_selected(&withs, sym, Some(t)) });
            }
            // A standard type, unless the program defines the name itself
            // (`TODO.md` §88), as it may `nil` and the rest above.
            if let Some(&t) = self.base.get(&sym)
                && self.lookup_desc(sym).is_none()
            {
                return Ok(t);
            }
            if !withs.is_empty() {
                let outer = if self.lookup_desc(sym).is_some() || self.include_scope > 0 { Some(self.type_name_read(s, sym)?) } else { None };
                return Ok(self.with_selected(&withs, sym, outer));
            }
            return self.type_name_read(s, sym);
        }
        // `(f d …)` in `with` bodies: the modules' `f` first, as names alone.
        let listed = s.list();
        let head = listed.as_deref().and_then(|l| l.first()).and_then(|h| h.sym());
        if let Some(head) = head.filter(|h| !TYPE_FORMS.contains(&self.name(*h)) && !self.is_toplevel_qualified(*h)) {
            let (withs, given) = self.withs_reading(head);
            if let Some(m) = given {
                let fun = self.arena.ty(Ty::Select(m, head));
                let args = &self.items(s, "a type")?.to_vec()[1..];
                let ds = args.iter().map(|a| self.parse_d(a)).collect::<R<Vec<_>>>()?;
                let app = self.arena.ty(Ty::App { fun, args: ds });
                return if withs.is_empty() { Ok(app) } else { self.with_applied(s, &withs, head, Some(app)) };
            }
            if !withs.is_empty() {
                let outer = if self.lookup_desc(head).is_some() { Some(self.parse_type_list(s)?) } else { None };
                return self.with_applied(s, &withs, head, outer);
            }
        }
        self.parse_type_list(s)
    }

    /// Type name `sym`, as the description scope and `include`s say.
    fn type_name_read(&mut self, s: &Syn, sym: Sym) -> R<TyId> {
        match self.lookup_desc(sym) {
            Some(DScope::Var(v, Kind::Type | Kind::Data | Kind::Sendable)) => Ok(self.arena.ty(Ty::Var(v))),
            // A flat is no type: it is reached through a `blobref`.
            Some(DScope::Var(_, Kind::Flat)) => Err(FxError::at(s.span(), format!("`{}` is a flat, not a type", self.name(sym)))),
            // A family's flat parameter, a variable of kind `flat`, is no
            // type either.
            Some(DScope::Rec(t)) if matches!(self.arena.get(self.arena.resolve(t)), Ty::Var(v) if self.arena.dvar_kind_known(*v) == Some(Kind::Flat)) => {
                Err(FxError::at(s.span(), format!("`{}` is a flat, not a type", self.name(sym))))
            }
            Some(DScope::Rec(t)) => Ok(t),
            Some(DScope::Generative(g)) => self.apply_generative(s, g, &[]),
            Some(DScope::Var(_, k @ Kind::Arrow(_))) => Err(self.not_applied(s, sym, k)),
            Some(DScope::Fun(f)) => {
                let k = self.fun_kind(f).unwrap_or(Kind::Type);
                Err(self.not_applied(s, sym, k))
            }
            _ if self.holes.is_some_and(|h| h.exp == sym) => Err(FxError::at(s.span(), "expected a type")),
            // In a module with `include`s, the modules included's, found
            // when they are typed (`TODO.md` §69).
            _ if self.include_scope > 0 => {
                let inc = self.interner.intern("§include");
                Ok(self.arena.ty(Ty::Select(inc, sym)))
            }
            _ => match self.shared_abs_named(sym) {
                Ok(Some(t)) => Ok(t),
                Ok(None) => Err(FxError::at(s.span(), format!("`{}` is not a type", self.name(sym)))),
                Err(why) => Err(FxError::at(s.span(), why)),
            },
        }
    }

    /// A loaded file's abstract type written as it is shown, `x.fx..t`,
    /// which nothing else binds: as a session's step writes a definition's
    /// type found by a trial (`sessions.rs`). The variable the module type of
    /// a load bound now, of file `x.fx` (its key after the last `/`), gives
    /// for `t`; none if no such load is bound; refused if loads of two
    /// files of that name (`a/x.fx`, `b/x.fx`) both have a `t`, which the
    /// name does not tell apart (`TODO.md` §366). As `k-shared-abs-named`.
    fn shared_abs_named(&mut self, sym: Sym) -> Result<Option<TyId>, String> {
        let name = self.name(sym).to_string();
        let Some((file, t)) = name.rsplit_once("..") else { return Ok(None) };
        let Some(t) = self.interner.get(t) else { return Ok(None) };
        let globals: Vec<Sym> = self.shared_globals.iter().copied().collect();
        let mut found = None;
        for g in globals {
            let key = self.name(g).strip_prefix("§shared:").unwrap_or_default();
            let shown = key.rsplit_once('/').map_or(key.strip_prefix("input:").unwrap_or(key), |(_, f)| f);
            if shown != file {
                continue;
            }
            let Some(ty) = self.global_type(g) else { continue };
            if let Ty::Module { abs, .. } = self.arena.get(self.arena.resolve(ty)).clone()
                && let Some((_, v)) = abs.iter().find(|(n, _)| *n == t)
            {
                if found.is_some() {
                    return Err(format!("`{name}` is a type of loads of more than one file of that name"));
                }
                found = Some(self.arena.ty(Ty::Var(*v)));
            }
        }
        Ok(found)
    }

    fn parse_type_list(&mut self, s: &Syn) -> R<TyId> {
        if let Some(plain) = self.type_word_plain(s) {
            return self.parse_type_list(&plain);
        }
        let items = self.items(s, "a type")?.to_vec();
        // `(#%toplevel:f d …)`: `f` the top level's, a function it binds or
        // else the type form of that name; `d …` read where they are.
        if let Some(h) = items.first().and_then(|h| h.sym()).filter(|h| self.is_toplevel_qualified(*h)) {
            let n = self.toplevel_unqualified(h).expect("qualified");
            let found = if TYPE_FORMS.contains(&self.name(n)) { None } else { self.at_toplevel(|c| c.lookup_desc(n)) };
            let mut plain = items.clone();
            plain[0] = Syn::symbol(items[0].span(), n, &self.interner);
            return self.parse_type_list_found(&Syn::lst(s.span(), plain), found, true);
        }
        let found = items.first().and_then(|h| h.sym()).filter(|h| !TYPE_FORMS.contains(&self.name(*h))).and_then(|h| self.lookup_desc(h));
        self.parse_type_list_found(s, found, false)
    }

    /// `parse_type_list` of `s`, its head bound to `found`, as the top level
    /// binds it if `toplevel` (so no module's `include`s consulted).
    fn parse_type_list_found(&mut self, s: &Syn, found: Option<DScope>, toplevel: bool) -> R<TyId> {
        let items = self.items(s, "a type")?.to_vec();
        if let Some(head) = items.first().and_then(|h| h.sym()) {
            match found {
                Some(DScope::Abbrev { params, body }) => {
                    let body = self.family_body(&body)?;
                    return self.expand_abbrev(s, head, &params, &body, &items[1..]);
                }
                Some(DScope::Generative(g)) => return self.apply_generative(s, g, &items[1..]),
                Some(DScope::Var(v, Kind::Arrow(_))) => {
                    let f = self.arena.ty(Ty::Var(v));
                    return self.parse_app(s, f, &items[1..]);
                }
                Some(DScope::Fun(f)) => return self.parse_app(s, f, &items[1..]),
                // A name for a module's family, `(define-type f (select m
                // f))`, applied: as `((select m f) d …)` (`TODO.md` §34).
                Some(DScope::Rec(t)) if matches!(self.arena.get(self.arena.resolve(t)), Ty::Select(..)) => {
                    let f = self.arena.resolve(t);
                    return self.parse_app(s, f, &items[1..]);
                }
                _ => {}
            }
        }
        // `((dlambda …) d …)` and `((select m f) d …)`: a function applied.
        if let Some(head) = items.first()
            && head.list().as_deref().is_some()
        {
            let f = self.parse_fun(head, None)?;
            return self.parse_app(s, f, &items[1..]);
        }
        // Each form's own function, out of this one: every level of nesting
        // has this frame, which a debug build makes room in for every local
        // of every arm (`tests/stack.rs`).
        match self.head(&items).unwrap_or("") {
            // `(subr effect (param …) result)`, or with a convention first,
            // `(subr (conv C) effect (param …) result)`; left out, it is the
            // program's (`docs/research/native-conventions.md`).
            "subr" | "->" if items.len() > 3 && crate::specs::clause(self, items.last().expect("items")) => self.parse_type_subr_specified(s, &items),
            "subr" | "->" => self.parse_subr_form(s, &items, &[]),
            "->*" => Err(FxError::at(s.span(), ARROW_STAR_ONLY)),
            "bool" => Err(FxError::at(s.span(), "`(bool …)` is a procedure's result, and only that")),
            // `(proves (<= A B))`, or `(proves (poly (binder …) (<= A B)
            // (<= X Y) …))`: the type of a proof that `A ≤ B` (given each
            // `X ≤ Y`), a function from a coercion for each hypothesis and
            // an `A` to a `B`, which may run for ever. The lemma waits for
            // the definition it declares (`crate::lemma`).
            "proves" => self.parse_type_proves(s, &items),
            "poly" => self.parse_type_poly(s, &items),
            // `(nlist T size)` or `(nlist T size p)`: a list frozen in the heap,
            // or into place `p`, with `size` elements.
            "nlist" => self.parse_type_nlist(s, &items),
            // `(nat size)`: exactly that natural.
            "nat" => self.parse_type_nat(s, &items),
            "ref" => self.parse_type_ref(s, &items),
            "icell" => self.parse_type_icell(s, &items),
            "place" => self.parse_type_place(s, &items),
            "pairof" => self.parse_type_pairof(s, &items),
            // A union of members a run-time test tells apart
            // (`docs/research/logical-types.md`, L1 and §8.5), normalized.
            // `union`, its name until 2026-11-05, read as it for now.
            "oneof" | "union" => self.parse_type_oneof(s, &items),
            // A true union: a value of any of the members, which may
            // overlap (`logical-types.md` §8.5, U2), normalized.
            "anyof" => self.parse_type_anyof(s, &items),
            // One procedure with each member's type (`logical-types.md`
            // §8.5, U1): monomorphic `subr` types of one convention; or
            // products of them, distributed field by field.
            "allof" => self.parse_type_allof(s, &items),
            "dletrec" => self.parse_dletrec(s, &items),
            // `(mu name type)`: a recursive type, anonymous; the same as
            // `(dletrec ((name type)) name)`.
            "mu" => self.parse_type_mu(s, &items),
            "listof" => self.parse_type_listof(s, &items),
            "prompt-tag" => self.parse_type_prompt_tag(s, &items),
            "composable" | "oneshot" => self.parse_type_composable(s, &items),
            "bloblet" => self.parse_type_bloblet(s, &items),
            // A flat sum with a key (`TODO.md` §77), so `define-type` may
            // name one.
            "sumof" if items.get(1).is_some_and(|k| k.sym().is_some()) => self.parse_flat(s),
            // `(tupleof T1 T2 …)`, `(productof (1 T1) (2 T2) …)`.
            "tupleof" => {
                let (items, region) = self.parse_at(&items)?;
                let parts = items[1..].iter().enumerate().map(|(i, t)| Ok((self.interner.intern(&(i + 1).to_string()), self.parse_type_syn(t)?))).collect::<R<Vec<_>>>()?;
                Ok(self.arena.ty(Ty::Product(parts, region)))
            }
            "productof" | "sumof" => self.parse_type_productof(&items),
            // `(moduleof (abs t type) … (desc d T) … (val x T) …)`: each
            // abstract type a binder, in scope in what follows it.
            "moduleof" => self.parse_moduleof(s.span(), &items[1..]),
            // `(select #%toplevel T)`: type `T` as the top level reads it,
            // whatever the form binds around it (a template's type, as it
            // expands: `typed-macros.md`, item 5); `(select #%fx T)`, as the
            // standard environment does.
            "select" if matches!(items.get(1).and_then(|m| m.sym()).map(|m| self.name(m)), Some("#%toplevel" | "#%fx")) => self.parse_type_select_qualified(s, &items),
            // `(select m T)`, `T` a type, not a name: `T` read as a `with` of
            // module `m` reads types, over the standard environment's alone
            // (a file's macro's type, `m` the one value every load of the
            // file is: `typed-macros.md`, "Decided: macros come with a
            // file"), its `select`s resolved there.
            "select" if matches!(&items[..], [_, m, t] if m.sym().is_some() && t.sym().is_none()) => self.parse_type_select_desc(s, &items),
            "select" => self.parse_type_select(s, &items),
            "arrayof" => self.parse_type_arrayof(s, &items),
            // `(narrayof type size region)`: an array of `size` elements.
            "narrayof" => self.parse_type_narrayof(s, &items),
            // `(load-moduleof "file" arg …)`: the type of the module a
            // `load-module` of the file makes, given `arg …`;
            // `(load-input-moduleof "file" arg …)`, of the module a
            // `load-input` file's value makes (`docs/research/
            // derived-signatures.md`). The file is loaded as a load of it
            // is (`type_loads`), and nothing is made of it here.
            loader @ ("load-moduleof" | "load-input-moduleof") => {
                let loader = loader.to_string();
                self.parse_type_load_moduleof(s, &items, &loader)
            }
            // `(restrict T name …)`: module type `T` with only the names
            // given (`docs/research/derived-signatures.md`, narrowing).
            "restrict" => self.restricted(s, &items),
            // `(modnames …)` names no types: only where a value supplies
            // them (`parse_the_form`).
            "modnames" => Err(FxError::at(s.span(), MODNAMES_WHERE)),
            "mark-key" => self.parse_type_mark_key(s, &items),
            // A name applied that is no description function: unbound, a
            // typo, or a type. In a module with `include`s, an unbound one
            // is the modules included's family, found when they are typed,
            // as a type's name is (`TODO.md` §69).
            _ => match items.first().and_then(|h| h.sym()) {
                Some(h) if !toplevel && self.include_scope > 0 && self.lookup_desc(h).is_none() => {
                    let inc = self.interner.intern("§include");
                    let f = self.arena.ty(Ty::Select(inc, h));
                    self.parse_app(s, f, &items[1..])
                }
                Some(h) => Err(FxError::at(s.span(), format!("`{}` is not a description function", self.name(h)))),
                None => Err(FxError::at(s.span(), "expected a type")),
            },
        }
    }

    /// `(subr …)` or `(-> …)` with a specification after the result, of
    /// `parse_type_list_found`.
    fn parse_type_subr_specified(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        // A specification after the result: the type without it,
        // then the clauses read against its parameters.
        let n = items.iter().rev().take_while(|c| crate::specs::clause(self, c)).count();
        let (plain, clauses) = items.split_at(items.len() - n);
        // (The parameters are second to last, in either form.)
        let params = plain[plain.len() - 2].clone();
        let whole = Syn::lst(s.span(), plain.to_vec());
        let t = self.parse_subr_form(&whole, plain, clauses)?;
        self.specified(t, &params, clauses)
    }

    /// `(proves …)`, of `parse_type_list_found`.
    fn parse_type_proves(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let usage = "`(proves (<= type type))` or `(proves (poly ((name kind) …) (<= type type) (<= type type) …))`";
        let [_, prop] = &items[..] else {
            return Err(FxError::at(s.span(), usage));
        };
        let depth = self.dscope.len();
        let r = self.parse_proves(prop, usage);
        self.dscope.truncate(depth);
        r
    }

    /// `(poly …)`, of `parse_type_list_found`.
    fn parse_type_poly(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, binders, body] = &items[..] else {
            return Err(FxError::at(s.span(), "`(poly ((name kind) …) type)`"));
        };
        let depth = self.dscope.len();
        let binders = self.parse_binders(binders);
        let body = binders.and_then(|b| Ok((b, self.parse_type_syn(body)?)));
        self.dscope.truncate(depth);
        let (binders, body) = body?;
        Ok(self.arena.ty(Ty::Poly { binders, body }))
    }

    /// `(nlist …)`, of `parse_type_list_found`.
    fn parse_type_nlist(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let (t, size, place) = match &items[..] {
            [_, t, n] => (t, n, None),
            [_, t, n, p] => (t, n, Some(p)),
            _ => return Err(FxError::at(s.span(), "`(nlist type size)` or `(nlist type size place)`")),
        };
        let elem = self.parse_type_syn(t)?;
        let size = self.parse_size(size)?;
        let region = match place {
            None => Region::Frozen(None, true),
            Some(p) => match self.parse_place(p)? {
                Region::Var(v) => Region::Frozen(Some(v), true),
                _ => Region::Frozen(None, true),
            },
        };
        Ok(self.arena.ty(Ty::NList { elem, size, region }))
    }

    /// `(nat …)`, of `parse_type_list_found`.
    fn parse_type_nat(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, n] = &items[..] else {
            return Err(FxError::at(s.span(), "`(nat size)`"));
        };
        let size = self.parse_size(n)?;
        Ok(self.arena.ty(Ty::Nat(size)))
    }

    /// `(ref …)`, of `parse_type_list_found`.
    fn parse_type_ref(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, t, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(ref type region)`"));
        };
        let t = self.parse_type_syn(t)?;
        let r = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::Ref(t, r)))
    }

    /// `(icell …)`, of `parse_type_list_found`.
    fn parse_type_icell(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, t, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(icell type region)`"));
        };
        let t = self.parse_type_syn(t)?;
        let r = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::ICell(t, r)))
    }

    /// `(place …)`, of `parse_type_list_found`.
    fn parse_type_place(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(place region)`"));
        };
        let r = self.parse_place(r)?;
        Ok(self.arena.ty(Ty::Place(r)))
    }

    /// `(pairof …)`, of `parse_type_list_found`.
    fn parse_type_pairof(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, a, b, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(pairof type type region)`"));
        };
        let a = self.parse_type_syn(a)?;
        let b = self.parse_type_syn(b)?;
        let r = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::Pair(a, b, r, false)))
    }

    /// `(oneof …)` / `(union …)`, of `parse_type_list_found`.
    fn parse_type_oneof(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        if items.len() < 3 {
            return Err(FxError::at(s.span(), "`(oneof type type …)`"));
        }
        let mut members = Vec::new();
        for m in &items[1..] {
            members.push(self.parse_type_syn(m)?);
        }
        self.union_of(&members, s.span())
    }

    /// `(anyof …)`, of `parse_type_list_found`.
    fn parse_type_anyof(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        if items.len() < 3 {
            return Err(FxError::at(s.span(), "`(anyof type type …)`"));
        }
        let mut members = Vec::new();
        for m in &items[1..] {
            members.push(self.parse_type_syn(m)?);
        }
        self.anyof_of(&members, s.span())
    }

    /// `(allof …)`, of `parse_type_list_found`.
    fn parse_type_allof(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        if items.len() < 3 {
            return Err(FxError::at(s.span(), "`(allof (subr …) (subr …) …)`"));
        }
        let mut members = Vec::new();
        for m in &items[1..] {
            let t = self.parse_type_syn(m)?;
            let t = self.arena.resolve(t);
            match self.arena.get(t).clone() {
                Ty::AllOf(ms) => members.extend(ms),
                Ty::Subr { .. } | Ty::Product(..) => members.push(t),
                _ => {
                    return Err(FxError::at(
                        m.span(),
                        format!("a member of an `allof` is a `subr` type, or a product of them, and this is a {}", self.show_ty(t)),
                    ));
                }
            }
        }
        self.allof_of(&members, s.span())
    }

    /// `(mu …)`, of `parse_type_list_found`.
    fn parse_type_mu(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, name, body] = &items[..] else {
            return Err(FxError::at(s.span(), "`(mu name type)`"));
        };
        let name = name.sym().ok_or_else(|| FxError::at(name.span(), "a name"))?;
        let depth = self.dscope.len();
        let slot = self.arena.ty(Ty::Link(None));
        self.dscope.push((name, DScope::Rec(slot)));
        let t = self.parse_type_syn(body);
        self.dscope.truncate(depth);
        self.arena.set_link(slot, t?);
        self.grounded(slot, s.span())?;
        Ok(slot)
    }

    /// `(listof …)`, of `parse_type_list_found`.
    fn parse_type_listof(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        // FX-87's `listof`: a pair whose tail is the list itself, or
        // the empty list, `nil`. Without a region, `acyclic`
        // (`TODO.md` §198).
        let (t, r) = match &items[..] {
            [_, t] => {
                let acyclic = Syn::named(s.span(), "acyclic", &mut self.interner);
                (self.parse_type_syn(t)?, self.parse_region(&acyclic)?)
            }
            [_, t, r] => (self.parse_type_syn(t)?, self.parse_region(r)?),
            _ => return Err(FxError::at(s.span(), "`(listof type [region])`")),
        };
        let slot = self.arena.ty(Ty::Link(None));
        let pair = self.arena.ty(Ty::Pair(t, slot, r, true));
        self.arena.set_link(slot, pair);
        Ok(slot)
    }

    /// `(prompt-tag …)`, of `parse_type_list_found`.
    fn parse_type_prompt_tag(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, a, h, d, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(prompt-tag answer payload effect region)`"));
        };
        let answer = self.parse_type_syn(a)?;
        let payload = self.parse_type_syn(h)?;
        let effect = self.parse_effect(d)?;
        let region = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::PromptTag { answer, payload, effect, region }))
    }

    /// `(composable …)` / `(oneshot …)`, of `parse_type_list_found`.
    fn parse_type_composable(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let once = self.head(&items) == Some("oneshot");
        let [_, t, a, d, r] = &items[..] else {
            let head = if once { "oneshot" } else { "composable" };
            return Err(FxError::at(s.span(), format!("`({head} argument answer effect region)`")));
        };
        let arg = self.parse_type_syn(t)?;
        let answer = self.parse_type_syn(a)?;
        let effect = self.parse_effect(d)?;
        let region = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::Composable { arg, answer, effect, region, once }))
    }

    /// `(bloblet …)`, of `parse_type_list_found`.
    fn parse_type_bloblet(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, fields, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(bloblet (fields type …) region)`"));
        };
        let parts = self.items(fields, "`(fields type …)`")?.to_vec();
        if parts.first().and_then(|h| h.sym()).map(|h| self.name(h)) != Some("fields") {
            return Err(FxError::at(fields.span(), "`(fields type …)`; a frozen bloblet's region is `(const r)`"));
        }
        let fields = parts[1..].iter().map(|t| self.parse_type_syn(t)).collect::<R<Vec<_>>>()?;
        let region = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::Bloblet { fields, region }))
    }

    /// A sum's, a product's or a tuple's items, less a last `#:at R`, and
    /// its region: `R`, or the heap's frozen data's, `acyclic`, without it
    /// (`docs/fx26.md`, "Sums and products in a place").
    pub(crate) fn parse_at<'s>(&self, items: &'s [Syn]) -> R<(&'s [Syn], Region)> {
        match items {
            [rest @ .., k, r] if rest.len() >= 1 && matches!(k.view(), V::Keyword(w) if self.name(w) == "at") => Ok((rest, self.parse_region(r)?)),
            _ => match items.iter().find(|k| matches!(k.view(), V::Keyword(w) if self.name(w) == "at")) {
                Some(k) => Err(FxError::at(k.span(), "`#:at region` last, after the parts")),
                None => Ok((items, Region::DATA)),
            },
        }
    }

    /// `(productof …)` / `(sumof …)`, of `parse_type_list_found`.
    fn parse_type_productof(&mut self, items: &[Syn]) -> R<TyId> {
        let (items, region) = self.parse_at(items)?;
        let mut parts = Vec::new();
        for p in &items[1..] {
            let pair = self.items(p, "`(label type)`")?.to_vec();
            let [label, t] = &pair[..] else {
                return Err(FxError::at(p.span(), "`(label type)`"));
            };
            let label = self.label(label)?;
            if parts.iter().any(|(l, _)| *l == label) {
                return Err(FxError::at(p.span(), format!("`{}` appears twice", self.name(label))));
            }
            parts.push((label, self.parse_type_syn(t)?));
        }
        let product = self.head(&items) == Some("productof");
        Ok(self.arena.ty(if product { Ty::Product(parts, region) } else { Ty::Sum(parts, region) }))
    }

    /// `(select #%toplevel t)` or `(select #%fx t)`, of `parse_type_list_found`.
    fn parse_type_select_qualified(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, m, t] = &items[..] else {
            return Err(FxError::at(s.span(), "`(select #%toplevel type)` or `(select #%fx type)`"));
        };
        // The modules its `select`s name found here too, not where the
        // type is checked (`resolve_selects`), as the top level has them.
        let standard = m.sym().is_some_and(|m| self.name(m) == "#%fx");
        let outer = self.hidden.replace(self.toplevel_hidden(standard));
        let r = self.parse_type_syn(t).and_then(|ty| self.resolve_selects(ty, s.span()));
        self.hidden = outer;
        r
    }

    /// `(select m t)`, `t` a description, not a name, of
    /// `parse_type_list_found`.
    fn parse_type_select_desc(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let (m, t) = (items[1].sym().expect("matched"), &items[2]);
        let outer = self.hidden.replace(self.toplevel_hidden(true));
        let r = self.with_types_of(m, None, |c| c.parse_type_syn(t)).and_then(|(ty, _)| self.resolve_selects(ty, s.span()));
        self.hidden = outer;
        r
    }

    /// `(select m t)`, of `parse_type_list_found`.
    fn parse_type_select(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, m, n] = &items[..] else {
            return Err(FxError::at(s.span(), "`(select module name)`"));
        };
        let (Some(m), Some(n)) = (self.selected_module(m)?, n.sym()) else {
            return Err(FxError::at(s.span(), "`(select module name)`: a module's name, or a path to one, and a component's"));
        };
        self.select_of(m, n, s.span())
    }

    /// The module a `select` names: a variable, or a path's name
    /// (`module_named`).
    pub(crate) fn selected_module(&mut self, m: &Syn) -> R<Option<Sym>> {
        match m.sym() {
            Some(n) => self.opened_named(n, m.span()).map(Some),
            None => self.module_named(m),
        }
    }

    /// `(arrayof …)`, of `parse_type_list_found`.
    fn parse_type_arrayof(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, t, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(arrayof type region)`"));
        };
        // With a length, a literal or a size (`finite`, a size
        // variable, a sum of sizes), a flat array (`TODO.md` §77), so
        // a `define-type` may name one.
        if self.size_written(r) {
            return self.parse_flat(s);
        }
        let t = self.parse_type_syn(t)?;
        let r = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::Array(t, Size::Finite, r)))
    }

    /// `(narrayof …)`, of `parse_type_list_found`.
    fn parse_type_narrayof(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, t, n, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(narrayof type size region)`"));
        };
        let t = self.parse_type_syn(t)?;
        let n = self.parse_size(n)?;
        let r = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::Array(t, n, r)))
    }

    /// `(load-moduleof …)` / `(load-input-moduleof …)`, of `parse_type_list_found`.
    fn parse_type_load_moduleof(&mut self, s: &Syn, items: &[Syn], loader: &str) -> R<TyId> {
        let input = loader == "load-input-moduleof";
        let usage = format!("`({loader} \"file\" argument …)`");
        let Some(V::Str(path)) = items.get(1).map(|p| p.view()) else {
            return Err(FxError::at(s.span(), usage));
        };
        let path = path.clone();
        let name = self.load_name(s.span(), &path, input)?;
        let Some(made) = self.lookup(name) else {
            return Err(FxError::at(s.span(), format!("`{path}` is not loaded here")));
        };
        // A file of module parameters is loaded as a `load-input`
        // file is (`modules_made`), its global's key so.
        let input = input || self.name(name).starts_with("§shared:input:");
        let made = if input { self.module_val(made, "input").expect("a `load-input` file's module gives `input`") } else { made };
        self.type_made(made, &items[2..], s.span(), &path)
    }

    /// `(mark-key …)`, of `parse_type_list_found`.
    fn parse_type_mark_key(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, t, r] = &items[..] else {
            return Err(FxError::at(s.span(), "`(mark-key type region)`"));
        };
        let t = self.parse_type_syn(t)?;
        let r = self.parse_region(r)?;
        Ok(self.arena.ty(Ty::MarkKey(t, r)))
    }


    /// `(dletrec ((name type) …) type)`: recursive types, as cycles in the
    /// arena. Each name gets a forwarding slot before any body is parsed, so
    /// the bodies — and each other — can refer to it.
    fn parse_dletrec(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, bindings, body] = items else {
            return Err(FxError::at(s.span(), "`(dletrec ((name type) …) type)`"));
        };
        let depth = self.dscope.len();
        let result = (|| {
            let mut slots = Vec::new();
            for b in self.items(bindings, "dletrec bindings")?.to_vec() {
                let pair = self.items(&b, "a dletrec binding")?.to_vec();
                let [name, def] = &pair[..] else {
                    return Err(FxError::at(b.span(), "a dletrec binding is `(name type)`"));
                };
                let name = name.sym().ok_or_else(|| FxError::at(name.span(), "a name"))?;
                let slot = self.arena.ty(Ty::Link(None));
                self.dscope.push((name, DScope::Rec(slot)));
                slots.push((slot, def.clone()));
            }
            for (slot, def) in &slots {
                let t = self.parse_type_syn(def)?;
                self.arena.set_link(*slot, t);
            }
            for (slot, _) in &slots {
                self.grounded(*slot, s.span())?;
            }
            for (slot, _) in &slots {
                self.no_knot(*slot, s.span())?;
            }
            self.parse_type_syn(body)
        })();
        self.dscope.truncate(depth);
        result
    }

    /// Whether the recursive type at `slot`, its knot tied, is built from
    /// a constructor (`grounded_only`); and the unions read before it was,
    /// checked now that their members are known.
    pub(crate) fn grounded(&mut self, slot: TyId, span: fixpt_read::Span) -> R<()> {
        self.grounded_only(slot, span)?;
        self.check_pending_unions()
    }

    /// A name defined as another name, round a loop, describes nothing.
    fn grounded_only(&self, slot: TyId, span: fixpt_read::Span) -> R<()> {
        // A description function applied is no constructor either: what it
        // gives may be what it was given, so a cycle through applications
        // alone may be no type at all once the function is known (Rémy's
        // condition: recursion only at the base kind; `crate::kinds`).
        if self.through_apps(slot, slot, &mut Default::default()) {
            return Err(FxError::at(span, "a recursive type must be built from a constructor, not only from names"));
        }
        let mut seen = fixpt_hash::HashSet::default();
        let mut id = slot;
        loop {
            let next = match self.arena.get_raw(id) {
                // A `poly` is no constructor either: a cycle through `poly`s
                // alone describes no type, and unfolding it would never end.
                Ty::Link(Some(next)) | Ty::Poly { body: next, .. } => *next,
                // Nor is a generative type whose representation is one of
                // what it is given: it is that (`docs/research/
                // soundness-findings.md`, A2).
                Ty::Named { which, args } => match self.named_head(*which, args) {
                    Some(next) => next,
                    None => return Ok(()),
                },
                _ => return Ok(()),
            };
            if !seen.insert(id) {
                return Err(FxError::at(span, "a recursive type must be built from a constructor, not only from names"));
            }
            id = next;
        }
    }

    /// Whether `start` is reached again from `id` through forwarding links,
    /// `poly`s and the descriptions given to functions applied: a cycle
    /// with no constructor on it.
    fn through_apps(&self, id: TyId, start: TyId, seen: &mut crate::ast::TySet) -> bool {
        if !seen.insert(id) {
            return false;
        }
        let next: Vec<TyId> = match self.arena.get_raw(id) {
            Ty::Link(Some(n)) => vec![*n],
            Ty::Poly { body, .. } => vec![*body],
            Ty::App { args, .. } => args.iter().filter_map(|d| if let D::Type(t) = d { Some(*t) } else { None }).collect(),
            _ => Vec::new(),
        };
        next.into_iter().any(|n| n == start || self.through_apps(n, start, seen))
    }

    /// The type the `which`th generative type, given `args`, is at its
    /// head, if its representation is one of its type parameters, perhaps
    /// through other such generative types: what it is given there. `None`
    /// if its representation has a constructor at its head.
    fn named_head(&self, mut which: u32, args: &[D]) -> Option<TyId> {
        let mut args = args.to_vec();
        let mut seen = fixpt_hash::HashSet::default();
        while seen.insert(which) {
            let g = &self.generatives[which as usize];
            let param = |t: TyId| match self.arena.get(self.arena.resolve(t)) {
                Ty::Var(v) => g.params.iter().position(|(p, _)| p == v),
                _ => None,
            };
            match self.arena.get(self.arena.resolve(g.rep)) {
                Ty::Var(_) => {
                    return match args.get(param(g.rep)?) {
                        Some(D::Type(t)) => Some(*t),
                        _ => None,
                    };
                }
                Ty::Named { which: h, args: inner } => {
                    args = inner
                        .iter()
                        .map(|d| match d {
                            D::Type(t) => param(*t).and_then(|i| args.get(i).cloned()).unwrap_or(d.clone()),
                            _ => d.clone(),
                        })
                        .collect();
                    which = *h;
                }
                _ => return None,
            }
        }
        None
    }

    /// `(define-type (name (param kind) …) type)`: bind a parametric
    /// abbreviation. Nothing is parsed until it is used.
    /// A family's body, as syntax in the table now held.
    pub(crate) fn family_body(&mut self, body: &FamilyBody) -> R<Syn> {
        match body {
            FamilyBody::Kept(k) => Ok(k.get()),
            FamilyBody::Text(t) => Ok(self.read_plain(t)?[0]),
        }
    }

    pub(crate) fn define_type_family(&mut self, name: Sym, params: &Syn, body: FamilyBody) -> R<()> {
        let mut ps = Vec::new();
        for p in self.items(params, "`(name kind)`")?.to_vec() {
            let pair = self.items(&p, "`(name kind)`")?.to_vec();
            let [n, k] = &pair[..] else {
                return Err(FxError::at(p.span(), "a parameter is `(name kind)`"));
            };
            let n = n.sym().ok_or_else(|| FxError::at(n.span(), "a parameter's name"))?;
            ps.push((n, self.parse_kind(k)?));
        }
        self.dscope.push((name, DScope::Abbrev { params: ps, body }));
        Ok(())
    }

    /// A use of a type family: its body, parsed with each parameter bound
    /// to the description given for it. A use inside the body with the same
    /// descriptions, as `(tree r)` in `tree`'s own, is the type being made:
    /// a knot, as `dletrec` ties. One with others expands again, so a
    /// family whose descriptions grow as it recurses never ends, and is
    /// stopped.
    fn expand_abbrev(&mut self, s: &Syn, name: Sym, params: &[(Sym, Kind)], body: &Syn, args: &[Syn]) -> R<TyId> {
        if args.len() != params.len() {
            return Err(FxError::at(s.span(), format!("`{}` takes {} description(s), and has {}", self.name(name), params.len(), args.len())));
        }
        if self.expanding > 64 {
            return Err(FxError::at(
                s.span(),
                format!("`{}` expands without end: a type family may mention itself only with the same descriptions", self.name(name)),
            ));
        }
        let mut bound = Vec::new();
        let mut key = Vec::new();
        for ((p, k), a) in params.iter().zip(args) {
            let (d, arg) = match k {
                Kind::Type | Kind::Data | Kind::Sendable | Kind::Flat => {
                    let t = if *k == Kind::Flat { self.parse_flat(a)? } else { self.parse_type_syn(a)? };
                    (DScope::Rec(t), crate::parse::FamilyArg::Ty(self.arena.resolve(t)))
                }
                Kind::Region | Kind::Place => {
                    let r = if *k == Kind::Region { self.parse_region(a)? } else { self.parse_place(a)? };
                    (DScope::Region(r), crate::parse::FamilyArg::Region(r))
                }
                Kind::Effect => {
                    let e = self.parse_effect(a)?;
                    (DScope::Eff(e.clone()), crate::parse::FamilyArg::Eff(e))
                }
                Kind::Size => {
                    let z = self.parse_size(a)?;
                    (DScope::SizeVal(z.clone()), crate::parse::FamilyArg::Size(z))
                }
                Kind::Conv => {
                    let c = self.parse_conv(a)?;
                    (DScope::ConvVal(c), crate::parse::FamilyArg::Conv(c))
                }
                Kind::Arrow(_) => {
                    let f = self.parse_fun(a, Some(*k))?;
                    (DScope::Fun(f), crate::parse::FamilyArg::Fun(self.arena.resolve(f)))
                }
            };
            bound.push((*p, d));
            key.push(arg);
        }
        if let Some((_, _, slot)) = self.knots.iter().rev().find(|(n, k, _)| *n == name && *k == key) {
            return Ok(*slot);
        }
        let slot = self.arena.ty(Ty::Link(None));
        self.knots.push((name, key, slot));
        let depth = self.dscope.len();
        self.dscope.extend(bound);
        self.expanding += 1;
        let r = self.parse_type_syn(body);
        self.expanding -= 1;
        self.dscope.truncate(depth);
        self.knots.pop();
        let t = r?;
        self.arena.set_link(slot, t);
        self.grounded(slot, s.span())?;
        Ok(slot)
    }

    /// A size: a natural literal, `finite` (some number not known), a size
    /// variable, `(+ size …)`, or `(- size k)`.
    /// Whether `s` is written as a size, not a region: a natural literal,
    /// `finite`, a size variable or value, or `(+ …)` or `(- …)`.
    pub(crate) fn size_written(&self, s: &Syn) -> bool {
        if self.literal_int(s).is_some_and(|k| k >= 0) {
            return true;
        }
        if let Some(x) = s.sym() {
            return self.name(x) == "finite" || matches!(self.lookup_desc(x), Some(DScope::Var(_, Kind::Size) | DScope::SizeVal(_)));
        }
        matches!(s.list().as_deref().and_then(|l| l.first()).and_then(|h| h.sym()).map(|h| self.name(h)), Some("+" | "-"))
    }

    pub(crate) fn parse_size(&mut self, s: &Syn) -> R<Size> {
        let usage = "a size is a natural number, `finite`, a size variable, `(+ size …)` or `(- size k)`";
        if let Some(n) = self.literal_int(s)
            && n >= 0
        {
            return Ok(Size::lit(n));
        }
        if let Some(x) = s.sym() {
            if self.name(x) == "finite" {
                return Ok(Size::Finite);
            }
            return match self.lookup_desc(x) {
                Some(DScope::Var(v, Kind::Size)) => Ok(Size::var(v)),
                Some(DScope::SizeVal(z)) => Ok(z),
                _ => Err(FxError::at(s.span(), usage)),
            };
        }
        let items = self.items(s, "a size")?.to_vec();
        match (self.head(&items).unwrap_or(""), &items[..]) {
            ("+", [_, rest @ ..]) if !rest.is_empty() => {
                let mut out = Size::lit(0);
                for r in rest {
                    let z = self.parse_size(r)?;
                    out = out.add_scaled(&z, 1);
                }
                Ok(out)
            }
            ("-", [_, a, k]) => {
                let a = self.parse_size(a)?;
                match self.literal_int(k) {
                    Some(k) if k >= 0 => Ok(a.plus(-k)),
                    _ => Err(FxError::at(k.span(), usage)),
                }
            }
            _ => Err(FxError::at(s.span(), usage)),
        }
    }

    /// What `(proves prop)` states: its type, with the lemma kept pending.
    fn parse_proves(&mut self, prop: &Syn, usage: &str) -> R<TyId> {
        let items = self.items(prop, "a proposition")?.to_vec();
        let (binders, conclusion, hyps) = match self.head(&items).unwrap_or("") {
            "poly" => match &items[..] {
                [_, bs, c, hs @ ..] => (self.parse_binders(bs)?, c.clone(), hs.to_vec()),
                _ => return Err(FxError::at(prop.span(), usage)),
            },
            "<=" => (Vec::new(), prop.clone(), Vec::new()),
            _ => return Err(FxError::at(prop.span(), usage)),
        };
        let le = |c: &mut Checker, s: &Syn| -> R<(TyId, TyId)> {
            match c.items(s, "a proposition")?.to_vec().as_slice() {
                [h, a, b] if h.sym().is_some_and(|h| c.name(h) == "<=") => Ok((c.parse_type_syn(a)?, c.parse_type_syn(b)?)),
                _ => Err(FxError::at(s.span(), "a proposition is `(<= type type)`")),
            }
        };
        let (lhs, rhs) = le(self, &conclusion)?;
        let mut hs = Vec::new();
        for h in &hyps {
            hs.push(le(self, h)?);
        }
        let spin = Effect::atom(Atom::Spin);
        let mut params: Vec<TyId> =
            hs.iter().map(|(x, y)| self.arena.ty(Ty::Subr { conv: self.conv_default, effect: spin.clone(), params: vec![*x], result: *y, spec: None })).collect();
        params.push(lhs);
        let body = self.arena.ty(Ty::Subr { conv: self.conv_default, effect: spin, params, result: rhs, spec: None });
        let t = if binders.is_empty() { body } else { self.arena.ty(Ty::Poly { binders: binders.clone(), body }) };
        self.pending_lemma = Some(crate::lemma::Lemma { binders, lhs, rhs, hyps: hs, by: None });
        Ok(t)
    }

    /// `(name d …)` for the `g`th generative type: a node, never expanded.
    fn apply_generative(&mut self, s: &Syn, g: u32, args: &[Syn]) -> R<TyId> {
        let params = self.generatives[g as usize].params.clone();
        if args.len() != params.len() {
            let name = self.name(self.generatives[g as usize].name).to_string();
            return Err(FxError::at(s.span(), format!("`{name}` takes {} description(s), and has {}", params.len(), args.len())));
        }
        let mut ds = Vec::new();
        for ((_, k), a) in params.iter().zip(args) {
            ds.push(match k {
                Kind::Type | Kind::Data | Kind::Sendable => D::Type(self.parse_type_syn(a)?),
                Kind::Flat => D::Type(self.parse_flat(a)?),
                Kind::Region => D::Region(self.parse_region(a)?),
                Kind::Place => D::Region(self.parse_place(a)?),
                Kind::Effect => D::Effect(self.parse_effect(a)?),
                Kind::Size => D::Size(self.parse_size(a)?),
                Kind::Conv => D::Conv(self.parse_conv(a)?),
                Kind::Arrow(_) => D::Fun(self.parse_fun(a, Some(*k))?),
            });
        }
        let t = self.arena.ty(Ty::Named { which: g, args: ds });
        // What it holds may keep a procedure that reaches itself.
        self.no_knot(t, s.span())?;
        Ok(t)
    }

    /// `define-generative` form `items`'s parts: its head, its
    /// representation, and its conversions' names, `#:seal mk #:unseal get`
    /// (`docs/research/generative-types.md` §7), which it must name: no
    /// name is made from the type's. After them, what else it says
    /// ([`GenerativeParts`]).
    pub(crate) fn generative_parts(&mut self, items: &[Syn], span: fixpt_read::Span) -> R<GenerativeParts> {
        let usage = "`(define-generative name type #:seal name #:unseal name)`, or `(define-generative (name (param kind) …) type …)`, `#:invariant (x p) #:witness e`, `#:identity-via-rep` or `#:show \"text\"` after";
        let (head, rep, rest) = match items {
            [_, head, rep, rest @ ..] => (head, rep, rest),
            _ => return Err(FxError::at(span, usage)),
        };
        let (mut seal, mut unseal, mut via, mut show, mut invariant) = (None, None, false, None, None);
        let mut rest = rest.iter();
        while let Some(k) = rest.next() {
            // After both conversions, as the kernel reads the form's shape
            // (`macros-kernel.fx`): else its usage error.
            let named = seal.is_some() && unseal.is_some();
            if let V::Keyword(w) = k.view()
                && self.interner.name(w) == "identity-via-rep"
                && !via
                && named
            {
                via = true;
                continue;
            }
            if let V::Keyword(w) = k.view()
                && self.interner.name(w) == "show"
                && show.is_none()
                && named
            {
                match rest.next().map(|s| s.view()) {
                    Some(V::Str(s)) => show = Some(s),
                    _ => return Err(FxError::at(k.span(), usage)),
                }
                continue;
            }
            // What each of its values satisfies, and one that does.
            if let V::Keyword(w) = k.view()
                && self.interner.name(w) == "invariant"
                && invariant.is_none()
                && named
            {
                let said = rest.next().and_then(|s| s.list());
                let word = rest.next().map(|s| s.view());
                let witnessed = matches!(word, Some(V::Keyword(w)) if self.interner.name(w) == "witness");
                match (said.as_deref(), rest.next()) {
                    (Some([x, p]), Some(e)) if x.sym().is_some() && witnessed => invariant = Some((*x, *p, *e)),
                    _ => return Err(FxError::at(k.span(), INVARIANT_USAGE)),
                }
                continue;
            }
            let slot = match k.view() {
                V::Keyword(w) if self.interner.name(w) == "seal" => &mut seal,
                V::Keyword(w) if self.interner.name(w) == "unseal" => &mut unseal,
                _ => return Err(FxError::at(k.span(), usage)),
            };
            match rest.next() {
                Some(n) if n.sym().is_some() && slot.is_none() => *slot = Some(n.clone()),
                _ => return Err(FxError::at(k.span(), usage)),
            }
        }
        match (seal, unseal) {
            (Some(s), Some(u)) => Ok(GenerativeParts { head: *head, rep: *rep, seal: s, unseal: u, via_rep: via, show, invariant }),
            (None, None) => {
                let listed = head.list();
                let name = match listed.as_deref() {
                    Some([n, ..]) => n.clone(),
                    _ => head.clone(),
                };
                let n = name.sym().ok_or_else(|| FxError::at(name.span(), "a generative type's name"))?;
                Err(FxError::at(span, unnamed_conversions(self.interner.name(n))))
            }
            _ => Err(FxError::at(span, "a generative type's conversions are named both, `#:seal` and `#:unseal`: one alone, not yet")),
        }
    }

    /// `(define-generative (name (param kind [+|-]) …) rep)`, or with no
    /// parameters `(define-generative name rep)`: a new type, equal only to
    /// itself, whose values are `rep`'s, converted by the conversions its
    /// form names ([`generative_parts`](Self::generative_parts)). A parameter is invariant unless marked `+` (covariant)
    /// or `-` (contravariant), which `rep` must bear out.
    pub(crate) fn define_generative(&mut self, head: &Syn, rep: &Syn) -> R<Sym> {
        Ok(self.define_generatives(&[(*head, *rep)])?[0])
    }

    /// New types made together, each a head and a representation, as
    /// [`define_generative`](Self::define_generative)'s, any naming any
    /// (`TODO.md` §374). The one place the top level's are made. Every name
    /// is made before any representation is read, and what is asked of a
    /// representation, that it bears out its parameters' variances and ties
    /// no knot, is asked once all are known: asked sooner, it would be of a
    /// type not made yet, which says nothing.
    pub(crate) fn define_generatives(&mut self, members: &[(Syn, Syn)]) -> R<Vec<Sym>> {
        let depth = self.dscope.len();
        let mut made = Vec::new();
        for (head, _) in members {
            let r = self.generative_head(head);
            self.dscope.truncate(depth);
            let (name, params, variance) = r?;
            made.push((name, self.generatives.len() as u32));
            let rep = self.arena.ty(Ty::Link(None));
            self.generatives.push(crate::check::Generative { name, params, variance, rep, via_rep: false, show: None, datatype: false, invariants: Vec::new(), witness: None });
        }
        let names: Vec<_> = made.iter().map(|(n, g)| (*n, DScope::Generative(*g))).collect();
        self.dscope.extend(names.iter().cloned());
        let inner = self.dscope.len();
        let mut reps = Vec::new();
        for ((_, rep), (_, g)) in members.iter().zip(&made) {
            // Its own name after its parameters, as it was read alone.
            for (v, k) in self.generatives[*g as usize].params.clone() {
                let n = self.arena.dvar_name(v);
                if n != self.generatives[*g as usize].name {
                    self.dscope.push((n, DScope::Var(v, k)));
                }
            }
            let r = self.parse_type_syn(rep);
            self.dscope.truncate(inner);
            match r {
                Ok(t) => reps.push(t),
                Err(e) => {
                    self.dscope.truncate(depth);
                    return Err(e);
                }
            }
        }
        for ((_, g), t) in made.iter().zip(&reps) {
            let slot = self.generatives[*g as usize].rep;
            self.arena.set_link(slot, *t);
        }
        let asked = members.iter().zip(&made).zip(&reps).try_for_each(|(((_, rep), (_, g)), t)| {
            self.check_variance(*g, rep.span())?;
            self.no_knot(*t, rep.span())
        });
        if asked.is_err() {
            self.dscope.truncate(depth);
        }
        asked.map(|()| made.iter().map(|(n, _)| *n).collect())
    }

    /// The `g`th generative type's representation, read before any module
    /// was bound, now that a conversion is defined, and with it all its form
    /// follows: what a module's type gives it (`(select m t)`) found, and
    /// what was asked of it asked again, as of a `select` it says nothing.
    /// As the FX-26 checker's `k-settle-generative`.
    pub(crate) fn settle_generative(&mut self, g: u32, span: fixpt_read::Span) -> R<()> {
        let slot = self.generatives[g as usize].rep;
        let rep = self.arena.resolve(slot);
        let found = self.resolve_selects(rep, span)?;
        let found = self.arena.resolve(found);
        if found != rep {
            self.arena.set_link(slot, found);
        }
        self.check_variance(g, span)?;
        self.no_knot(found, span)
    }

    /// A generative type's head, `name` or `(name (param kind [+|-]) …)`:
    /// its name, its parameters, left in scope, and their variances.
    #[allow(clippy::type_complexity)]
    fn generative_head(&mut self, head: &Syn) -> R<(Sym, Vec<(DVar, Kind)>, Vec<Variance>)> {
        let listed = head.list();
        let (name, params) = match listed.as_deref() {
            Some([n, ps @ ..]) => (n, ps.to_vec()),
            _ => (head, Vec::new()),
        };
        let name = name.sym().ok_or_else(|| FxError::at(name.span(), "a generative type's name"))?;
        let mut binders = Vec::new();
        let mut declared = Vec::new();
        for p in &params {
            let (n, k, v) = match self.items(p, "a parameter")?.as_slice() {
                [n, k] => (n.clone(), k.clone(), Variance::Inv),
                [n, k, v] => {
                    let v = match v.sym().map(|x| self.name(x)) {
                        Some("+") => Variance::Co,
                        Some("-") => Variance::Contra,
                        _ => return Err(FxError::at(v.span(), "a parameter's variance is `+` or `-`")),
                    };
                    (n.clone(), k.clone(), v)
                }
                _ => return Err(FxError::at(p.span(), "a parameter is `(name kind)`, `(name kind +)` or `(name kind -)`")),
            };
            let n = n.sym().ok_or_else(|| FxError::at(n.span(), "a parameter's name"))?;
            let kind = self.parse_kind(&k)?;
            if v != Variance::Inv && matches!(kind, Kind::Region | Kind::Place) {
                return Err(FxError::at(p.span(), "a region or place parameter is invariant: it names where data is"));
            }
            if v != Variance::Inv && matches!(kind, Kind::Arrow(_)) {
                return Err(FxError::at(p.span(), "a description function parameter is invariant"));
            }
            let dv = self.arena.dvar_of(n, kind);
            self.dscope.push((n, DScope::Var(dv, kind)));
            binders.push((dv, kind));
            declared.push(v);
        }
        Ok((name, binders, declared))
    }

    /// `(define-type name type)`: `name` stands for the type from here on,
    /// and may appear in its own definition — a one-binding `dletrec` that
    /// stays in scope.
    pub(crate) fn define_type(&mut self, name: Sym, def: &Syn, span: fixpt_read::Span) -> R<TyId> {
        // Declared ahead: its slot is in scope already; fill it, and check
        // it grounded once every slot is filled.
        if let Some(i) = self.ahead.iter().position(|(n, _)| *n == name) {
            let (_, slot) = self.ahead.remove(i);
            let t = self.parse_type_syn(def)?;
            self.arena.set_link(slot, t);
            self.ahead_filled.push((slot, span));
            return Ok(slot);
        }
        let slot = self.arena.ty(Ty::Link(None));
        let depth = self.dscope.len();
        self.dscope.push((name, DScope::Rec(slot)));
        let r = self.parse_type_syn(def).and_then(|t| {
            self.arena.set_link(slot, t);
            self.grounded(slot, span)
        });
        if r.is_err() {
            self.dscope.truncate(depth);
        }
        if r.is_ok() {
            self.note_closed(slot);
        }
        r.map(|()| slot)
    }

    /// `slot`, a type a `define-type` named, noted if it is data that
    /// mentions no variable: it keeps its name (`closed_named`). Once its
    /// knot is tied, or every slot declared ahead filled.
    pub(crate) fn note_closed(&mut self, slot: TyId) {
        if self.closed_data(slot, &mut Default::default()) {
            self.closed_named.insert(self.arena.resolve(slot));
        }
    }

    /// The abstract type of a module's generative type of head `head`, at
    /// `span`: its name, put in scope, its variable, of an arrow kind if it
    /// has parameters (a type constructor, `crate::kinds`), that kind, and
    /// its parameters.
    fn abstract_head(&mut self, span: fixpt_read::Span, head: &Syn) -> R<(Sym, DVar, Kind, Vec<(DVar, Kind)>)> {
        let listed = head.list();
        let (n, params) = match listed.as_deref() {
            Some([n, ps @ ..]) if !ps.is_empty() => (*n, Some(Syn::lst(span, ps.to_vec()))),
            _ => (*head, None),
        };
        let name = n.sym().ok_or_else(|| FxError::at(n.span(), "a name"))?;
        let depth = self.dscope.len();
        let binders = match &params {
            Some(ps) => self.parse_binders(ps)?,
            None => Vec::new(),
        };
        self.dscope.truncate(depth);
        let kind = if binders.is_empty() { Kind::Type } else { self.arena.arrow(binders.iter().map(|(_, k)| *k).collect(), Kind::Type) };
        let var = self.arena.dvar_of(name, kind);
        if kind != Kind::Type {
            self.abstract_funs.insert(var);
        }
        self.dscope.push((name, DScope::Var(var, kind)));
        Ok((name, var, kind, binders))
    }

    /// The module item of abstract type `made`, its representation `rep`, a
    /// function of its parameters if it has any, and its conversions `up`
    /// and `down`, each the identity, made as a closure is.
    fn abstract_item(&mut self, span: fixpt_read::Span, made: (Sym, DVar, Kind, Vec<(DVar, Kind)>), rep: &Syn, (up, down): (Sym, Sym), via_rep: bool, datatype: bool) -> R<ModItem> {
        let (name, var, _, binders) = made;
        let inner = self.dscope.len();
        for (v, k) in &binders {
            self.dscope.push((self.arena.dvar_name(*v), DScope::Var(*v, *k)));
        }
        let rep = self.parse_type_syn(rep);
        self.dscope.truncate(inner);
        let rep = rep?;
        let rep = if binders.is_empty() { rep } else { self.arena.ty(Ty::Lam { params: binders, body: D::Type(rep) }) };
        let x = self.interner.intern("x");
        let identity = |p: &mut Self| {
            let body = p.arena.exp(span, Exp::Var(x));
            p.arena.exp(span, Exp::Lambda { params: vec![(x, None)], body })
        };
        let (up_fn, down_fn) = (identity(self), identity(self));
        Ok(ModItem::Abs { name, var, rep, up, down, up_fn, down_fn, via_rep, datatype })
    }

    /// Whether `s` is written as an effect: `pure`, `spin`, a name bound
    /// to one, or one of `parse_effect`'s atoms or `maxeff`.
    pub(crate) fn effect_shaped(&self, s: &Syn) -> bool {
        if let Some(sym) = s.sym() {
            return matches!(self.name(sym), "pure" | "spin" | "nondet" | "stage" | "gensym" | "flush") || matches!(self.lookup_desc(sym), Some(DScope::Eff(_) | DScope::Var(_, Kind::Effect)));
        }
        matches!(
            self.head(&self.items(s, "").unwrap_or_default()),
            Some("read" | "write" | "alloc" | "goto" | "comefrom" | "await" | "init" | "send" | "receive" | "io" | "maxeff")
        )
    }

    /// A `proj` argument. Which kind it is shows in its shape — `@x` is a
    /// region, `pure` and `(read …)`, `(maxeff …)` and the like are effects —
    /// or, for a bare name, in how the name is bound; the checker confirms it
    /// against the binder when it sees the `poly` being projected.
    pub(crate) fn parse_d(&mut self, s: &Syn) -> R<D> {
        if let Some(r) = self.read_qualified(s, Self::parse_d) {
            return r;
        }
        // A natural number can only be a size.
        if self.literal_int(s).is_some() {
            return Ok(D::Size(self.parse_size(s)?));
        }
        if let Some(sym) = s.sym() {
            let name = self.name(sym);
            if name.starts_with('@') {
                return Ok(D::Region(self.region_constant(sym)));
            }
            if name == "pure" {
                return Ok(D::Effect(Effect::pure()));
            }
            if name == "spin" {
                return Ok(D::Effect(Effect::atom(Atom::Spin)));
            }
            if name == "nondet" {
                return Ok(D::Effect(Effect::atom(Atom::Nondet)));
            }
            if name == "stage" {
                return Ok(D::Effect(Effect::atom(Atom::Stage)));
            }
            if name == "gensym" {
                return Ok(D::Effect(Effect::atom(Atom::Gensym)));
            }
            if name == "flush" {
                return Ok(D::Effect(Effect::atom(Atom::Flush)));
            }
            if name == "const" {
                return Ok(D::Region(Region::Frozen(None, false)));
            }
            if name == "acyclic" {
                return Ok(D::Region(Region::Frozen(None, true)));
            }
            if name == "finite" {
                return Ok(D::Size(Size::Finite));
            }
            if name == "heap" {
                return Ok(D::Region(Region::Heap));
            }
            return match self.lookup_desc(sym) {
                Some(DScope::Var(_, Kind::Arrow(_)) | DScope::Fun(_)) => Ok(D::Fun(self.parse_fun(s, None)?)),
                Some(DScope::Abbrev { params, .. }) if !params.is_empty() => Ok(D::Fun(self.parse_fun(s, None)?)),
                Some(DScope::Generative(g)) if !self.generatives[g as usize].params.is_empty() => Ok(D::Fun(self.parse_fun(s, None)?)),
                None if crate::kinds::CONSTRUCTORS.iter().any(|(n, _)| *n == name) => Ok(D::Fun(self.parse_fun(s, None)?)),
                Some(DScope::Var(v, Kind::Region | Kind::Place)) => Ok(D::Region(Region::Var(v))),
                Some(DScope::Region(r)) => Ok(D::Region(r)),
                Some(DScope::Var(v, Kind::Effect)) => Ok(D::Effect(Effect::atom(Atom::Var(v)))),
                Some(DScope::Eff(e)) => Ok(D::Effect(e)),
                Some(DScope::Var(v, Kind::Size)) => Ok(D::Size(Size::var(v))),
                Some(DScope::SizeVal(z)) => Ok(D::Size(z)),
                Some(DScope::Var(v, Kind::Conv)) => Ok(D::Conv(Conv::Var(v))),
                Some(DScope::ConvVal(c)) => Ok(D::Conv(c)),
                _ if matches!(name, "cellular" | "native" | "fx") => Ok(D::Conv(self.parse_conv(s)?)),
                _ => Ok(D::Type(self.parse_type_syn(s)?)),
            };
        }
        let items = &self.items(s, "a description")?[..];
        let head = self.head(items).unwrap_or("").to_string();
        match head.as_str() {
            "dlambda" => Ok(D::Fun(self.parse_fun(s, None)?)),
            "const" | "acyclic" => Ok(D::Region(self.parse_region(s)?)),
            "+" | "-" => Ok(D::Size(self.parse_size(s)?)),
            // Every atom `parse_effect` reads, as the FX-26 checker's
            // `k-atom-head?` (PLAN.md Q13, O15).
            "read" | "write" | "alloc" | "goto" | "comefrom" | "await" | "init" | "send" | "receive" | "io" | "maxeff" => {
                Ok(D::Effect(self.parse_effect(s)?))
            }
            // `(e d …)`, `e` a description function to an effect, applied:
            // an effect, as in an effect (`effect_app`), not a type.
            _ if self.names_effect_fun(&items) => Ok(D::Effect(self.parse_effect(s)?)),
            _ => Ok(D::Type(self.parse_type_syn(s)?)),
        }
    }

    // ---------------------------------------------------------- expressions
    /// An integer literal past a fixnum, `negative` and of `digits` in
    /// `radix`, as arithmetic on fixnums: `(- 0 x)` for a negative; else,
    /// in base 10⁹, `(+ (* rest 1000000000) last)`, `rest` again so until
    /// it is a fixnum. The FX-26 parser's `big-literal`, node for node.
    fn big_literal(&mut self, negative: bool, digits: &str, radix: u32, span: fixpt_read::Span) -> ExpId {
        // The value in base 10⁹, most significant limb first.
        let mut limbs: Vec<u64> = vec![0];
        for c in digits.chars() {
            let mut carry = c.to_digit(radix).unwrap_or(0) as u64;
            for l in limbs.iter_mut().rev() {
                let x = *l * radix as u64 + carry;
                *l = x % 1_000_000_000;
                carry = x / 1_000_000_000;
            }
            while carry > 0 {
                limbs.insert(0, carry % 1_000_000_000);
                carry /= 1_000_000_000;
            }
        }
        let value = |ls: &[u64]| -> Option<i128> {
            (ls.len() <= 4).then(|| ls.iter().fold(0i128, |v, l| v * 1_000_000_000 + *l as i128))
        };
        if let Some(v) = value(&limbs) {
            let v = if negative { -v } else { v };
            if (FIXNUM_MIN as i128..=FIXNUM_MAX as i128).contains(&v) {
                return self.arena.exp(span, Exp::Int(v as i64));
            }
        }
        let op = |p: &mut Self, name: &str, args: Vec<ExpId>| {
            let fun = p.arena.exp(span, Exp::Var(p.interner.intern(name)));
            p.arena.exp(span, Exp::App { fun, args })
        };
        if negative {
            let zero = self.arena.exp(span, Exp::Int(0));
            let x = self.big_literal(false, digits, radix, span);
            return op(self, "-", vec![zero, x]);
        }
        let (rest, last) = limbs.split_at(limbs.len() - 1);
        let rest_digits: String = if rest.is_empty() {
            "0".into()
        } else {
            rest.iter().enumerate().map(|(i, l)| if i == 0 { l.to_string() } else { format!("{l:09}") }).collect()
        };
        let hi = self.big_literal(false, &rest_digits, 10, span);
        let base = self.arena.exp(span, Exp::Int(1_000_000_000));
        let scaled = op(self, "*", vec![hi, base]);
        let lo = self.arena.exp(span, Exp::Int(last[0] as i64));
        op(self, "+", vec![scaled, lo])
    }

    /// Whether `n` may be bound or defined: no `#%` name may, `#%fx` and
    /// `#%toplevel`, and the qualified names of either, being the
    /// language's, which `with` reads by their spelling (`docs/fx26.md`,
    /// "`#%fx`"; `TODO.md` §218).
    pub(crate) fn bindable(&self, n: Sym, span: fixpt_read::Span) -> R<()> {
        let name = self.name(n);
        if name.starts_with("#%") {
            return Err(FxError::at(span, format!("`{name}` may not be bound or defined: a `#%` name is the language's")));
        }
        Ok(())
    }

    /// `s` parsed: an expression, each name it binds one that may be bound
    /// (`bindable`): a `lambda`'s parameters, a `let`'s or `letrec`'s, a
    /// `tagcase`'s, and a module's items.
    pub(crate) fn parse_exp_syn(&mut self, s: &Syn) -> R<ExpId> {
        let e = self.parse_exp_syn_made(s)?;
        let span = s.span();
        let names: Vec<Sym> = match self.arena.exp_at(e) {
            Exp::Lambda { params, .. } => params.iter().map(|(n, _)| *n).collect(),
            Exp::Let { bindings, .. } => bindings.iter().map(|(n, _)| *n).collect(),
            Exp::Letrec { bindings, .. } => bindings.iter().map(|(n, _, _)| *n).collect(),
            Exp::TagCase { arms, els, .. } => arms.iter().flat_map(|a| a.names()).chain(els.iter().map(|(n, _)| *n)).collect(),
            Exp::Module(items) => items
                .iter()
                .flat_map(|i| match i {
                    ModItem::Abs { name, up, down, .. } => vec![*name, *up, *down],
                    ModItem::Desc { name, .. } | ModItem::Val { name, .. } => vec![*name],
                    ModItem::Rec(group) => group.iter().map(|(n, _, _)| *n).collect(),
                })
                .collect(),
            _ => Vec::new(),
        };
        for n in names {
            self.bindable(n, span)?;
        }
        Ok(e)
    }

    fn parse_exp_syn_made(&mut self, s: &Syn) -> R<ExpId> {
        let span = s.span();
        crate::debug_stack::enter("parse", span);
        match &s.view() {
            V::Number(fixpt_read::Num::Int(n)) if (FIXNUM_MIN..=FIXNUM_MAX).contains(n) => return Ok(self.arena.exp(span, Exp::Int(*n))),
            // An integer literal past a fixnum: arithmetic on fixnums, which
            // every path does, bignums included (PLAN.md Q2).
            V::Number(fixpt_read::Num::Int(n)) => {
                let digits = (*n as i128).unsigned_abs().to_string();
                return Ok(self.big_literal(*n < 0, &digits, 10, span));
            }
            V::Number(fixpt_read::Num::Big { negative, digits, radix }) => return Ok(self.big_literal(*negative, digits, *radix, span)),
            V::Str(t) => return Ok(self.arena.exp(span, Exp::Str(t.clone()))),
            // `#utf8"…"` and a bytevector, `#u8(…)` or `#u8"…"`, evaluate
            // to themselves: a constant, made once and interned, as a
            // quote's (as the parser written in FX-26 has it); a bytevector
            // `(bytevectorof const)`, nothing writing it.
            V::Utf8(_) | V::Bytevector(_) => {
                let name = if matches!(s.view(), V::Utf8(_)) { "utf8" } else { "bytevector" };
                let ty = self.base[&self.interner.intern(name)];
                return Ok(self.arena.exp(span, Exp::Quote { datum: crate::heap_syn::Form::new(*s), ty }));
            }
            V::Bool(b) => return Ok(self.arena.exp(span, Exp::Bool(*b))),
            V::Char(c) => return Ok(self.arena.exp(span, Exp::Char(*c))),
            V::Number(fixpt_read::Num::Real(x)) => return Ok(self.arena.exp(span, Exp::Float(*x))),
            // `#:name`, a keyword, evaluates to itself: the standard
            // `symbol->keyword` of the name, interned, so one object each
            // time (as the parser written in FX-26 rewrites it).
            V::Keyword(sym) => {
                let fun = self.standard_ref_at(span, "symbol->keyword");
                let name = self.arena.exp(span, Exp::Symbol(*sym));
                return Ok(self.arena.exp(span, Exp::App { fun, args: vec![name] }));
            }
            // `#%toplevel:x`, `(with #%toplevel x)`: the top level's `x`.
            V::Symbol(sym) if self.is_toplevel_qualified(*sym) => {
                let n = self.toplevel_unqualified(*sym).expect("qualified");
                let (with, top) = (self.interner.intern("with"), self.interner.intern("#%toplevel"));
                let whole = Syn::lst(span, vec![Syn::symbol(span, with, &self.interner), Syn::symbol(span, top, &self.interner), Syn::symbol(span, n, &self.interner)]);
                return self.parse_exp_syn(&whole);
            }
            // A name, whatever it is: `|#t|` a variable, as `#t` a boolean
            // and `#u` unit, each its own datum (`TODO.md` §371).
            V::Symbol(sym) => return Ok(self.arena.exp(span, Exp::Var(*sym))),
            V::Unit => return Ok(self.arena.exp(span, Exp::Unit)),
            // `()` none, as the FX-26 parser says.
            V::List { items, .. } if !items.is_empty() => {}
            _ => return Err(FxError::at(span, "not an expression in the FX-26 kernel")),
        }
        let items = &self.items(s, "an expression")?[..];
        // `(#:t e …)`, a sum constructed (`docs/research/datatype-macro.md`,
        // "Keyword constructors: decided"): `(sum #:t #u)` of none, `(sum
        // #:t e)` of one, `(sum #:t (tuple e …))` of more. A keyword
        // anywhere else is a keyword, which constructs nothing.
        if matches!(items[0].view(), V::Keyword(_)) {
            let sym = |p: &mut Self, n: &str| Syn::named(span, n, &mut p.interner);
            let payload = match &items[1..] {
                [] => Syn::unit(span, &self.interner),
                [e] => e.clone(),
                es => Syn::lst(span, std::iter::once(sym(self, "tuple")).chain(es.iter().cloned()).collect()),
            };
            let made = Syn::lst(span, vec![sym(self, "sum"), items[0].clone(), payload]);
            return self.parse_exp_syn(&made);
        }
        // Each form's own function, out of this one: every level of nesting
        // has this frame, which a debug build makes room in for every local
        // of every arm, and the stack would hold so few levels (`TODO.md`).
        match self.head(&items).unwrap_or("") {
            "lambda" => self.parse_lambda_form(span, items),
            // A variadic procedure, FX-87's: `(vlambda xs body …)`, or with
            // the arguments' type, `(vlambda (xs T) body …)`, is
            // `(§vlambda (lambda ((xs (listof T acyclic))) body …))`, the
            // procedure of the list of its arguments made a `vsubr`.
            "vlambda" => self.parse_vlambda_form(span, items),
            // Code a running program gives (`docs/research/eval.md`):
            // `(stage m E R code (p body …) (why else …))` is `(tagcase
            // ((proj %stage E R) m code) (ok p body …) (failed why else
            // …))`, `%stage` checked at its call as `m`'s type says; so is a
            // session's, `(session-check s E R code (c …) (why …))` over
            // `§session-check`, `c` an expression's procedure or a pending
            // definition.
            head @ ("stage" | "session-check") => {
                let head = head.to_string();
                self.parse_stage_form(span, items, &head)
            }
            // Evidence (`docs/research/eval.md`, "Evidence"): `(reify-effect
            // E (given g …))` is `((proj §reify-effect E) (product (1 g)
            // …))`, the operand where what it is of is noted; `reify-region`
            // and `reify-type` alike.
            // `(identity-of T)`, how a table compares keys of type `T`
            // (`TODO.md` §317), and `(rep-of T)`, how values of type `T`
            // print (§357): each a value made of `T` where it is checked,
            // which no program writes (`materialize.rs`, §360).
            head @ ("identity-of" | "rep-of") => {
                let (form, kind) = crate::materialize::form_of(head).expect("a form");
                let usage = format!("`({form} type)`");
                let [_, t] = items else {
                    return Err(FxError::at(span, usage));
                };
                // `_` is the parsers' own, a type a call tells the node.
                if t.sym().is_some_and(|s| self.interner.name(s) == "_") {
                    return Err(FxError::at(span, usage));
                }
                let ty = Some(self.parse_type_syn(t)?);
                Ok(self.arena.exp(span, Exp::Materialize { kind, ty, form }))
            }
            // `(data->bytes T x)` and `(bytes->data T b)`, data of type `T`
            // as bytes and back (`TODO.md` §337, 3): `((proj %data->bytes T)
            // d x)`, `d` a `(datarep T)` made where it is checked (§360).
            // A mapping's file (§337, 5): `(mapping->file K V m path)` and
            // `(mmap-mapping-file K V path)`, of two types, so, `d` a
            // `(datarep (pairof K V const))`; a mapping's store's three too.
            head @ ("data->bytes" | "bytes->data" | "mapping->file" | "mmap-mapping-file" | "mmap-mapping-store" | "mapping-store-add!" | "mapping-store-merge!" | "mapping-store-commit!") => {
                let (form, kind) = crate::materialize::form_of(head).expect("a form");
                let (types, arity, usage) = match form {
                    "data->bytes" => (1, 3, "`(data->bytes type value)`"),
                    "bytes->data" => (1, 3, "`(bytes->data type bytes)`"),
                    "mmap-mapping-file" => (2, 4, "`(mmap-mapping-file key-type value-type path)`"),
                    "mmap-mapping-store" => (2, 4, crate::keys::STORE_USAGE[0]),
                    "mapping-store-add!" => (2, 6, crate::keys::STORE_USAGE[1]),
                    "mapping-store-merge!" => (2, 4, crate::keys::STORE_USAGE[2]),
                    "mapping-store-commit!" => (2, 6, crate::keys::STORE_USAGE[3]),
                    _ => (2, 5, "`(mapping->file key-type value-type mapping path)`"),
                };
                if items.len() != arity {
                    return Err(FxError::at(span, usage));
                }
                let op = format!("%{form}");
                let sym = |p: &mut Self, s: &str| Syn::named(span, s, &mut p.interner);
                let mut proj = vec![sym(self, "proj"), sym(self, &op)];
                proj.extend(items[1..=types].iter().cloned());
                let fun = self.parse_exp_syn(&Syn::lst(span, proj))?;
                let described = match types {
                    1 => items[1].clone(),
                    _ => Syn::lst(span, vec![sym(self, "pairof"), items[1].clone(), items[2].clone(), sym(self, "const")]),
                };
                let ty = Some(self.parse_type_syn(&described)?);
                let mut args = vec![self.arena.exp(span, Exp::Materialize { kind, ty, form })];
                for x in &items[types + 1..] {
                    args.push(self.parse_exp_syn(x)?);
                }
                Ok(self.arena.exp(span, Exp::App { fun, args }))
            }
            // `(display e)` and `(write e)` (`TODO.md` §357): how values
            // of `e`'s type print, a rep made where the call tells what
            // that type is, given to `display/type` (§360). The standard
            // one, whatever the program names so: `(with #%fx
            // display/type)`. `(eqv? a b)`, two values compared as a table
            // of their type compares its keys (§322): `(%eqv? w a b)`, `w`
            // an identity made where the call tells what that type is.
            head @ ("display" | "write" | "eqv?") => {
                let (form, kind) = crate::materialize::form_of(head).expect("a form");
                let sym = |p: &mut Self, s: &str| Syn::named(span, s, &mut p.interner);
                let (fun, operands) = match (form, items) {
                    ("eqv?", [_, x, y]) => (sym(self, "%eqv?"), vec![x.clone(), y.clone()]),
                    ("eqv?", _) => return Err(FxError::at(span, "`(eqv? a b)`")),
                    (_, [_, x]) => (Syn::lst(span, vec![sym(self, "with"), sym(self, "#%fx"), sym(self, &format!("{form}/type"))]), vec![x.clone()]),
                    _ => return Err(FxError::at(span, format!("`({form} expression)`"))),
                };
                let fun = self.parse_exp_syn(&fun)?;
                let mut args = vec![self.arena.exp(span, Exp::Materialize { kind, ty: None, form })];
                for x in &operands {
                    args.push(self.parse_exp_syn(x)?);
                }
                Ok(self.arena.exp(span, Exp::App { fun, args }))
            }
            head @ ("reify-effect" | "reify-region" | "reify-type") => {
                let head = head.to_string();
                self.parse_reify_form(span, items, &head)
            }
            "rlambda" => self.parse_rlambda_form(span, items),
            "placing-in" => self.parse_placing_in_form(span, items),
            "place-of" => {
                let [_, r] = items else {
                    return Err(FxError::at(span, "`(place-of @name)`"));
                };
                self.parse_place_of(span, r)
            }
            "plambda" => self.parse_plambda_form(span, items),
            "proj" => self.parse_proj_form(span, items),
            "if" => self.parse_if_form(span, items),
            "letrec" => self.parse_letrec_form(span, items),
            "let" => self.parse_let_form(span, items),
            "begin" => self.parse_body(span, &items[1..]),
            // Whether the runtime's own code declared a syscall of the name
            // (`syscall.rs`).
            "syscall-available?" => {
                let asked = self.syscall_available_form(s, items)?;
                self.parse_exp_syn(&asked)
            }
            // Processes and `par` (`processes.rs`).
            head @ ("spawn" | "spawn-monitored" | "par" | "race" | "attempt" | "attempt-within" | "pselect") => {
                let head = head.to_string();
                self.parse_process_form(span, &head, &items)
            }
            "cond" => self.parse_cond(span, &items[1..]),
            "case" => self.parse_case(span, &items[1..]),
            "typecase" => self.parse_typecase(span, &items),
            // `(acyclic e (x body) else)`: `(let ((§acyclic-value e)) (if
            // (acyclic? §acyclic-value) (let ((x (certify-acyclic
            // §acyclic-value))) body) else))`.
            // `(confirm-length e k (x body) else)`: `(let ((§confirm-value
            // e)) (if (length-is? §confirm-value k) (let ((x (certify-length
            // §confirm-value k))) body) else))`.
            "confirm-length" => self.parse_confirm_length_form(span, items),
            "acyclic" => self.parse_acyclic_form(span, items),
            // `(confirm-nat e (n body) else)`: `(let ((§nat-value e)) (if
            // (nat? §nat-value) (let ((n (certify-nat §nat-value))) body)
            // else))`.
            "confirm-nat" => self.parse_confirm_nat_form(span, items),
            "and" => self.parse_and_form(span, items),
            "or" => self.parse_or_form(span, items),
            "tempest" => self.parse_marked_form(span, items, crate::tempest::Kind::Tempest),
            "ghost" => self.parse_marked_form(span, items, crate::tempest::Kind::Ghost),
            "let*" => self.parse_let_star_form(span, items),
            "the" => self.parse_the_form(span, items),
            "convention" => self.parse_convention_form(span, items),
            name if BlobletOp::NAMES.contains(&name) => {
                let name = name.to_string();
                self.parse_bloblet(span, &name, &items[1..])
            }
            "module" => self.parse_module(span, &items[1..]),
            // `(extend e0 e1)` (FX-91's, `TODO.md` §69): a module of the two,
            // `§extend-0` and `§extend-1`, whose values the checker makes it
            // of, `e1`'s where both have a name (`Checker::extended`). `e1`
            // sees `e0`'s bindings, `(with §extend-0 e1)`, as FX-91's.
            "extend" => self.parse_extend_form(span, items),
            // `(load-module "file")`: the file's forms, a module's items,
            // seeing only the standard environment (M7). `(load-input
            // "file")`: the file's one expression, Sheldon's `input`.
            loader @ ("load-module" | "load-input") => {
                let loader = loader.to_string();
                self.parse_load_module_form(span, items, &loader)
            }
            // `(%loaded "key" "path")`: the module of the file `key` names,
            // `path` as a load wrote it (`parse_loaded`).
            "%loaded" => self.parse_loaded_form(span, items),
            "with" => self.parse_with_form(span, s.at(), items),
            "product" => self.parse_product_form(span, items),
            // `(tuple e1 e2 …)`, `(product (1 e1) (2 e2) …)`.
            "tuple" => {
                let fields = items[1..].iter().enumerate().map(|(i, e)| Ok((self.interner.intern(&(i + 1).to_string()), self.parse_exp_syn(e)?))).collect::<R<Vec<_>>>()?;
                Ok(self.arena.exp(span, Exp::Product(fields)))
            }
            "extract" => self.parse_extract_form(span, items),
            "sum" => self.parse_sum_form(span, items),
            "tagcase" => self.parse_tagcase(span, &items[1..]),
            "quote" => self.parse_quote_form(span, items, None),
            "§datum" => self.parse_datum_form(span, items),
            "quasiquote" => self.parse_quote_form(span, items, Some(1)),
            form @ ("letregion" | "letfreeze" | "letrena" | "letreap") => {
                let form = form.to_string();
                self.parse_letregion_form(span, items, &form)
            }
            "prompt" => self.parse_prompt_form(span, items),
            // `(§app f e …)`: an application, where a binder around it binds
            // the kernel's word `f` (`Macros::kernel_heads_written`).
            "§app" if items.len() >= 2 => self.parse_application_form(span, &items[1..]),
            _ => self.parse_application_form(span, items),
        }
    }

    /// `(lambda …)`, of `parse_exp`.
    fn parse_lambda_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, params, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(lambda ((name type) …) body …)`"));
        };
        self.parse_lambda(span, params, body)
    }

    /// `(vlambda …)`, of `parse_exp`.
    fn parse_vlambda_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, param, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(vlambda name body …)` or `(vlambda (name type) body …)`"));
        };
        let sym = |p: &mut Self, s: &str| Syn::named(span, s, &mut p.interner);
        let listed = param.list();
        let param = match listed.as_deref() {
            Some([name, t]) => {
                let list = Syn::lst(span, vec![sym(self, "listof"), t.clone(), sym(self, "acyclic")]);
                Syn::lst(span, vec![name.clone(), list])
            }
            _ if param.sym().is_some() => param.clone(),
            _ => return Err(FxError::at(param.span(), "`(vlambda name body …)` or `(vlambda (name type) body …)`")),
        };
        let mut lambda = vec![sym(self, "lambda"), Syn::lst(span, vec![param])];
        lambda.extend(body.iter().cloned());
        let call = Syn::lst(span, vec![sym(self, "§vlambda"), Syn::lst(span, lambda)]);
        self.parse_exp_syn(&call)
    }

    /// `(stage …)` / `(session-check …)`, of `parse_exp`.
    fn parse_stage_form(&mut self, span: fixpt_read::Span, items: &[Syn], head: &str) -> R<ExpId> {
        let (op, usage) = match head {
            "stage" => ("%stage", "`(stage module effect type code (procedure body …) (failure else …) (given evidence …))`, the last if any"),
            _ => ("§session-check", "`(session-check session effect type code (checked body …) (failure else …) (given evidence …))`, the last if any"),
        };
        let (rest, given) = match &items[..] {
            [rest @ .., last] if items.len() == 8 => (rest, Some(last)),
            all => (all, None),
        };
        let [_, target, e, r, code, ok, failed] = rest else {
            return Err(FxError::at(span, usage));
        };
        let given = self.given(given, span, usage)?;
        let sym = |p: &mut Self, s: &str| Syn::named(span, s, &mut p.interner);
        // `E` as `(maxeff E)`, read as an effect: a name a `with` or a
        // module's parameter gives, or a `select`, is its effect, not
        // a type (as `parser-exps.fx`).
        let e = Syn::lst(e.span(), vec![sym(self, "maxeff"), e.clone()]);
        let descs = vec![e, r.clone()];
        let arm = |p: &mut Self, tag: &str, a: &Syn| -> R<Syn> {
            match a.list().as_deref() {
                Some([name, body @ ..]) if name.sym().is_some() && !body.is_empty() => {
                    let mut parts = vec![sym(p, tag), name.clone()];
                    parts.extend(body.iter().cloned());
                    Ok(Syn::lst(a.span(), parts))
                }
                _ => Err(FxError::at(a.span(), usage)),
            }
        };
        let (ok, failed) = (arm(self, "ok", ok)?, arm(self, "failed", failed)?);
        let mut proj = vec![sym(self, "proj"), sym(self, op)];
        proj.extend(descs);
        let call = Syn::lst(span, vec![Syn::lst(span, proj), target.clone(), code.clone(), given]);
        let form = Syn::lst(span, vec![sym(self, "tagcase"), call, ok, failed]);
        self.parse_exp_syn(&form)
    }

    /// `(reify-effect …)` / `(reify-region …)` / `(reify-type …)`, of `parse_exp`.
    fn parse_reify_form(&mut self, span: fixpt_read::Span, items: &[Syn], head: &str) -> R<ExpId> {
        let op = format!("§{head}");
        let usage = format!("`({head} description (given evidence …))`, the last if any");
        let (d, given) = match &items[..] {
            [_, d] => (d, None),
            [_, d, g] => (d, Some(g)),
            _ => return Err(FxError::at(span, usage)),
        };
        let given = self.given(given, span, &usage)?;
        let sym = |p: &mut Self, s: &str| Syn::named(span, s, &mut p.interner);
        let proj = Syn::lst(span, vec![sym(self, "proj"), sym(self, &op), d.clone()]);
        let call = Syn::lst(span, vec![proj, given]);
        self.parse_exp_syn(&call)
    }

    /// `(placing-in p e)` (`docs/fx26.md`, "Sums and products in a place"):
    /// `(let ((§placing-in p)) e')`, `e'` being `e` with each sum, product
    /// or `cons` it builds made in the place (`BlobletOp::Placed`; a pair
    /// only where its type is the place's, `Checker::synth_placed_pair`): each that is its
    /// value, through `if`, `let`, `letrec`, `begin`, `tagcase` and `the`; and
    /// each that is a field of one so made, unless the field's type is the
    /// heap's (`BlobletOp::PlacedField`). A value it does not build is
    /// refused, there: no copy is ever made.
    fn parse_placing_in_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, place, body] = &items[..] else {
            return Err(FxError::at(span, "`(placing-in place expression)`"));
        };
        // `(placing-in @c e)` is short for `(placing-in (place-of @c) e)`.
        let place = match place.sym().is_some_and(|s| self.name(s).starts_with('@')) {
            true => self.parse_place_of(place.span(), place)?,
            false => self.parse_exp_syn(place)?,
        };
        let body = self.parse_exp_syn(body)?;
        let name = self.interner.intern("§placing-in");
        let body = self.placed(name, body, true)?;
        Ok(self.arena.exp(span, Exp::Let { bindings: vec![(name, place)], body }))
    }

    /// `(place-of @c)`, region constant `@c`'s place as a value (Kayak's,
    /// 2026-12-08; `docs/fx26.md`, "A region constant's place"):
    /// `((proj §place-of @c))`. A constant never ends, so its place may go
    /// anywhere; what is allocated at it is the heap's. Only a constant: a
    /// place variable is its place's value already.
    fn parse_place_of(&mut self, span: fixpt_read::Span, r: &Syn) -> R<ExpId> {
        if !r.sym().is_some_and(|s| self.name(s).starts_with('@')) {
            let why = "`place-of` takes a region constant, `@name`; a place variable is its place's value already";
            return Err(FxError::at(r.span(), why));
        }
        let sym = |p: &mut Self, s: &str| Syn::named(span, s, &mut p.interner);
        let proj = Syn::lst(span, vec![sym(self, "proj"), sym(self, "§place-of"), r.clone()]);
        self.parse_exp_syn(&Syn::lst(span, vec![proj]))
    }

    /// `x` with each sum, product or pair it builds made in the place `p` names,
    /// as `parse_placing_in_form` says; `tail`, if `x` is a value
    /// `placing-in` gives, which must then be built.
    fn placed(&mut self, p: Sym, x: ExpId, tail: bool) -> R<ExpId> {
        let span = self.arena.span_of(x);
        let made = match self.arena.exp_at(x).clone() {
            Exp::Sum(t, v) => Exp::Sum(t, self.placed(p, v, false)?),
            Exp::Product(fields) => {
                let fields = fields.into_iter().map(|(l, f)| Ok((l, self.placed(p, f, false)?))).collect::<R<_>>()?;
                Exp::Product(fields)
            }
            // A pair, its head and tail fields of it (`Checker::synth_placed_pair`).
            Exp::App { fun, args } if args.len() == 2 && matches!(self.arena.exp_at(fun), Exp::Var(s) if self.name(*s) == "cons") => {
                let args = args.into_iter().map(|a| self.placed(p, a, false)).collect::<R<_>>()?;
                Exp::App { fun, args }
            }
            Exp::If { test, then, els } => {
                let (then, els) = (self.placed(p, then, tail)?, self.placed(p, els, tail)?);
                return Ok(self.arena.exp(span, Exp::If { test, then, els }));
            }
            Exp::Let { bindings, body } => {
                let body = self.placed(p, body, tail)?;
                return Ok(self.arena.exp(span, Exp::Let { bindings, body }));
            }
            Exp::Letrec { bindings, body } => {
                let body = self.placed(p, body, tail)?;
                return Ok(self.arena.exp(span, Exp::Letrec { bindings, body }));
            }
            Exp::Begin(mut items) => {
                if let Some(last) = items.pop() {
                    items.push(self.placed(p, last, tail)?);
                }
                return Ok(self.arena.exp(span, Exp::Begin(items)));
            }
            Exp::TagCase { scrutinee, arms, els } => {
                let arms = arms.into_iter().map(|a| Ok(Arm { body: self.placed(p, a.body, tail)?, ..a })).collect::<R<_>>()?;
                let els = match els {
                    Some((y, body)) => Some((y, self.placed(p, body, tail)?)),
                    None => None,
                };
                return Ok(self.arena.exp(span, Exp::TagCase { scrutinee, arms, els }));
            }
            Exp::The { ty, exp } => {
                let exp = self.placed(p, exp, tail)?;
                return Ok(self.arena.exp(span, Exp::The { ty, exp }));
            }
            // Made in a place already, by a `placing-in` inside.
            Exp::Bloblet { op: BlobletOp::Placed | BlobletOp::PlacedField, .. } => return Ok(x),
            _ if tail => return Err(FxError::at(span, PLACING_NONE)),
            _ => return Ok(x),
        };
        let made = self.arena.exp(span, made);
        let place = self.arena.exp(span, Exp::Var(p));
        let op = if tail { BlobletOp::Placed } else { BlobletOp::PlacedField };
        Ok(self.arena.exp(span, Exp::Bloblet { op, args: vec![place, made] }))
    }

    /// `(rlambda …)`, of `parse_exp`.
    fn parse_rlambda_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, region, params, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(rlambda region ((name type) …) body …)`"));
        };
        let region = self.parse_exp_syn(region)?;
        let lambda = self.parse_lambda(span, params, body)?;
        Ok(self.arena.exp(span, Exp::RLambda { region, lambda }))
    }

    /// `(plambda …)`, of `parse_exp`.
    fn parse_plambda_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, binders, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(plambda ((name kind) …) body …)`"));
        };
        let (depth, lives) = (self.dscope.len(), self.lifetimes.len());
        // A procedure's regions and places outlive whatever its body
        // binds.
        let parsed = self.parse_binders(binders).and_then(|b| {
            for (v, k) in &b {
                if matches!(k, Kind::Region | Kind::Place) {
                    self.arena.set_outer(*v, self.lifetimes[..lives].to_vec());
                    self.lifetimes.push(*v);
                }
            }
            Ok((b, self.parse_body(span, body)?))
        });
        self.dscope.truncate(depth);
        self.lifetimes.truncate(lives);
        let (binders, body) = parsed?;
        Ok(self.arena.exp(span, Exp::PLambda { binders, body }))
    }

    /// `(proj …)`, of `parse_exp`.
    fn parse_proj_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, body, args @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(proj expression description …)`"));
        };
        if args.is_empty() {
            return Err(FxError::at(span, "`proj` needs at least one description"));
        }
        let body = self.parse_exp_syn(body)?;
        let args = args.iter().map(|a| self.parse_d(a)).collect::<R<Vec<_>>>()?;
        Ok(self.arena.exp(span, Exp::Proj { body, args }))
    }

    /// `(if …)`, of `parse_exp`.
    fn parse_if_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, test, then, els] = &items[..] else {
            return Err(FxError::at(span, "`(if test then else)`"));
        };
        let (test, then, els) = (self.parse_exp_syn(test)?, self.parse_exp_syn(then)?, self.parse_exp_syn(els)?);
        Ok(self.arena.exp(span, Exp::If { test, then, els }))
    }

    /// `(letrec …)`, of `parse_exp`.
    fn parse_letrec_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, bindings, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(letrec ((name type expression) …) body …)`"));
        };
        let mut out = Vec::new();
        for b in &self.items(bindings, "letrec bindings")? {
            let parts = &self.items(b, "a letrec binding")?[..];
            let [name, ty, init] = &parts[..] else {
                return Err(FxError::at(b.span(), "a letrec binding is `(name type expression)`"));
            };
            let name = name.sym().ok_or_else(|| FxError::at(name.span(), "a name"))?;
            self.arrow_star = self.written_arrow_star(ty);
            out.push((name, self.parse_type_syn(ty)?, self.parse_exp_syn(init)?));
        }
        let body = self.parse_body(span, body)?;
        Ok(self.arena.exp(span, Exp::Letrec { bindings: out, body }))
    }

    /// `(let …)`, of `parse_exp`.
    fn parse_let_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, bindings, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(let ((name expression) …) body …)`"));
        };
        let mut out = Vec::new();
        let bs = match &bindings.view() {
            V::Nil => Vec::new(),
            _ => self.items(bindings, "let bindings")?,
        };
        for b in &bs {
            let parts = &self.items(b, "a let binding")?[..];
            let [name, init] = &parts[..] else {
                return Err(FxError::at(b.span(), "a let binding is `(name expression)`"));
            };
            let name = name.sym().ok_or_else(|| FxError::at(name.span(), "a name"))?;
            out.push((name, self.parse_exp_syn(init)?));
        }
        let body = self.parse_body(span, body)?;
        Ok(self.arena.exp(span, Exp::Let { bindings: out, body }))
    }

    /// `(confirm-length …)`, of `parse_exp`.
    fn parse_confirm_length_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let usage = "`(confirm-length expression length (name body) else)`";
        let [_, e, n, arm, els] = &items[..] else {
            return Err(FxError::at(span, usage));
        };
        // A natural literal, or a variable holding a `nat`.
        let k = match (self.literal_int(n), n.sym()) {
            (Some(k), _) if k >= 0 => Exp::Int(k),
            (None, Some(v)) => Exp::Var(v),
            _ => return Err(FxError::at(n.span(), "a length is a natural number, or a variable holding one")),
        };
        let parts = self.items(arm, usage)?;
        let [x, body] = &parts[..] else {
            return Err(FxError::at(arm.span(), usage));
        };
        let x = x.sym().ok_or_else(|| FxError::at(x.span(), "a name"))?;
        let (e, body, els) = (self.parse_exp_syn(e)?, self.parse_exp_syn(body)?, self.parse_exp_syn(els)?);
        let var = |c: &mut Checker, n: &str| c.standard_ref_at(span, n);
        let tmp = self.fresh_name("§confirm-value", &items);
        let a = self.arena.exp(span, Exp::Var(tmp));
        let (f, l) = (var(self, "length-is?"), self.arena.exp(span, k.clone()));
        let test = self.arena.exp(span, Exp::App { fun: f, args: vec![a, l] });
        let a = self.arena.exp(span, Exp::Var(tmp));
        let (f, l) = (var(self, "certify-length"), self.arena.exp(span, k));
        let cert = self.arena.exp(span, Exp::App { fun: f, args: vec![a, l] });
        let then = self.arena.exp(span, Exp::Let { bindings: vec![(x, cert)], body });
        let branch = self.arena.exp(span, Exp::If { test, then, els });
        Ok(self.arena.exp(span, Exp::Let { bindings: vec![(tmp, e)], body: branch }))
    }

    /// `(acyclic …)`, of `parse_exp`.
    fn parse_acyclic_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let usage = "`(acyclic expression (name body) else)`";
        let [_, e, arm, els] = &items[..] else {
            return Err(FxError::at(span, usage));
        };
        let parts = self.items(arm, usage)?;
        let [x, body] = &parts[..] else {
            return Err(FxError::at(arm.span(), usage));
        };
        let x = x.sym().ok_or_else(|| FxError::at(x.span(), "a name"))?;
        let (e, body, els) = (self.parse_exp_syn(e)?, self.parse_exp_syn(body)?, self.parse_exp_syn(els)?);
        let var = |c: &mut Checker, n: &str| c.standard_ref_at(span, n);
        let tmp = self.fresh_name("§acyclic-value", &items);
        let (test_f, test_a) = (var(self, "acyclic?"), self.arena.exp(span, Exp::Var(tmp)));
        let test = self.arena.exp(span, Exp::App { fun: test_f, args: vec![test_a] });
        let (cert_f, cert_a) = (var(self, "certify-acyclic"), self.arena.exp(span, Exp::Var(tmp)));
        let cert = self.arena.exp(span, Exp::App { fun: cert_f, args: vec![cert_a] });
        let then = self.arena.exp(span, Exp::Let { bindings: vec![(x, cert)], body });
        let branch = self.arena.exp(span, Exp::If { test, then, els });
        Ok(self.arena.exp(span, Exp::Let { bindings: vec![(tmp, e)], body: branch }))
    }

    /// `(confirm-nat …)`, of `parse_exp`.
    fn parse_confirm_nat_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let usage = "`(confirm-nat expression (name body) else)`";
        let [_, e, arm, els] = &items[..] else {
            return Err(FxError::at(span, usage));
        };
        let parts = self.items(arm, usage)?;
        let [x, body] = &parts[..] else {
            return Err(FxError::at(arm.span(), usage));
        };
        let x = x.sym().ok_or_else(|| FxError::at(x.span(), "a name"))?;
        let (e, body, els) = (self.parse_exp_syn(e)?, self.parse_exp_syn(body)?, self.parse_exp_syn(els)?);
        let var = |c: &mut Checker, n: &str| c.standard_ref_at(span, n);
        let tmp = self.fresh_name("§nat-value", &items);
        let (test_f, test_a) = (var(self, "nat?"), self.arena.exp(span, Exp::Var(tmp)));
        let test = self.arena.exp(span, Exp::App { fun: test_f, args: vec![test_a] });
        let (cert_f, cert_a) = (var(self, "certify-nat"), self.arena.exp(span, Exp::Var(tmp)));
        let cert = self.arena.exp(span, Exp::App { fun: cert_f, args: vec![cert_a] });
        let then = self.arena.exp(span, Exp::Let { bindings: vec![(x, cert)], body });
        let branch = self.arena.exp(span, Exp::If { test, then, els });
        Ok(self.arena.exp(span, Exp::Let { bindings: vec![(tmp, e)], body: branch }))
    }

    /// `(and …)`, of `parse_exp`.
    fn parse_and_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        // `(and a b …)`: `(if a (and b …) #f)`, and `(and)` is `#t`.
        let mut out = self.arena.exp(span, Exp::Bool(true));
        for (i, x) in items[1..].iter().enumerate().rev() {
            let x = self.parse_exp_syn(x)?;
            out = if i == items.len() - 2 {
                x
            } else {
                let f = self.arena.exp(span, Exp::Bool(false));
                self.arena.exp(span, Exp::If { test: x, then: out, els: f })
            };
        }
        Ok(out)
    }

    /// `(tempest e …)` or `(ghost e …)`, code a build leaves out
    /// (`tempest.rs`): `(if #f (let ((§tempest #u)) (begin e …) #u) #u)`, or
    /// where such code is kept the `let` alone, so that what it leaves known
    /// is not lost where two ways would join. A program cannot write
    /// `§tempest`, so where it is bound is tempest code.
    fn parse_marked_form(&mut self, span: fixpt_read::Span, items: &[Syn], kind: crate::tempest::Kind) -> R<ExpId> {
        if items.len() < 2 {
            return Err(FxError::at(span, format!("`({} expression …)`", kind.word())));
        }
        let body = self.parse_body(span, &items[1..])?;
        let name = self.interner.intern(kind.mark());
        let [bound, last, els] = [(); 3].map(|()| self.arena.exp(span, Exp::Unit));
        let body = self.arena.exp(span, Exp::Begin(vec![body, last]));
        let then = self.arena.exp(span, Exp::Let { bindings: vec![(name, bound)], body });
        if kind.kept(self.kept) {
            return Ok(then);
        }
        let test = self.arena.exp(span, Exp::Bool(false));
        Ok(self.arena.exp(span, Exp::If { test, then, els }))
    }

    /// `(or …)`, of `parse_exp`.
    fn parse_or_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        // `(or a b …)`: `(if a #t (or b …))`, and `(or)` is `#f`. On
        // booleans only, so `#t` loses nothing.
        let mut out = self.arena.exp(span, Exp::Bool(false));
        for (i, x) in items[1..].iter().enumerate().rev() {
            let x = self.parse_exp_syn(x)?;
            out = if i == items.len() - 2 {
                x
            } else {
                let t = self.arena.exp(span, Exp::Bool(true));
                self.arena.exp(span, Exp::If { test: x, then: t, els: out })
            };
        }
        Ok(out)
    }

    /// `(let* …)`, of `parse_exp`.
    fn parse_let_star_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, bindings, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(let* ((name expression) …) body …)`"));
        };
        let bs = match &bindings.view() {
            V::Nil => Vec::new(),
            _ => self.items(bindings, "let* bindings")?,
        };
        let mut parsed = Vec::new();
        for b in &bs {
            let parts = &self.items(b, "a let* binding")?[..];
            let [name, init] = &parts[..] else {
                return Err(FxError::at(b.span(), "a let* binding is `(name expression)`"));
            };
            let name = name.sym().ok_or_else(|| FxError::at(name.span(), "a name"))?;
            parsed.push((name, self.parse_exp_syn(init)?, b.span()));
        }
        let mut out = self.parse_body(span, body)?;
        for (name, init, bspan) in parsed.into_iter().rev() {
            out = self.arena.exp(bspan, Exp::Let { bindings: vec![(name, init)], body: out });
        }
        Ok(out)
    }

    /// `(the …)`, of `parse_exp`.
    /// `(the (modnames …) e)` (`binding-shapes.md`): its type a slot, linked
    /// where it is checked to `e`'s type sealed to the names
    /// (`Checker::sealed`).
    fn parse_the_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, ty, exp] = &items[..] else {
            return Err(FxError::at(span, "`(the type expression)`"));
        };
        let ty = match self.modnames_read(ty)? {
            Some(names) => {
                let slot = self.arena.ty(Ty::Link(None));
                self.arena.withs.sealed.insert(slot, names);
                slot
            }
            None => self.parse_type_syn(ty)?,
        };
        let exp = self.parse_exp_syn(exp)?;
        Ok(self.arena.exp(span, Exp::The { ty, exp }))
    }

    /// `(modnames member …)`'s members, if `s` is one: `x` or `(val x)`,
    /// `(abs t)`, `(desc u)`, `(eff e)`, `(modnames m member …)`.
    fn modnames_read(&self, s: &Syn) -> R<Option<Vec<crate::ast::ShapeMember>>> {
        match s.list().as_deref() {
            Some([h, members @ ..]) if h.sym().is_some_and(|h| self.name(h) == "modnames") => Ok(Some(self.named_each(members)?)),
            _ => Ok(None),
        }
    }

    fn named_each(&self, members: &[Syn]) -> R<Vec<crate::ast::ShapeMember>> {
        use crate::ast::ShapeMember as Named;
        let usage = "a `modnames` member is `x`, `(val x)`, `(abs t)`, `(desc u)`, `(eff e)` or `(modnames m member …)`";
        let mut out = Vec::new();
        for m in members {
            if let Some(n) = m.sym() {
                out.push(Named::Val(n, m.span(), None));
                continue;
            }
            let listed = m.list();
            let Some([w, n, rest @ ..]) = listed.as_deref() else { return Err(FxError::at(m.span(), usage)) };
            let (Some(w), Some(n)) = (w.sym(), n.sym()) else { return Err(FxError::at(m.span(), usage)) };
            out.push(match (self.name(w), rest) {
                ("val", []) => Named::Val(n, m.span(), None),
                ("abs", []) => Named::Abs(n, m.span()),
                ("desc", []) => Named::Desc(n, m.span()),
                ("eff", []) => Named::Eff(n, m.span()),
                ("modnames", rest) => Named::Val(n, m.span(), Some(self.named_each(rest)?)),
                _ => return Err(FxError::at(m.span(), usage)),
            });
        }
        Ok(out)
    }

    /// `(convention …)`, of `parse_exp`.
    fn parse_convention_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, conv, exp] = &items[..] else {
            return Err(FxError::at(span, "`(convention C expression)`"));
        };
        let conv = self.parse_conv(conv)?;
        let exp = self.parse_exp_syn(exp)?;
        Ok(self.arena.exp(span, Exp::Convention { conv, exp }))
    }

    /// `(extend …)`, of `parse_exp`.
    fn parse_extend_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let usage = || FxError::at(span, "`(extend module module)`");
        let [_, e0, rest @ ..] = &items[..] else { return Err(usage()) };
        let (shape, rest) = self.written_shape(rest)?;
        let [e1] = rest else { return Err(usage()) };
        let names = [self.interner.intern("§extend-0"), self.interner.intern("§extend-1")];
        let e0 = self.parse_exp_syn(e0)?;
        if let Some(s) = shape.clone() {
            self.arena.withs.shaped.insert(e0, s);
        }
        let (e1, past) = self.with_types_of(names[0], shape.clone().flatten(), |p| p.parse_exp_syn(e1))?;
        // Made at the form.
        let e1 = self.arena.exp(span, Exp::With { module: names[0], body: e1 });
        self.arena.withs.read_past.insert(e1, past);
        if let Some(s) = shape {
            self.arena.withs.extended.insert(e1, s);
        }
        let items = vec![
            ModItem::Val { name: names[0], ty: None, init: e0, infer: false },
            ModItem::Val { name: names[1], ty: None, init: e1, infer: false },
        ];
        Ok(self.arena.exp(span, Exp::Module(items)))
    }

    /// `(load-module …)` / `(load-input …)`, of `parse_exp`.
    fn parse_load_module_form(&mut self, span: fixpt_read::Span, items: &[Syn], loader: &str) -> R<ExpId> {
        let input = loader == "load-input";
        let [_, path] = &items[..] else {
            return Err(FxError::at(span, format!("`({loader} \"file\")`")));
        };
        let V::Str(path) = &path.view() else {
            return Err(FxError::at(path.span(), format!("`({loader} \"file\")`: the file's name, as a string")));
        };
        self.parse_load(span, path, input)
    }

    /// `(%loaded …)`, of `parse_exp`.
    fn parse_loaded_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, key, path] = &items[..] else {
            return Err(FxError::at(span, "`(%loaded \"key\" \"path\")`"));
        };
        let (V::Str(key), V::Str(path)) = (&key.view(), &path.view()) else {
            return Err(FxError::at(span, "`(%loaded \"key\" \"path\")`"));
        };
        self.parse_loaded(span, key, path)
    }

    /// `(with …)`, of `parse_exp`. Its module a variable, or a path to a
    /// module, `(with m x)`: a `let` of it, its binder `§with:(with m x)`,
    /// around the `with` of that, the binding keeping the path's types
    /// (`Checker::module_path_type`).
    fn parse_with_form(&mut self, span: fixpt_read::Span, at: crate::heap_syn::At, items: &[Syn]) -> R<ExpId> {
        let [_, m, body @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(with module body …)`"));
        };
        // `(with #%fx send)`, a standard name a file built in gives: that
        // file loaded, once, and its member (`check::MODULE_BINDINGS`).
        if let ([x], Some(fx)) = (body, m.sym())
            && self.is_fx_module(fx)
            && let Some(n) = x.sym()
            && let Some((file, _)) = crate::check::module_binding(self.name(n))
        {
            let lib = self.parse_load(span, file, false)?;
            let Exp::Var(lib) = *self.arena.exp_at(lib) else { unreachable!("a load is its hidden global") };
            let with = Syn::named(span, "with", &mut self.interner);
            let member = Syn::lst(span, vec![with, Syn::symbol(span, lib, &self.interner), *x]);
            return self.parse_exp_syn(&member);
        }
        // A module a path names, or an expression: bound by a `let`
        // around the `with`, to `§with:path`, or to `§opened:place`, which
        // `#%opened` names in its body, as a macro's template reaches the
        // module (`hygiene::Made::Opened`).
        let path = match m.sym() {
            Some(_) => None,
            None => match self.module_named(m)? {
                Some(p) => Some(self.interner.intern(&format!("§with:{}", self.path_shown(p)))),
                None => Some(self.interner.intern(&format!("§opened:{}.{}", m.at().start, m.at().end))),
            },
        };
        let opened = path.filter(|p| self.name(*p).starts_with("§opened:"));
        let module = match (path, m.sym()) {
            (Some(p), _) => p,
            (None, Some(n)) => self.opened_named(n, m.span())?,
            (None, None) => unreachable!("a name or a path"),
        };
        let (shape, body) = self.written_shape(body)?;
        self.opened.extend(opened);
        let parsed = self.with_types_of(module, shape.clone().flatten(), |p| p.parse_body(span, body));
        if opened.is_some() {
            self.opened.pop();
        }
        let (body, past) = parsed?;
        let e = self.arena.exp(span, Exp::With { module, body });
        if let Some(s) = shape {
            self.arena.withs.opened.insert(e, s);
        }
        self.arena.withs.read_past.insert(e, past);
        // What the expander noted of this `with`, by its place (`at`).
        if let Some(uses) = self.macros.withs.with_uses.get(&at) {
            self.arena.withs.macro_uses.insert(e, uses.clone());
        }
        if let Some(p) = self.macros.withs.projections.get(&at) {
            self.arena.withs.projected.insert(e, *p);
        }
        if path.is_none() {
            return Ok(e);
        }
        let init = self.parse_exp_syn(m)?;
        Ok(self.arena.exp(span, Exp::Let { bindings: vec![(module, init)], body: e }))
    }

    /// Module name `n`, or, if it is `#%opened`, the name the innermost
    /// `with` of an expression around binds its module to.
    fn opened_named(&self, n: Sym, span: fixpt_read::Span) -> R<Sym> {
        if self.name(n) != "#%opened" {
            return Ok(n);
        }
        self.opened.last().copied().ok_or_else(|| FxError::at(span, "`#%opened`, the module a `with` of an expression around opens: none is around"))
    }

    /// A module named by a path, `(with m x)`, `m` a variable or a path,
    /// `x` a value of it: the path's own name, `§path:(with m x)`, kept
    /// with its parts (`WithTables::paths`); none if `s` is a variable or
    /// no path. A path's every module is a value bound once, so each is
    /// the same module wherever the path is read in its base's scope.
    pub(crate) fn module_named(&mut self, s: &Syn) -> R<Option<Sym>> {
        let Some(items) = s.list() else { return Ok(None) };
        let [h, m, rest @ ..] = &items[..] else { return Ok(None) };
        // `with`, or `#%fx::with`, as a renamed template writes it.
        if !h.sym().is_some_and(|h| matches!(self.name(h), "with" | "#%fx::with")) {
            return Ok(None);
        }
        // The expander's record of what the path's module gives
        // (`#:relied`): held where the path is read, which says if the
        // module gives `x`.
        let (_, rest) = self.written_shape(rest)?;
        let [x] = rest else { return Ok(None) };
        let Some(x) = x.sym() else { return Ok(None) };
        let m = match m.sym() {
            Some(m) if matches!(self.name(m), "#%fx" | "#%toplevel") => return Ok(None),
            Some(m) => self.opened_named(m, s.span())?,
            None => match self.module_named(m)? {
                Some(p) => p,
                None => return Ok(None),
            },
        };
        let shown = format!("(with {} {})", self.path_shown(m), self.name(x));
        let p = self.interner.intern(&format!("§path:{shown}"));
        self.arena.withs.paths.insert(p, (m, x));
        Ok(Some(p))
    }

    /// A path's name, `§path:(with (with m a) b)`, as its first name and
    /// its members', `(m, [a, b])`; a variable's, itself and none.
    pub(crate) fn path_steps_of(&self, m: Sym) -> (Sym, Vec<Sym>) {
        match self.arena.withs.paths.get(&m).copied() {
            Some((p, x)) => {
                let (root, mut path) = self.path_steps_of(p);
                path.push(x);
                (root, path)
            }
            None => (m, Vec::new()),
        }
    }

    /// The name of path `(with … x)` from `m`, `§path:(with m x)`, noted
    /// (`WithTables::paths`), as `module_named` makes it; `m` itself if
    /// `path` is empty.
    pub(crate) fn path_named(&mut self, m: Sym, path: &[Sym]) -> Sym {
        let mut out = m;
        for x in path {
            let shown = format!("(with {} {})", self.path_shown(out), self.name(*x));
            let p = self.interner.intern(&format!("§path:{shown}"));
            self.arena.withs.paths.insert(p, (out, *x));
            out = p;
        }
        out
    }

    /// The type of the member `path` reaches in a module of type `t`, as
    /// written (no binding's): `t` itself if `path` is empty.
    pub(crate) fn member_type_at(&self, t: TyId, path: &[Sym]) -> Option<TyId> {
        let mut t = t;
        for x in path {
            let Ty::Module { vals, .. } = self.arena.get(self.arena.resolve(t)) else { return None };
            t = vals.iter().find(|(n, _)| n == x)?.1;
        }
        Some(t)
    }

    /// A module's name as written: a path's `(with m x)`, a variable's
    /// itself.
    pub(crate) fn path_shown(&self, m: Sym) -> String {
        let n = self.name(m);
        n.strip_prefix("§path:").or_else(|| n.strip_prefix("§with:")).unwrap_or(n).to_string()
    }

    /// Whether `f` is `(include m)`, its shape written or not.
    fn include_item(&self, f: &Syn) -> bool {
        matches!(f.list().as_deref(), Some([_, _, rest @ ..]) if self.written_shape(rest).is_ok_and(|(_, r)| r.is_empty()))
    }

    /// `(include m #:relied S)`'s module, `m`, held to its shape where it is
    /// checked.
    fn parse_include_item(&mut self, f: &Syn) -> R<ExpId> {
        let listed = f.list();
        let [_, m, rest @ ..] = listed.as_deref().expect("an include") else { unreachable!("an include") };
        let (shape, _) = self.written_shape(rest)?;
        let m = self.parse_exp_syn(m)?;
        if let Some(s) = shape {
            self.arena.withs.shaped.insert(m, s);
        }
        Ok(m)
    }

    /// `#:relied S` at the start of `rest`, as the expander writes it into
    /// a form that opens a module (`Macros::shaped`): the module's names,
    /// `((value …) (description …))`, or `#f` where they are not known;
    /// and what follows it.
    pub(crate) fn written_shape<'s>(&self, rest: &'s [Syn]) -> R<(Option<Option<crate::ast::Relied>>, &'s [Syn])> {
        let [k, s, after @ ..] = rest else { return Ok((None, rest)) };
        if !matches!(&k.view(), V::Keyword(w) if self.name(*w) == "relied") {
            return Ok((None, rest));
        }
        if matches!(s.view(), V::Bool(false)) {
            return Ok((Some(None), after));
        }
        let shape = self.shape_read(s).ok_or_else(|| FxError::at(s.span(), "a module's shape: `((value …) (description …))`, the names it gives that the program asked of it"))?;
        Ok((Some(Some(shape)), after))
    }

    /// What a form relied on of a module, `s`, as `Asked::written`
    /// writes it: `((value …) (description …))`.
    fn shape_read(&self, s: &Syn) -> Option<crate::ast::Relied> {
        let names = |l: &Syn| -> Option<Vec<Sym>> {
            let l: Vec<Syn> = if matches!(l.view(), V::Nil) { Vec::new() } else { l.list()? };
            l.iter().map(|n| n.sym()).collect()
        };
        match s.list().as_deref()? {
            [v, d] => Some(crate::ast::Relied { vals: names(v)?, descs: names(d)? }),
            _ => None,
        }
    }

    /// `(product …)`, of `parse_exp`.
    fn parse_product_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let mut fields = Vec::new();
        for p in &items[1..] {
            let pair = self.items(p, "`(label expression)`")?.to_vec();
            let [label, e] = &pair[..] else {
                return Err(FxError::at(p.span(), "`(product (label expression) …)`"));
            };
            let label = self.label(label)?;
            if fields.iter().any(|(l, _)| *l == label) {
                return Err(FxError::at(p.span(), format!("`{}` appears twice", self.name(label))));
            }
            fields.push((label, self.parse_exp_syn(e)?));
        }
        Ok(self.arena.exp(span, Exp::Product(fields)))
    }

    /// `(extract …)`, of `parse_exp`.
    fn parse_extract_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, e, label] = &items[..] else {
            return Err(FxError::at(span, "`(extract expression label)`"));
        };
        let label = self.label(label)?;
        let e = self.parse_exp_syn(e)?;
        Ok(self.arena.exp(span, Exp::Extract(e, label)))
    }

    /// `(sum …)`, of `parse_exp`.
    fn parse_sum_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        // `(sum ⟨hole⟩)`: the hole is a tag; the payload, nothing yet.
        if let (Some(h), [_, tag]) = (self.holes, &items[..])
            && tag.sym() == Some(h.exp)
        {
            let unit = self.arena.exp(span, Exp::Unit);
            return Ok(self.arena.exp(span, Exp::Sum(h.tag, unit)));
        }
        let [_, tag, e] = &items[..] else {
            return Err(FxError::at(span, "`(sum tag expression)`"));
        };
        let tag = self.label(tag)?;
        let e = self.parse_exp_syn(e)?;
        Ok(self.arena.exp(span, Exp::Sum(tag, e)))
    }

    /// `(letregion …)` / `(letfreeze …)` / `(letrena …)` / `(letreap …)`, of `parse_exp`.
    fn parse_letregion_form(&mut self, span: fixpt_read::Span, items: &[Syn], form: &str) -> R<ExpId> {
        let [_, name, body @ ..] = &items[..] else {
            return Err(FxError::at(span, format!("`({form} name body …)`")));
        };
        // `(letfreeze (r p) body …)` freezes into place `p`;
        // `(letfreeze r body …)` into the heap.
        let listed = name.list();
        let (name, into) = match listed.as_deref() {
            Some([n, p]) if form == "letfreeze" => (n, Some(self.parse_place(p)?)),
            _ => (name, None),
        };
        let name = name.sym().filter(|n| !self.name(*n).starts_with('@')).ok_or_else(|| {
            FxError::at(name.span(), format!("a `{form}` binds a region variable's name, without `@`"))
        })?;
        let form = match form {
            "letregion" => RegionForm::Region,
            "letfreeze" => RegionForm::Freeze(match into {
                Some(Region::Var(p)) => Some(p),
                _ => None,
            }),
            "letrena" => RegionForm::Arena,
            _ => RegionForm::Reap,
        };
        let depth = self.dscope.len();
        // `letrena` and `letreap` make a place (which is also a
        // region), `letregion` a region only.
        let kind = if matches!(form, RegionForm::Region | RegionForm::Freeze(_)) { Kind::Region } else { Kind::Place };
        let region = self.arena.dvar_of(name, kind);
        // Fresh, so it aliases nothing (Lucassen's `PRIVATE`).
        self.arena.set_distinct(region);
        // A `letfreeze`'s data leaves in the place it freezes into, so
        // it may be allocated only in that place or one outliving it:
        // those are all it won't outlive.
        let outer = match form {
            RegionForm::Freeze(Some(p)) => [p].into_iter().chain(self.arena.outer(p).iter().copied()).collect(),
            RegionForm::Freeze(None) => Vec::new(),
            _ => self.lifetimes.clone(),
        };
        self.arena.set_outer(region, outer);
        self.dscope.push((name, DScope::Var(region, kind)));
        self.lifetimes.push(region);
        let body = self.parse_body(span, body);
        self.lifetimes.pop();
        self.dscope.truncate(depth);
        Ok(self.arena.exp(span, Exp::LetRegion { form, region, body: body? }))
    }

    /// `(prompt …)`, of `parse_exp`.
    fn parse_prompt_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let [_, tag, body, handler] = &items[..] else {
            return Err(FxError::at(span, "`(prompt tag body handler)`"));
        };
        let (tag, body, handler) = (self.parse_exp_syn(tag)?, self.parse_exp_syn(body)?, self.parse_exp_syn(handler)?);
        Ok(self.arena.exp(span, Exp::Prompt { tag, body, handler }))
    }

    /// An application, `(f arg …)`, of `parse_exp`.
    fn parse_application_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let fun = self.parse_exp_syn(&items[0])?;
        let args = items[1..].iter().map(|a| self.parse_exp_syn(a)).collect::<R<Vec<_>>>()?;
        Ok(self.arena.exp(span, Exp::App { fun, args }))
    }


    /// `(cond (test e …) … (else e …))`: nested `if`s. FX has no unspecified
    /// value, so the `else` is required.
    fn parse_cond(&mut self, span: fixpt_read::Span, clauses: &[Syn]) -> R<ExpId> {
        let Some((last, init)) = clauses.split_last() else {
            return Err(FxError::at(span, "a `cond` needs at least an `else` clause"));
        };
        let parts = self.items(last, "a cond clause")?.to_vec();
        if parts.first().and_then(|h| h.sym()).map(|h| self.name(h)) != Some("else") {
            return Err(FxError::at(last.span(), "a `cond` must end with an `else` clause: FX has no unspecified value"));
        }
        let mut out = self.parse_body(last.span(), &parts[1..])?;
        for c in init.iter().rev() {
            let parts = self.items(c, "a cond clause")?.to_vec();
            let [test, body @ ..] = &parts[..] else {
                return Err(FxError::at(c.span(), "a cond clause is `(test expression …)`"));
            };
            let test = self.parse_exp_syn(test)?;
            let then = self.parse_body(c.span(), body)?;
            out = self.arena.exp(c.span(), Exp::If { test, then, els: out });
        }
        Ok(out)
    }

    /// `(with #%fx name)`: what an expansion calls, the standard binding,
    /// whatever shadows or redefines `name` where it is (`TODO.md` §46).
    fn standard_ref_at(&mut self, span: fixpt_read::Span, name: &str) -> ExpId {
        let s = self.interner.intern(name);
        let body = self.arena.exp(span, Exp::Var(s));
        let module = self.interner.intern("#%fx");
        self.arena.exp(span, Exp::With { module, body })
    }

    /// `(typecase e (shape name body) … (else name body))` on a union's members
    /// (`docs/research/logical-types.md`, L1): `(let ((§typecase-value e))
    /// (if (int? §typecase-value) (let ((name §typecase-value)) body) …
    /// else))`, each arm's test its shape's standard predicate, which narrows
    /// the value for the arm and for those after it (a variable tested as it
    /// is). The `else` is required, as `case`'s is.
    fn parse_typecase(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let usage = "`(typecase expression (shape name body) … (else name body))`";
        let [_, e, arms @ ..] = items else {
            return Err(FxError::at(span, usage));
        };
        let Some((last, init)) = arms.split_last() else {
            return Err(FxError::at(span, "a `typecase` needs at least an `else` clause"));
        };
        // A variable, which nothing assigns, is tested as it is, so that
        // what each test narrows it to holds of it in the arms after; any
        // other expression is bound once.
        let direct = e.sym();
        let (tmp, e) = match direct {
            Some(s) => (s, None),
            None => (self.fresh_name("§typecase-value", items), Some(self.parse_exp_syn(e)?)),
        };
        let mut tests = Vec::new();
        for arm in init {
            let parts = self.items(arm, usage)?.to_vec();
            let [shape, x, body] = &parts[..] else {
                return Err(FxError::at(arm.span(), usage));
            };
            let name = shape.sym().map(|s| self.name(s).to_string());
            let Some(pred) = name.and_then(|n| typecase_predicate(&n)) else {
                let shapes: Vec<&str> = TYPECASE_SHAPES.iter().map(|(s, _)| *s).collect();
                return Err(FxError::at(shape.span(), format!("a shape `typecase` tests is one of {}", shapes.join(", "))));
            };
            let x = x.sym().ok_or_else(|| FxError::at(x.span(), "a name"))?;
            tests.push((pred, x, self.parse_exp_syn(body)?, arm.span()));
        }
        // `(else body)`, or `(else name body)`, `name` the value as what
        // the arms leave it.
        let parts = self.items(last, usage)?.to_vec();
        let else_usage = "a `typecase` must end with an `else` clause, `(else body)` or `(else name body)`";
        let (head, name, body) = match &parts[..] {
            [head, body] => (head, None, body),
            [head, name, body] => (head, Some(name.sym().ok_or_else(|| FxError::at(name.span(), "a name"))?), body),
            _ => return Err(FxError::at(last.span(), else_usage)),
        };
        if head.sym().map(|h| self.name(h)) != Some("else") {
            return Err(FxError::at(last.span(), else_usage));
        }
        // Each arm's parts at the arm, as a `cond`'s clause's are: where an
        // arm is skipped under a member of an `allof`, that is all it skips.
        let mut chain = self.parse_exp_syn(body)?;
        if let Some(x) = name {
            let v = self.arena.exp(last.span(), Exp::Var(tmp));
            chain = self.arena.exp(last.span(), Exp::Let { bindings: vec![(x, v)], body: chain });
        }
        for (pred, x, body, at) in tests.into_iter().rev() {
            let f = self.standard_ref_at(at, pred);
            let a = self.arena.exp(at, Exp::Var(tmp));
            let test = self.arena.exp(at, Exp::App { fun: f, args: vec![a] });
            let v = self.arena.exp(at, Exp::Var(tmp));
            let then = self.arena.exp(at, Exp::Let { bindings: vec![(x, v)], body });
            chain = self.arena.exp(at, Exp::If { test, then, els: chain });
        }
        Ok(match e {
            Some(e) => self.arena.exp(span, Exp::Let { bindings: vec![(tmp, e)], body: chain }),
            None => chain,
        })
    }

    /// `(bool (then P …) (else Q …))`, the result of a procedure of `n`
    /// parameters: a `bool` that proves each `P` of its arguments where it is
    /// true, each `Q` where false, a proposition `(shape i shape)` or `(not
    /// (shape i shape))`, `i` a parameter's number from 0; what it ensures
    /// (`crate::specs::latent`).
    fn parse_proving(&mut self, s: &Syn, n: usize) -> R<crate::logic::Formula<crate::ast::Named>> {
        let usage = "`(bool (then proposition …) (else proposition …))`";
        let items = self.items(s, usage)?.to_vec();
        let [_, then, els] = &items[..] else {
            return Err(FxError::at(s.span(), usage));
        };
        let then = self.parse_props(then, "then", n)?;
        let els = self.parse_props(els, "else", n)?;
        Ok(crate::specs::latent(&then, &els))
    }

    fn parse_props(&mut self, s: &Syn, which: &str, n: usize) -> R<Vec<crate::ast::Prop>> {
        let usage = format!("`({which} proposition …)`");
        let items = self.items(s, &usage)?.to_vec();
        if items.first().and_then(|h| h.sym()).map(|h| self.name(h)) != Some(which) {
            return Err(FxError::at(s.span(), usage));
        }
        items[1..].iter().map(|p| self.parse_prop(p, n)).collect()
    }

    /// A proposition (`crate::ast::Prop`), of a procedure of `n`
    /// parameters.
    fn parse_prop(&mut self, p: &Syn, n: usize) -> R<crate::ast::Prop> {
        use crate::ast::{Prop, Rel};
        let usage = "a proposition: `(shape i shape)`, `(acyclic i)`, `(nat i)`, `(length i j)`, `(< a b)`, `(<= a b)`, `(= a b)`, or `(not …)` of a shape or an `=`";
        let parts = self.items(p, usage)?.to_vec();
        let head = |c: &Self, x: &Syn| x.sym().map(|h| c.name(h).to_string());
        let (negated, form) = match &parts[..] {
            [h, inner] if head(self, h).as_deref() == Some("not") => (true, inner.clone()),
            _ => (false, p.clone()),
        };
        let parts = self.items(&form, usage)?.to_vec();
        let name = parts.first().and_then(|h| head(self, h)).unwrap_or_default();
        match (name.as_str(), &parts[1..], negated) {
            ("shape", [i, k], _) => {
                let param = self.prop_param(i, n)?;
                let Some(shape) = head(self, k).and_then(|k| crate::check::SHAPES.iter().position(|(s, _)| *s == k)) else {
                    let shapes: Vec<&str> = crate::check::SHAPES.iter().map(|(s, _)| *s).collect();
                    return Err(FxError::at(k.span(), format!("a shape, one of {}", shapes.join(", "))));
                };
                Ok(Prop::Shape { param, shape, negated })
            }
            ("acyclic", [i], false) => Ok(Prop::Acyclic(self.prop_param(i, n)?)),
            ("nat", [i], false) => Ok(Prop::Nat(self.prop_param(i, n)?)),
            ("length", [i, j], false) => {
                let i = self.prop_param(i, n)?;
                Ok(Prop::Length(i, self.prop_param(j, n)?))
            }
            (r @ ("<" | "<=" | "="), [x, y], not) if !not || r == "=" => {
                let a = self.prop_term(x, n)?;
                let b = self.prop_term(y, n)?;
                let op = match (r, not) {
                    ("<", _) => Rel::Lt,
                    ("<=", _) => Rel::Le,
                    (_, false) => Rel::Eq,
                    _ => Rel::Ne,
                };
                Ok(Prop::Rel { op, a, b })
            }
            _ => Err(FxError::at(form.span(), usage)),
        }
    }

    /// A parameter's number, from 0, of a procedure of `n`.
    fn prop_param(&self, i: &Syn, n: usize) -> R<usize> {
        match self.literal_int(i).filter(|i| *i >= 0 && (*i as usize) < n) {
            Some(k) => Ok(k as usize),
            None => Err(FxError::at(i.span(), format!("a parameter's number, from 0 to {}", n as i64 - 1))),
        }
    }

    /// A size in a proposition: a parameter's number, `(length i)` or
    /// `(lit k)`.
    fn prop_term(&mut self, x: &Syn, n: usize) -> R<crate::ast::Term> {
        use crate::ast::Term;
        if self.literal_int(x).is_some() {
            return Ok(Term::Param(self.prop_param(x, n)?));
        }
        let usage = "a size: a parameter's number, `(length i)`, or `(lit k)`";
        let parts = self.items(x, usage)?.to_vec();
        match &parts[..] {
            [h, i] if h.sym().is_some_and(|h| self.name(h) == "length") => Ok(Term::Length(self.prop_param(i, n)?)),
            [h, k] if h.sym().is_some_and(|h| self.name(h) == "lit") => match self.literal_int(k).filter(|k| *k >= 0) {
                Some(k) => Ok(Term::Lit(k)),
                None => Err(FxError::at(k.span(), "a natural")),
            },
            _ => Err(FxError::at(x.span(), usage)),
        }
    }

    /// A name for an expansion's own variable that `forms` never mention:
    /// `base`, else `base1`, `base2` and so on. The variable's scope is
    /// within the form, and nothing refers to a name it does not write, so
    /// it captures nothing and nothing captures it.
    fn fresh_name(&mut self, base: &str, forms: &[Syn]) -> Sym {
        fn mentions(s: &Syn, out: &mut fixpt_hash::HashSet<Sym>) {
            match &s.view() {
                V::Symbol(x) => {
                    out.insert(*x);
                }
                V::List { items, tail } => {
                    items.iter().for_each(|i| mentions(i, out));
                    tail.iter().for_each(|t| mentions(t, out));
                }
                V::Vector(items) => items.iter().for_each(|i| mentions(i, out)),
                _ => {}
            }
        }
        let mut seen = fixpt_hash::HashSet::default();
        forms.iter().for_each(|f| mentions(f, &mut seen));
        (0..)
            .map(|i| if i == 0 { base.to_string() } else { format!("{base}{i}") })
            .map(|n| self.interner.intern(&n))
            .find(|s| !seen.contains(s))
            .expect("a name")
    }

/// The fewest data a `case` searches by halving rather than in turn, by
/// kind: measured natively, register code (`TODO.md` §46). Characters never:
/// `char->integer` is a call-out, and every `char=?` a single instruction.
const CASE_TREE_INTS: usize = 8;
const CASE_TREE_STRINGS: usize = 16;
const CASE_TREE_SYMBOLS: usize = 32;
/// The same where the leaves give an index, which a second search takes to
/// a body: integers and symbols then pay only from more data.
const CASE_TREE_INTS_INDEXED: usize = 32;
const CASE_TREE_SYMBOLS_INDEXED: usize = 64;

    /// `(case key ((datum …) e …) … (else e …))` on atoms (`TODO.md` §46):
    /// `(let ((§case-key key)) …)` and a chain of `if`s, each datum compared
    /// by its kind's equality: `=` on integers, `char=?`, `string=?`,
    /// `symbol=?`, `bool=?`. The data are of one kind and distinct, and the
    /// `else` is required, as `cond`'s is.
    fn parse_case(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let usage = "`(case key ((datum …) expression …) … (else expression …))`";
        let [key, clauses @ ..] = items else {
            return Err(FxError::at(span, usage));
        };
        let Some((last, init)) = clauses.split_last() else {
            return Err(FxError::at(span, "a `case` needs at least an `else` clause"));
        };
        let parts = self.items(last, "a case clause")?.to_vec();
        if parts.first().and_then(|h| h.sym()).map(|h| self.name(h)) != Some("else") {
            return Err(FxError::at(last.span(), "a `case` must end with an `else` clause: FX has no unspecified value"));
        }
        // A variable, which nothing assigns, is compared as it is; any other
        // key is bound once.
        let key_span = key.span();
        let direct = key.sym().filter(|_| !init.is_empty());
        let (tmp, key) = match direct {
            Some(s) => (s, None),
            None => (self.fresh_name("§case-key", items), Some(self.parse_exp_syn(key)?)),
        };
        let (mut kind, mut seen) = (None, fixpt_hash::HashSet::default());
        let mut arms = Vec::new();
        // Each datum's test, the value a tree sorts it by (if it has one)
        // and its clause, for `case_tree`.
        let mut entries: Vec<(ExpId, Option<i64>, usize)> = Vec::new();
        for c in init {
            let parts = self.items(c, "a case clause")?.to_vec();
            let [data, body @ ..] = &parts[..] else {
                return Err(FxError::at(c.span(), "a case clause is `((datum …) expression …)`"));
            };
            let data = self.items(data, "a case clause's data, `(datum …)`")?.to_vec();
            if data.is_empty() {
                return Err(FxError::at(c.span(), "a case clause has at least one datum"));
            }
            let mut tests = Vec::new();
            for d in &data {
                let (k, eq, lit, text) = self.case_datum(d)?;
                if *kind.get_or_insert(k) != k {
                    return Err(FxError::at(d.span(), "a `case`'s data are all of one kind: integers, characters, strings, symbols or booleans"));
                }
                if !seen.insert(text) {
                    return Err(FxError::at(d.span(), "a datum appears twice in this `case`"));
                }
                let f = self.standard_ref_at(d.span(), eq);
                let a = self.arena.exp(key_span, Exp::Var(tmp));
                let test = self.arena.exp(d.span(), Exp::App { fun: f, args: vec![a, lit] });
                tests.push(test);
                entries.push((test, self.case_sort_key(k, d), arms.len()));
            }
            arms.push((c.span(), tests, body.to_vec()));
        }
        // The bodies first to last, then the `else`'s, as the FX-26 parser.
        let mut thens = Vec::new();
        for (cspan, _, body) in &arms {
            thens.push(self.parse_body(*cspan, body)?);
        }
        let mut out = self.parse_body(last.span(), &parts[1..])?;
        // A clause per datum and an `else` of one atom: each leaf gives its
        // body, the `else` made again at each, with no index to search.
        let atom_else = matches!(&parts[1..], [x] if !matches!(x.view(), V::List { .. } | V::Vector(_)));
        let direct = (atom_else && entries.len() == arms.len()).then(|| (last.span(), parts[1].clone()));
        let tree_from = match (kind, direct.is_some()) {
            (Some(0), true) => Self::CASE_TREE_INTS,
            (Some(0), false) => Self::CASE_TREE_INTS_INDEXED,
            (Some(2), _) => Self::CASE_TREE_STRINGS,
            (Some(3), true) => Self::CASE_TREE_SYMBOLS,
            (Some(3), false) => Self::CASE_TREE_SYMBOLS_INDEXED,
            _ => usize::MAX,
        };
        if entries.len() >= tree_from && entries.iter().all(|e| e.1.is_some()) {
            let mut bodies = thens;
            bodies.push(out);
            let hash = match kind {
                Some(2) => Some("string-hash"),
                Some(3) => Some("symbol-name-hash"),
                _ => None,
            };
            let tree = self.case_tree(span, items, hash, key_span, tmp, entries, bodies, direct)?;
            return Ok(match key {
                Some(key) => self.arena.exp(span, Exp::Let { bindings: vec![(tmp, key)], body: tree }),
                None => tree,
            });
        }
        for ((cspan, tests, _), then) in arms.into_iter().zip(thens).rev() {
            let mut tests = tests.into_iter().rev();
            let mut test = tests.next().expect("a datum");
            for t in tests {
                let yes = self.arena.exp(cspan, Exp::Bool(true));
                test = self.arena.exp(cspan, Exp::If { test: t, then: yes, els: test });
            }
            out = self.arena.exp(cspan, Exp::If { test, then, els: out });
        }
        Ok(match key {
            Some(key) => self.arena.exp(span, Exp::Let { bindings: vec![(tmp, key)], body: out }),
            None => out,
        })
    }

    /// What a `case` tree sorts datum `d`, of kind `k`, by: an integer's
    /// value (a fixnum's), a string's or a symbol's hash, as the runtime
    /// computes them (`%string-hash`, `%symbol-hash`); none otherwise.
    fn case_sort_key(&self, k: u8, d: &Syn) -> Option<i64> {
        match (k, &d.view()) {
            (0, V::Number(fixpt_read::Num::Int(n))) if (FIXNUM_MIN..=FIXNUM_MAX).contains(n) => Some(*n),
            (2, V::Str(t)) => Some(fixpt_heap::heap::string_hash_of(t)),
            (3, V::Symbol(x)) => Some(fixpt_heap::heap::symbol_hash_of(self.name(*x))),
            _ => None,
        }
    }

    /// A `case` of many data as two searches (`TODO.md` §46, Clinger's
    /// "Rapid Case Dispatch"): the clause's index found by halving the data
    /// sorted (by the integer, or by a hash of the key computed once), each
    /// leaf of three or fewer data their tests, in order; then the body by
    /// halving the indices, `bodies` the clauses' and the `else`'s last.
    #[allow(clippy::too_many_arguments)]
    fn case_tree(
        &mut self,
        span: fixpt_read::Span,
        items: &[Syn],
        hash_op: Option<&str>,
        key_span: fixpt_read::Span,
        key: Sym,
        mut entries: Vec<(ExpId, Option<i64>, usize)>,
        bodies: Vec<ExpId>,
        direct: Option<(fixpt_read::Span, Syn)>,
    ) -> R<ExpId> {
        entries.sort_by_key(|e| e.1);
        let m = bodies.len() - 1;
        let (hash, index) = (self.fresh_name("§case-hash", items), self.fresh_name("§case-index", items));
        let (by, by_span) = if hash_op.is_some() { (hash, span) } else { (key, key_span) };
        let tree = match &direct {
            Some(els) => {
                let leaves = CaseLeaves::Bodies(&bodies, els);
                self.case_index(span, by, by_span, &entries, m, &leaves)?
            }
            None => {
                let found = self.case_index(span, by, by_span, &entries, m, &CaseLeaves::Index)?;
                let chosen = self.case_bodies(span, index, &bodies, 0, m);
                self.arena.exp(span, Exp::Let { bindings: vec![(index, found)], body: chosen })
            }
        };
        let Some(op) = hash_op else { return Ok(tree) };
        let f = self.standard_ref_at(span, op);
        let k = self.arena.exp(key_span, Exp::Var(key));
        let h = self.arena.exp(span, Exp::App { fun: f, args: vec![k] });
        Ok(self.arena.exp(span, Exp::Let { bindings: vec![(hash, h)], body: tree }))
    }

    /// The clause index of `entries` (sorted, each its test and sort value),
    /// `m` for none: `by` (the key, or its hash) halved against the sort
    /// values; three or fewer, or all of one value, their tests in turn.
    fn case_index(
        &mut self,
        span: fixpt_read::Span,
        by: Sym,
        by_span: fixpt_read::Span,
        entries: &[(ExpId, Option<i64>, usize)],
        m: usize,
        leaves: &CaseLeaves,
    ) -> R<ExpId> {
        let n = entries.len();
        let key_of = |i: usize| entries[i].1.expect("sorted by a value");
        // A split between unequal values, nearest the middle.
        let mut mid = n / 2;
        while mid < n && mid > 0 && key_of(mid) == key_of(mid - 1) {
            mid += 1;
        }
        if mid == n {
            mid = n / 2;
            while mid > 0 && key_of(mid) == key_of(mid - 1) {
                mid -= 1;
            }
        }
        if n <= 3 || mid == 0 {
            let mut out = match leaves {
                CaseLeaves::Index => self.arena.exp(span, Exp::Int(m as i64)),
                CaseLeaves::Bodies(_, (els_span, els)) => self.parse_body(*els_span, std::slice::from_ref(els))?,
            };
            for (test, _, c) in entries.iter().rev() {
                let then = match leaves {
                    CaseLeaves::Index => self.arena.exp(span, Exp::Int(*c as i64)),
                    CaseLeaves::Bodies(bodies, _) => bodies[*c],
                };
                out = self.arena.exp(span, Exp::If { test: *test, then, els: out });
            }
            return Ok(out);
        }
        let less = self.standard_ref_at(span, "<");
        let v = self.arena.exp(by_span, Exp::Var(by));
        let pivot = self.arena.exp(span, Exp::Int(key_of(mid)));
        let test = self.arena.exp(span, Exp::App { fun: less, args: vec![v, pivot] });
        let then = self.case_index(span, by, by_span, &entries[..mid], m, leaves)?;
        let els = self.case_index(span, by, by_span, &entries[mid..], m, leaves)?;
        Ok(self.arena.exp(span, Exp::If { test, then, els }))
    }

    /// The body of index `lo`..=`hi` that `index` names, by halving.
    fn case_bodies(&mut self, span: fixpt_read::Span, index: Sym, bodies: &[ExpId], lo: usize, hi: usize) -> ExpId {
        if lo == hi {
            return bodies[lo];
        }
        let mid = (lo + hi).div_ceil(2);
        let less = self.standard_ref_at(span, "<");
        let i = self.arena.exp(span, Exp::Var(index));
        let pivot = self.arena.exp(span, Exp::Int(mid as i64));
        let test = self.arena.exp(span, Exp::App { fun: less, args: vec![i, pivot] });
        let then = self.case_bodies(span, index, bodies, lo, mid - 1);
        let els = self.case_bodies(span, index, bodies, mid, hi);
        self.arena.exp(span, Exp::If { test, then, els })
    }

    /// A `case` datum: its kind, its kind's equality, its literal, and a
    /// text that tells it from the others.
    fn case_datum(&mut self, d: &Syn) -> R<(u8, &'static str, ExpId, String)> {
        let bad = "a `case` datum is an integer, a character, a string, a symbol or a boolean";
        let (kind, eq, text) = match &d.view() {
            V::Number(fixpt_read::Num::Int(n)) => (0, "=", format!("{n}")),
            V::Number(fixpt_read::Num::Big { negative, digits, radix }) => {
                (0, "=", format!("{negative}:{radix}:{}", digits.trim_start_matches('0')))
            }
            V::Char(c) => (1, "char=?", format!("{c}")),
            V::Str(t) => (2, "string=?", t.clone()),
            V::Bool(b) => (4, "bool=?", format!("{b}")),
            V::Symbol(sym) => {
                let text = self.name(*sym).to_string();
                let lit = self.arena.exp(d.span(), Exp::Symbol(*sym));
                return Ok((3, "symbol=?", lit, text));
            }
            _ => return Err(FxError::at(d.span(), bad)),
        };
        Ok((kind, eq, self.parse_exp_syn(d)?, text))
    }

    /// A procedure type's parameter written `(name type)`: its name and
    /// type, where `name` names no type or type form.
    pub(crate) fn named_param(&self, p: &Syn) -> Option<(Sym, Syn)> {
        let listed = p.list();
        let [n, colon, t] = listed.as_deref()? else { return None };
        (colon.sym().map(|c| self.name(c)) == Some(":")).then_some(())?;
        Some((n.sym()?, t.clone()))
    }

    /// `(h t)`, parameter `p`, is `h` applied; refused, saying how to name
    /// a parameter, where `h` is no description function: where `later`
    /// (the parameters after it, the result, the specification's clauses)
    /// names `h`, as `(select h x)` or a proposition does; or where `h` is
    /// unknown and no module included or opened by `with` may give it.
    fn misnamed_param(&self, p: &Syn, later: &[&Syn]) -> R<()> {
        let listed = p.list();
        let Some([h, _]) = listed.as_deref() else { return Ok(()) };
        let Some(h) = h.sym() else { return Ok(()) };
        let name = self.name(h);
        if TYPE_FORMS.contains(&name) || crate::top::KEYWORDS.contains(&name) || self.lookup_desc(h).is_some() || self.base.contains_key(&h) {
            return Ok(());
        }
        let fix = format!("to name a parameter, write `({name} : type)`");
        if let Some(used) = later.iter().find_map(|s| self.named_in(s, h)) {
            let what = if used.is_empty() { "what follows".to_string() } else { format!("`{used}` after it") };
            return Err(FxError::at(p.span(), format!("`({name} …)` applies `{name}`, but {what} names `{name}`: {fix}")));
        }
        if self.include_scope == 0 && self.withs_over(h).is_empty() {
            return Err(FxError::at(p.span(), format!("`{name}` is not a description function: {fix}")));
        }
        Ok(())
    }

    /// Where `s` has `n` other than as a list's head: the list it is in,
    /// shown if all of it is names, else "".
    fn named_in(&self, s: &Syn, n: Sym) -> Option<String> {
        let listed = s.list();
        let items = listed.as_deref()?;
        let skip = usize::from(items.first().is_some_and(|x| x.sym().is_some()));
        if items[skip..].iter().any(|x| x.sym() == Some(n)) {
            let names: Option<Vec<&str>> = items.iter().map(|x| x.sym().map(|y| self.name(y))).collect();
            return Some(names.map_or(String::new(), |ns| format!("({})", ns.join(" "))));
        }
        items.iter().find_map(|x| self.named_in(x, n))
    }

    /// `t` (read at `span`) with each `(select m x)` of a parameter named
    /// before it, the `k`th, made `(select $k x)`; the parameters' types
    /// `tys`. One whose parameter's type is a module's that gives no type
    /// `x` is refused here, where it is read, not at a call, which would put
    /// in the argument's own `x` (`TODO.md` §135); of a type not a module's,
    /// left to the call.
    fn select_params(&mut self, t: TyId, names: &[Option<Sym>], tys: &[TyId], span: fixpt_read::Span) -> R<TyId> {
        if names.iter().all(|n| n.is_none()) {
            return Ok(t);
        }
        let mut found = Vec::new();
        self.selects_in(t, &mut Default::default(), &mut found);
        let mut sel = fixpt_hash::HashMap::default();
        for (m, x, _) in found {
            // Or a path from one, `(select (with m a …) x)`, its members'.
            let (root, path) = self.path_steps_of(m);
            if let Some(k) = names.iter().rposition(|n| *n == Some(root)) {
                if let Some(&mt) = tys.get(k)
                    && let Some(mt) = self.member_type_at(mt, &path)
                    && matches!(self.arena.get(self.arena.resolve(mt)), Ty::Module { .. })
                    && !self.module_types(mt).iter().any(|(n, _)| *n == x)
                {
                    return Err(FxError::at(span, format!("`{}` has no type `{}`", self.path_shown(m), self.name(x))));
                }
                sel.insert((m, x), self.arena.ty(Ty::ParamSel(k, path, x)));
            }
        }
        if sel.is_empty() {
            return Ok(t);
        }
        let outer = std::mem::replace(&mut self.select_map, sel);
        let r = self.subst(t, &fixpt_hash::HashMap::default());
        self.select_map = outer;
        Ok(r)
    }

    /// A `moduleof`'s components (`docs/research/first-class-modules.md`):
    /// `(abs t type)` or `(abs (t …) type)`, `(desc d T)`, `(val x T)`, each
    /// name once; the abstract types in scope in what follows them.
    fn parse_moduleof(&mut self, span: fixpt_read::Span, comps: &[Syn]) -> R<TyId> {
        let depth = self.dscope.len();
        let r = self.parse_moduleof_in(span, comps);
        self.dscope.truncate(depth);
        r
    }

    /// `(abs (f (a kind) …) type)`'s name and its parameters' kinds, unread:
    /// `(abs f (=> (kind …) type))`, as `define-generative` writes its
    /// parameters.
    fn abs_ctor(&mut self, name: &Syn, ns: &[Syn]) -> R<(Sym, Vec<Syn>)> {
        let err = || FxError::at(name.span(), ABS_CTOR_USAGE);
        let Some(f) = ns[0].sym() else { return Err(err()) };
        let mut ks = Vec::new();
        for p in &ns[1..] {
            match p.list().as_deref() {
                Some([n, k]) if n.sym().is_some() => ks.push(k.clone()),
                _ => return Err(err()),
            }
        }
        Ok((f, ks))
    }

    fn parse_moduleof_in(&mut self, span: fixpt_read::Span, comps: &[Syn]) -> R<TyId> {
        let usage = "`(moduleof (abs t type) … (desc d type) … (val x type) …)`, a label written apart from its binder `(abs #:t u type)`";
        let (mut abs, mut descs, mut vals): (Vec<(Sym, DVar)>, Vec<(Sym, TyId)>, Vec<(Sym, TyId)>) = (Vec::new(), Vec::new(), Vec::new());
        // Names given twice: as descriptions, or as values (a value may have
        // a type's name).
        let (mut seen, mut vseen): (Vec<Sym>, Vec<Sym>) = (Vec::new(), Vec::new());
        for c in comps {
            let parts = self.items(c, "a module component")?.to_vec();
            // `(abs #:t u type)`, `(desc #:d u D)`: the label `t`, which the
            // module type exports, apart from the binder `u` the items after
            // it name (`docs/research/typed-macros.md`, "a `moduleof`'s label
            // and binder written apart"); `(val #:x T)`, a label so written.
            let keyword = |s: &Syn| match s.view() {
                V::Keyword(k) => Some(k),
                _ => None,
            };
            // `(abs t type #:show "text")`: what a value of it prints as
            // where it is known only as it (`TODO.md` §359).
            let (parts, show) = match &parts[..] {
                [rest @ .., k, s] if self.head(&parts) == Some("abs") && keyword(k).is_some_and(|k| self.interner.name(k) == "show") => match s.view() {
                    V::Str(t) => (rest.to_vec(), Some(t)),
                    _ => return Err(FxError::at(s.span(), "`#:show` gives a string")),
                },
                _ => (parts, None),
            };
            let (head, name, binder, what) = match &parts[..] {
                [head, label, binder, what] if keyword(label).is_some() && binder.sym().is_some() && self.head(&parts) != Some("val") => {
                    (head, label, binder.sym(), what)
                }
                [head, name, what] => (head, name, None, what),
                _ => return Err(FxError::at(c.span(), usage)),
            };
            // `(abs (t …) type)` names several; `(abs (f (a kind) …) type)`
            // is one constructor, its parameters' kinds given.
            let mut ctor: Option<Vec<Syn>> = None;
            let names: Vec<Sym> = match (name.sym().or_else(|| keyword(name)), name.list().as_deref()) {
                (Some(n), _) => vec![n],
                (None, Some(ns)) if self.head(&parts) == Some("abs") && ns.iter().all(|n| n.sym().is_some()) => {
                    ns.iter().filter_map(|n| n.sym()).collect()
                }
                (None, Some(ns)) if self.head(&parts) == Some("abs") => {
                    let (f, ks) = self.abs_ctor(name, ns)?;
                    ctor = Some(ks);
                    vec![f]
                }
                _ => return Err(FxError::at(name.span(), "a component's name")),
            };
            let seen = if self.head(&parts) == Some("val") { &mut vseen } else { &mut seen };
            for n in &names {
                if seen.contains(n) {
                    return Err(FxError::at(c.span(), format!("`{}` appears twice", self.name(*n))));
                }
                seen.push(*n);
            }
            // `(desc %keys-t R)`, how abstract type `t` compares, which
            // `#:identity-via-rep` gives: of an abstract type of this module
            // type, declared before it (`TODO.md` §366: one with no `t` of
            // its own was included beside another's `t`, which then
            // compared as it said, whatever `t` was).
            if self.head(&parts) == Some("desc")
                && let Some(t) = self.name(names[0]).strip_prefix(crate::keys::KEYS_PREFIX)
                && !abs.iter().any(|(a, _)| self.name(*a) == t)
            {
                let msg = format!("`{}` says how `{t}` compares: this module type has no abstract type `{t}` before it", self.name(names[0]));
                return Err(FxError::at(c.span(), msg));
            }
            match self.head(&parts) {
                Some("abs") => {
                    // A type, or a type constructor: a description function
                    // to a type (`crate::kinds`).
                    let ks = match ctor.take() {
                        Some(ks) if what.sym().map(|k| self.name(k)) == Some("type") => {
                            let ks = ks.iter().map(|k| self.parse_kind(k)).collect::<R<Vec<_>>>();
                            Some(ks.map_err(|_| FxError::at(name.span(), ABS_CTOR_USAGE))?)
                        }
                        Some(_) => return Err(FxError::at(name.span(), ABS_CTOR_USAGE)),
                        None => None,
                    };
                    let kind = match what.sym().map(|k| self.name(k)) {
                        _ if ks.is_some() => self.arena.arrow(ks.unwrap_or_default(), Kind::Type),
                        Some("type") => Kind::Type,
                        _ => match self.parse_kind(what) {
                            Ok(k) if self.arena.arrow_parts(k).is_some_and(|(_, r)| r == Kind::Type) => k,
                            _ => return Err(FxError::at(what.span(), "an abstract component is a `type`, or a type constructor `(=> (kind …) type)`, for now")),
                        },
                    };
                    if show.is_some() && (kind != Kind::Type || names.len() != 1) {
                        return Err(FxError::at(c.span(), SHOW_TYPE_ONLY));
                    }
                    for n in names {
                        // Named for its label, as it prints; in scope by its
                        // binder's name.
                        let v = self.arena.dvar_of(n, kind);
                        if let Some(s) = &show {
                            self.arena.set_show(v, s.clone());
                        }
                        if kind != Kind::Type {
                            self.abstract_funs.insert(v);
                        }
                        self.dscope.push((binder.unwrap_or(n), DScope::Var(v, kind)));
                        abs.push((n, v));
                    }
                }
                // `(desc e E)`, an effect, as a module's `define-effect` gives.
                Some("desc") if self.effect_shaped(what) => {
                    let e = self.parse_effect(what)?;
                    self.dscope.push((binder.unwrap_or(names[0]), DScope::Eff(e.clone())));
                    let d = self.effect_desc(e);
                    descs.push((names[0], d));
                }
                Some("desc") if self.head(&self.items(what, "").unwrap_or_default()) == Some("dlambda") => {
                    let f = self.parse_fun(what, None)?;
                    self.dscope.push((binder.unwrap_or(names[0]), DScope::Fun(f)));
                    descs.push((names[0], f));
                }
                Some("desc") => {
                    let t = self.parse_type_syn(what)?;
                    self.dscope.push((binder.unwrap_or(names[0]), DScope::Rec(t)));
                    descs.push((names[0], t));
                }
                Some("val") => {
                    let t = self.parse_type_syn(what)?;
                    let t = self.select_members(t, &vals, what.span())?;
                    vals.push((names[0], t));
                }
                _ => return Err(FxError::at(head.span(), usage)),
            }
        }
        let _ = span;
        Ok(self.arena.ty(Ty::Module { abs, descs, vals }))
    }

    /// A `moduleof`'s value's type `t` (read at `span`) with each `(select x
    /// n)` of a value before it, the `k`th of `earlier`, made a member's,
    /// `Ty::MemberSel`: a dependent module type, its members' types naming
    /// earlier members' (`docs/research/dependent-moduleof.md`; TODO §304,
    /// Heist's should-work note, entry 11), as a procedure's parameters'
    /// may name earlier ones' (`select_params`). Written directly or by a
    /// `load-moduleof`'s argument, which is read so (`type_made`). The
    /// member must be a module that gives a type `n`.
    fn select_members(&mut self, t: TyId, earlier: &[(Sym, TyId)], span: fixpt_read::Span) -> R<TyId> {
        if earlier.is_empty() {
            return Ok(t);
        }
        let mut found = Vec::new();
        self.selects_in(t, &mut Default::default(), &mut found);
        let mut sel = fixpt_hash::HashMap::default();
        for (m, x, _) in found {
            let Some(k) = earlier.iter().rposition(|(n, _)| *n == m) else { continue };
            let mt = earlier[k].1;
            if !matches!(self.arena.get(self.arena.resolve(mt)), Ty::Module { .. }) || !self.module_types(mt).iter().any(|(n, _)| *n == x) {
                return Err(FxError::at(span, format!("`{}` gives no type `{}`: a member's type names an earlier member's types", self.name(m), self.name(x))));
            }
            sel.insert((m, x), self.arena.ty(Ty::MemberSel(k, m, x)));
        }
        if sel.is_empty() {
            return Ok(t);
        }
        let outer = std::mem::replace(&mut self.select_map, sel);
        let r = self.subst(t, &fixpt_hash::HashMap::default());
        self.select_map = outer;
        Ok(r)
    }

    /// `(load-module "path")` or, `input`, `(load-input "path")`: every
    /// load of a path is one value, made once (`TODO.md` §68). A load is its
    /// key, the path resolved (`input:` before it, for a `load-input`), as
    /// Sheldon's `(input "file")` is the file it names; its value the hidden
    /// global `§shared:key`, which the first defines, `(define §shared:key
    /// (%loaded "key" "path"))`, checked so, alone, its definition running
    /// before the form that loads it (`hoisted`). Making it must be pure: a
    /// file's state is made by applying what it makes, so that two loads
    /// that are one cannot be told apart.
    ///
    /// What it makes is the form's, at its span; the file's module, the
    /// whole file's.
    pub(crate) fn parse_load(&mut self, span: fixpt_read::Span, path: &str, input: bool) -> R<ExpId> {
        let at = match &self.base_dir {
            Some(d) if std::path::Path::new(path).is_relative() && crate::built_in_module(path).is_none() => d.join(path),
            _ => std::path::PathBuf::from(path),
        };
        // A file of module parameters is read as a `load-input` file is, its
        // value the function of them it makes (`modules_made`).
        let written_input = input;
        let input = input || takes_modules_at(&at, path);
        let key = format!("{}{}", if input { "input:" } else { "" }, at.display());
        // A file loading one that is being read, itself or one that loads
        // it: a cycle, refused, the chain named (`TODO.md` §71). As the
        // FX-26 parser's `parse-loaded`.
        if let Some(i) = self.loading.iter().position(|(k, _)| *k == key) {
            let chain: Vec<String> = self.loading[i..].iter().map(|(_, p)| format!("`{p}`")).chain([format!("`{path}`")]).collect();
            return Err(FxError::at(span, format!("a load cycle: {}", chain.join(" loads "))));
        }
        let name = match self.shared_loads.get(&key) {
            Some(n) => *n,
            None => {
                let name = self.interner.intern(&format!("§shared:{key}"));
                let sym = |c: &mut Self, s: &str| Syn::named(span, s, &mut c.interner);
                let str = |s: &str| Syn::datum(span, V::Str(s.to_string()));
                let loaded = Syn::lst(span, vec![sym(self, "%loaded"), str(&key), str(path)]);
                let form = Syn::lst(span, vec![sym(self, "define"), Syn::symbol(span, name, &self.interner), loaded]);
                let made = self.top_defining_syn(&form)?;
                for (top, _) in &made.run {
                    // Pure but for reading globals: the hidden globals of the
                    // files it loads, which never change.
                    if let crate::top::Top::Define { effect, .. } = top
                        && !effect.0.iter().all(|a| matches!(a, crate::ast::Atom::Read(r) if r.is_globals()))
                    {
                        return Err(FxError::at(
                            span,
                            format!(
                                "a loaded file is one value for all its loads, made once, so making it must be pure, and this one has {}\n  a file whose definitions make state as it is made is a program's: run it with `,load FILE` or `fixpt run`; or, a module, give its state in a `lambda` it gives, which each caller applies",
                                self.show_effect(effect)
                            ),
                        ));
                    }
                }
                // The type its load is checked at, for a `.fasl` of it.
                if let Some((crate::top::Top::Define { ty, exp, .. }, _)) = made.run.first()
                    && let Some(f) = self.shared_files.get_mut(&name)
                {
                    f.ty = Some(*ty);
                    f.exp = f.fasl.is_none().then_some(*exp);
                }
                self.hoisted.extend(made.hoisted);
                self.hoisted.extend(made.run);
                self.shared_loads.insert(key, name);
                self.shared_globals.insert(name);
                name
            }
        };
        // One of the loads of the file being read, if one is: a `.fasl`'s.
        if let Some(deps) = self.reading_deps.last_mut()
            && !deps.iter().any(|(_, _, n)| *n == name)
        {
            deps.push((path.to_string(), written_input, name));
        }
        let var = self.arena.exp(span, Exp::Var(name));
        if !input {
            return Ok(var);
        }
        // A `load-input`'s value: its module's one item, `input`.
        let item = self.interner.intern("input");
        let body = self.arena.exp(span, Exp::Var(item));
        Ok(self.arena.exp(span, Exp::With { module: name, body }))
    }

    /// `(restrict T name …)`, `items`: module type `T` with only the values,
    /// types and effects named. It drops names, not types: a description
    /// not named is spelt out where a type kept uses it; an abstract type
    /// not named that a type kept mentions stays, unnamed, `§hidden:t`,
    /// so a module of `T` fits it (`bare_name`), and a client may pass its
    /// values but not name its type. `T` must be known as a module's type
    /// where it is read: a `define-type` of one is read in order.
    fn restricted(&mut self, s: &Syn, items: &[Syn]) -> R<TyId> {
        let [_, t, names @ ..] = items else {
            return Err(FxError::at(s.span(), "`(restrict module-type name …)`"));
        };
        let t = self.parse_type_syn(t)?;
        let Ty::Module { abs, descs, vals } = self.arena.get(self.arena.resolve(t)).clone() else {
            return Err(FxError::at(s.span(), format!("`restrict` restricts a module's type, and this is a {}", self.show_ty(t))));
        };
        let mut kept = Vec::new();
        for n in names {
            // A name, or a type's spelt as `import` spells it, `(type t)`
            // (Heist's should-work note, entry 20).
            let typed = match n.list().as_deref() {
                Some([h, x]) if h.sym().is_some_and(|h| self.name(h) == "type") => x.sym(),
                _ => None,
            };
            let name = match (n.sym(), typed) {
                (Some(name), _) => name,
                (None, Some(name)) => name,
                (None, None) => return Err(FxError::at(n.span(), "`restrict` keeps names: `x`, or a type's `(type t)`")),
            };
            let has = |ps: &[(Sym, TyId)]| ps.iter().any(|(m, _)| *m == name);
            let a_type = abs.iter().any(|(m, _)| *m == name) || has(&descs);
            if typed.is_some() && !a_type {
                return Err(FxError::at(n.span(), format!("the module gives no type `{}`", self.name(name))));
            }
            if !(a_type || has(&vals)) {
                return Err(FxError::at(n.span(), format!("the module gives no `{}`", self.name(name))));
            }
            kept.push(name);
        }
        let descs: Vec<(Sym, TyId)> = descs.into_iter().filter(|(n, _)| kept.contains(n)).collect();
        let vals = self.vals_kept(&vals, &kept);
        let mut out = Vec::new();
        for (n, v) in abs {
            if kept.contains(&n) {
                out.push((n, v));
            } else if descs.iter().chain(&vals).any(|(_, t)| self.mentions_var(*t, v)) {
                let hidden = format!("§hidden:{}", self.name(n));
                out.push((self.interner.intern(&hidden), v));
            }
        }
        Ok(self.arena.ty(Ty::Module { abs: out, descs, vals }))
    }

    /// The values `vals` of a module type that `restrict` keeps: those
    /// named in `kept`, and, unnamed, `§hidden:x`, each left out that one
    /// kept names, or one so kept does (a dependent module type's,
    /// `Ty::MemberSel`), so that what is kept means what it meant: its types
    /// the same member's (`docs/research/dependent-moduleof.md`, §4.5). Each
    /// member named by its place among those kept.
    fn vals_kept(&mut self, vals: &[(Sym, TyId)], kept: &[Sym]) -> Vec<(Sym, TyId)> {
        let mut at: Vec<bool> = vals.iter().map(|(n, _)| kept.contains(n)).collect();
        let mut found = Vec::new();
        loop {
            found.clear();
            let mut seen = crate::ast::TySet::default();
            for (i, (_, t)) in vals.iter().enumerate() {
                if at[i] {
                    self.member_sels(*t, &mut seen, &mut found);
                }
            }
            let more: Vec<usize> = found.iter().map(|(k, _)| *k).filter(|k| !at[*k]).collect();
            if more.is_empty() {
                break;
            }
            more.into_iter().for_each(|k| at[k] = true);
        }
        let place: Vec<usize> = at.iter().scan(0, |n, a| {
            let p = *n;
            *n += usize::from(*a);
            Some(p)
        }).collect();
        let mut map = fixpt_hash::HashMap::default();
        for (k, n) in &found {
            map.insert((*k, *n), self.arena.ty(Ty::MemberSel(place[*k], vals[*k].0, *n)));
        }
        let mut out = Vec::new();
        for (i, (n, t)) in vals.iter().enumerate() {
            if !at[i] {
                continue;
            }
            let n = if kept.contains(n) { *n } else { self.interner.intern(&format!("§hidden:{}", self.name(*n))) };
            out.push((n, self.instantiate_members(*t, &map)));
        }
        out
    }

    /// The hidden global a load of `path` is (`parse_load`).
    pub(crate) fn load_name(&mut self, span: fixpt_read::Span, path: &str, input: bool) -> R<Sym> {
        let e = self.parse_load(span, path, input)?;
        match *self.arena.exp_at(e) {
            Exp::Var(n) | Exp::With { module: n, .. } => Ok(n),
            _ => unreachable!("a load is its hidden global"),
        }
    }

    /// The type of value `name` of module type `t`, if it gives one.
    fn module_val(&self, t: TyId, name: &str) -> Option<TyId> {
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Module { vals, .. } => vals.iter().find(|(n, _)| self.name(*n) == name).map(|(_, t)| *t),
            _ => None,
        }
    }

    /// What a value of type `t`, the file `path` loaded, makes given
    /// `args` (`load-moduleof`): a `poly` takes as many descriptions as it
    /// binds, as `proj` does; a procedure of no parameters is applied; a
    /// procedure's parameters take one argument each, a module's name
    /// where the types after it select from it, as a call does (M5), its
    /// types those of that module. Done when the arguments are, and no
    /// procedure of no parameters is left: a module's type, or refused.
    fn type_made(&mut self, mut t: TyId, mut args: &[Syn], span: fixpt_read::Span, path: &str) -> R<TyId> {
        loop {
            match self.arena.get(self.arena.resolve(t)).clone() {
                Ty::Poly { binders, body } if !args.is_empty() => {
                    let Some((now, rest)) = args.split_at_checked(binders.len()) else {
                        return Err(FxError::at(span, format!("`{path}` makes a `poly` of {} description(s), and {} are given", binders.len(), args.len())));
                    };
                    let mut map = fixpt_hash::HashMap::default();
                    for ((v, k), a) in binders.iter().zip(now) {
                        let d = self.parse_d(a)?;
                        let d = self.d_as_kind(d, *k);
                        if !self.d_fits(&d, *k) {
                            let word = self.kind_word(*k);
                            return Err(FxError::at(a.span(), format!("`{}` is bound as a {word}, and the description given is not one", self.name(self.arena.dvar_name(*v)))));
                        }
                        map.insert(*v, d);
                    }
                    t = self.subst(body, &map);
                    args = rest;
                }
                Ty::Subr { params, result, .. } if params.is_empty() => t = result,
                Ty::Subr { params, result, .. } if !args.is_empty() => {
                    let Some((now, rest)) = args.split_at_checked(params.len()) else {
                        return Err(FxError::at(span, format!("`{path}` makes a procedure of {} parameter(s), and {} are given", params.len(), args.len())));
                    };
                    let mut found = Vec::new();
                    self.param_sels(result, &mut Default::default(), &mut found);
                    let mut map = fixpt_hash::HashMap::default();
                    for (k, steps, x) in found {
                        let Some(m) = now[k].sym() else {
                            return Err(FxError::at(now[k].span(), format!("argument {} is a module the types `{path}` makes depend on: give it by name", k + 1)));
                        };
                        // A member's, by the path from the argument.
                        let m = self.path_named(m, &steps);
                        map.insert((k, steps, x), self.arena.ty(Ty::Select(m, x)));
                    }
                    t = self.instantiate_params(result, &map);
                    args = rest;
                }
                Ty::Module { .. } if args.is_empty() => return Ok(t),
                _ if args.is_empty() => {
                    return Err(FxError::at(span, format!("what `{path}` makes, given these, is a {}, not a module", self.show_ty(t))));
                }
                _ => return Err(FxError::at(span, format!("what `{path}` makes is a {}, given no more", self.show_ty(t)))),
            }
        }
    }

    /// Each `(load-moduleof "file" …)` and `(load-input-moduleof "file" …)`
    /// in form `s`, outside quotations, loaded as a load of the file is, in
    /// order: before the loads of its expressions, as the FX-26 parser
    /// takes them (`type-loaded`) and the driver reads them for it
    /// (`syn::load_modules_in`).
    pub(crate) fn type_loads(&mut self, s: &Syn) -> R<()> {
        let Some(items) = s.items() else { return Ok(()) };
        match s.head_sym().map(|h| self.name(h)) {
            Some("quote" | "quasiquote") => Ok(()),
            Some(loader @ ("load-moduleof" | "load-input-moduleof")) => {
                let input = loader == "load-input-moduleof";
                if let Some(V::Str(path)) = items.clone().nth(1).map(|p| p.view()) {
                    self.parse_load(s.span(), &path, input)?;
                }
                Ok(())
            }
            _ => items.into_iter().try_for_each(|x| self.type_loads(&x)),
        }
    }

    /// `(%loaded "key" "path")`: the module of the file `key` names (the
    /// path resolved, `input:` before it for a file of one expression,
    /// whose module's one item is `input`), wherever it is read; `path` as
    /// the load wrote it, for what is said of the file.
    fn parse_loaded(&mut self, span: fixpt_read::Span, key: &str, path: &str) -> R<ExpId> {
        let (input, file) = match key.strip_prefix("input:") {
            Some(f) => (true, f),
            None => (false, key),
        };
        // A file loading one that is being read: a cycle, as `parse_load`
        // refuses it.
        if let Some(i) = self.loading.iter().position(|(k, _)| k == key) {
            let chain: Vec<String> = self.loading[i..].iter().map(|(_, p)| format!("`{p}`")).chain([format!("`{path}`")]).collect();
            return Err(FxError::at(span, format!("a load cycle: {}", chain.join(" loads "))));
        }
        self.loading.push((key.to_string(), path.to_string()));
        let r = self.parse_load_kept(span, key, path, std::path::Path::new(file), input);
        self.loading.pop();
        r
    }

    /// The file at `at`, `path` as written, for its load (key `key`): read
    /// from its `.fasl`, if a driver reads them and it is fresh
    /// ([`fasl_load`](Self::fasl_load)); else read and parsed
    /// ([`parse_load_file`](Self::parse_load_file)). Either way kept for a
    /// `.fasl` of it (`shared_files`): its digest, stamp and loads.
    fn parse_load_kept(&mut self, span: fixpt_read::Span, key: &str, path: &str, at: &std::path::Path, input: bool) -> R<ExpId> {
        let text = match crate::built_in_module(path) {
            Some(t) => t.to_string(),
            None => crate::reads::read_file(at).map_err(|e| FxError::at(span, format!("cannot read `{path}`: {e}")))?,
        };
        let source = crate::fasl::digest(&text);
        let name = self.interner.intern(&format!("§shared:{key}"));
        // Its loads its own, read from source or from its `.fasl`: never the
        // file's that reads it (`TODO.md` §294), whose `.fasl` names a load's
        // loads by their routes (`fasl::route_name`).
        if self.fasls {
            self.reading_deps.push(Vec::new());
            let r = self.fasl_load(span, key, path, at, input, source);
            self.reading_deps.pop();
            if let Some(e) = r? {
                return Ok(e);
            }
        }
        self.reading_deps.push(Vec::new());
        let r = self.parse_load_file(span, path, at, input, text);
        let deps = self.reading_deps.pop().unwrap_or_default();
        let stamps: Vec<u64> = deps.iter().map(|(_, _, n)| self.shared_files.get(n).map_or(0, |f| f.stamp)).collect();
        let stamp = crate::fasl::stamp(source, &stamps);
        let file = crate::fasl::SharedFile { key: key.to_string(), path: at.to_path_buf(), input, source, stamp, deps, ty: None, exp: None, fasl: None };
        self.shared_files.insert(name, file);
        r
    }

    /// The file at `at`, `path` as written, its text `text`, parsed: its
    /// forms a module's items; or, `input`, its one form an expression, the
    /// one item, `input`, of the module made.
    fn parse_load_file(&mut self, span: fixpt_read::Span, path: &str, at: &std::path::Path, input: bool, text: String) -> R<ExpId> {
        use crate::heap_syn::{numbered, LOADS, MACRO_FILES};
        let file = numbered(LOADS, self.files_read as usize + 1, MACRO_FILES).map_err(|why| FxError::at(span, why))?;
        self.files_read += 1;
        self.load_sites.insert(file, (span, path.to_string(), text.as_str().into()));
        #[cfg(debug_assertions)]
        fixpt_read::note_source(file, path, text.as_str().into());
        let at_file = |e: FxError, c: &Self| c.in_loaded(e, file);
        let forms = match self.read_module_file_at(file, &text, Some((at, input))) {
            Ok(f) => f,
            Err(e) => return Err(at_file(e, self)),
        };
        let (depth, standard) = (self.dscope.len(), self.standard_dscope);
        let outer = self.hidden.replace(((0, 0), (standard, depth)));
        // Its own `load-module`s are from its directory.
        let outer_dir = std::mem::replace(&mut self.base_dir, at.parent().map(|d| d.to_path_buf()));
        let lives = self.lifetimes.len();
        if let Some(q) = forms.first().and_then(|f| old_qualified(f, &self.interner)) {
            return Err(at_file(FxError::at(q, OLD_QUALIFIED), self));
        }
        if let Some(first) = forms.first() {
            warn_unmarked(first, path, &text, &self.interner);
        }
        if crate::built_in_module(path).is_none() {
            warn_bare_labels(path, &text);
        }
        // Its items, each list a kernel's word heads that a binder around it
        // binds, or an item before it defines, an application, as a
        // program's (`TODO.md` §341, 1 and 2); a `load-input` file's one
        // expression too, the item `(define input e)` (Kayak's request,
        // 2026-12-21, `docs/requests/fixpt-load-input-kernel-shadow.md`).
        // What a module an item opens gives read from the items before it
        // (§341, 5).
        let headed = |c: &mut Self, items: &[Syn]| {
            let opens = items.iter().any(|f| crate::macros::opens_word_heads(f, &c.interner));
            let was = c.macros.items_given_begun(opens, c.base_dir.clone());
            let r = c.items_heads_written(items, &mut fixpt_hash::HashSet::default());
            c.macros.items_given_ended(was);
            r
        };
        // A file of module parameters' items walked as a module file's,
        // before the module they are made into (`modules_made`), whose
        // frame is the front end's.
        let made = if !input || forms.len() < 2 || module_parameters_of(&forms[0], &self.interner).is_none() {
            None
        } else {
            match headed(self, &forms[1..]) {
                Ok(items) => self.modules_made(&[&forms[..1], &items[..]].concat()).map(Ok),
                Err(e) => Some(Err(e)),
            }
        };
        let r = if input {
            let one = match (&forms[..], made) {
                (_, Some(made)) => made.map(|m| (m, true)),
                ([one], None) => Ok((one.clone(), false)),
                _ => Err(FxError::at(span, "a `load-input` file is one expression")),
            };
            one.and_then(|(one, walked)| {
                let at = one.span();
                let item = vec![Syn::named(span, "define", &mut self.interner), Syn::named(span, "input", &mut self.interner), one];
                let item = [Syn::lst(at, item)];
                let items = if walked { item.to_vec() } else { headed(self, &item)? };
                self.parse_module_in(&items).map(|items| (None, items))
            })
        } else {
            self.module_parameters(&forms).and_then(|(params, rest)| {
                let rest = headed(self, rest)?;
                Ok((params, self.parse_module_in(&rest)?))
            })
        };
        self.base_dir = outer_dir;
        self.dscope.truncate(depth);
        self.lifetimes.truncate(lives);
        self.hidden = outer;
        let (params, items) = r.map_err(|e| at_file(e, self))?;
        // At the whole file: no other expression is there.
        let whole = fixpt_read::Span::new(file, 0, text.chars().count() as u32);
        self.defined_twice(whole, &items).map_err(|e| at_file(e, self))?;
        let e = self.arena.exp(whole, Exp::Module(items));
        self.loaded.insert(e, (path.to_string(), text.clone(), file));
        // A file of parameters, `(module-parameters ((name kind) …))` first:
        // a `plambda` over them of a `lambda` of none making the module, so
        // that whoever loads it gives them, and each call makes one; both at
        // the `module-parameters` form.
        Ok(match params {
            None => e,
            // `(module-parameters ())`, a module of state made once by a
            // `lambda` of none: no `plambda` of none around it (Heist's).
            Some(binders) if binders.is_empty() => self.arena.exp(forms[0].span(), Exp::Lambda { params: Vec::new(), body: e }),
            Some(binders) => {
                let p = forms[0].span();
                let made = self.arena.exp(p, Exp::Lambda { params: Vec::new(), body: e });
                self.arena.exp(p, Exp::PLambda { binders, body: made })
            }
        })
    }

    /// A file of module parameters' one expression (Heist's, 2026-10-28):
    /// `(module-parameters ((name kind) … (m T) …))` first, `m` a module of
    /// type `T`, then the module's items, is
    ///
    /// ```text
    /// (plambda ((name kind) …) (lambda ((m T) …) (module (hide (include m) …) item …)))
    /// ```
    ///
    /// each module's values the items', hidden; no `plambda` with no kinds.
    /// None if the file has no module parameters.
    pub(crate) fn modules_made(&mut self, forms: &[Syn]) -> Option<Syn> {
        let (first, rest) = forms.split_first()?;
        let binders = module_parameters_of(first, &self.interner)?;
        let (kinds, modules): (Vec<Syn>, Vec<Syn>) = binders.iter().cloned().partition(|b| binder_is_kind(b, &self.interner));
        if modules.is_empty() {
            return None;
        }
        let at = first.span();
        let sym = |c: &mut Self, s: &str| Syn::named(at, s, &mut c.interner);
        // Each included but those marked `#:qualified`: with no mark, as
        // `#:unqualified`, for now (`warn_unmarked`). Each a `lambda`'s
        // parameter, `(m T)`, its mark dropped (one not a mark kept, so that
        // the parameter is refused).
        let included: Vec<&Syn> = modules.iter().filter(|b| binder_included(b, &self.interner)).collect();
        let includes: Vec<Syn> = included
            .into_iter()
            .map(|b| {
                let listed = b.list();
                let m = listed.as_deref().expect("a binder")[0].clone();
                Syn::lst(m.span(), vec![sym(self, "include"), m])
            })
            .collect();
        let modules: Vec<Syn> = modules
            .iter()
            .map(|b| {
                let parts = b.list().as_deref().expect("a binder").to_vec();
                let marked = matches!(&parts[..], [_, _, q] if binder_mark(q, &self.interner).is_some());
                if marked { Syn::lst(b.span(), parts[..2].to_vec()) } else { b.clone() }
            })
            .collect();
        let hide = Syn::lst(at, std::iter::once(sym(self, "hide")).chain(includes).collect());
        let module = Syn::lst(at, [sym(self, "module"), hide].into_iter().chain(rest.iter().cloned()).collect());
        let lambda = Syn::lst(at, vec![sym(self, "lambda"), Syn::lst(at, modules), module]);
        Some(match kinds.is_empty() {
            true => lambda,
            false => Syn::lst(at, vec![sym(self, "plambda"), Syn::lst(at, kinds), lambda]),
        })
    }

    /// A module's file's parameters, if its first form is
    /// `(module-parameters ((name kind) …))`, bound for the rest of it as a
    /// `plambda`'s are; and its other forms.
    fn module_parameters<'f>(&mut self, forms: &'f [Syn]) -> R<(Option<Vec<(DVar, Kind)>>, &'f [Syn])> {
        let Some((first, rest)) = forms.split_first() else { return Ok((None, forms)) };
        let listed = first.list();
        let Some(items) = listed.as_deref() else { return Ok((None, forms)) };
        if !items.first().and_then(|h| h.sym()).is_some_and(|h| self.name(h) == "module-parameters") {
            return Ok((None, forms));
        }
        let [_, binders] = items else {
            return Err(FxError::at(first.span(), "`(module-parameters ((name kind) …))`"));
        };
        let lives = self.lifetimes.len();
        let binders = self.parse_binders(binders)?;
        for (v, k) in &binders {
            if matches!(k, Kind::Region | Kind::Place) {
                self.arena.set_outer(*v, self.lifetimes[..lives].to_vec());
                self.lifetimes.push(*v);
            }
        }
        Ok((Some(binders), rest))
    }

    /// An error in a module's file, said at the `load-module` that reads it,
    /// with where in the file; and so on out, a file loaded by a file loaded
    /// saying each on the way (`TODO.md` §73), whether or not the files
    /// between are being read or checked now (a load is made once, at the
    /// program's top).
    pub(crate) fn in_loaded(&self, mut e: FxError, file: fixpt_read::FileId) -> FxError {
        if e.span.file != file {
            return e;
        }
        while let Some((at, path, text)) = self.load_sites.get(&e.span.file) {
            e = Self::said_in(e, *at, path, text);
        }
        e
    }

    /// Error `e`, in the file of `path` and `text`, said where `span`
    /// starts (the load's start: all the FX-26 parser keeps of it).
    fn said_in(e: FxError, span: fixpt_read::Span, path: &str, text: &str) -> FxError {
        let (line, col) = crate::chars::line_col(text, e.span.start as usize);
        FxError::at(fixpt_read::Span::new(span.file, span.start, span.start), format!("in `{path}`, {line}:{col}: {}", e.message))
    }

    /// A `module`'s items, in order, each seeing those before it:
    /// `(define-generative t T)`, `(define-type d T)`, `(define x e)`,
    /// `(define x T e)` and `(define-rec (f T e) …)`.
    fn parse_module(&mut self, span: fixpt_read::Span, forms: &[Syn]) -> R<ExpId> {
        // Its `define-datatype`s expanded, as a program's and a module
        // file's are (`expand_datatype`).
        let mut expanded = Vec::new();
        for f in forms {
            self.expand_datatype(f.clone(), true, &mut expanded)?;
        }
        let forms = &expanded[..];
        let depth = self.dscope.len();
        let r = self.parse_module_in(forms);
        self.dscope.truncate(depth);
        let items = r?;
        self.defined_twice(span, &items)?;
        Ok(self.arena.exp(span, Exp::Module(items)))
    }

    /// A module that defines a name twice is refused: it has no type
    /// (`moduleof` refuses a name twice), and which of the two a use got
    /// would depend on the path that ran it (one the first, another the
    /// last). Twice as a description, or twice as a value: a value may have
    /// a type's name. A generative type's conversions, `up-t` and `down-t`,
    /// count as values. As the FX-26 checker's `k-defined-twice`.
    fn defined_twice(&self, span: fixpt_read::Span, items: &[ModItem]) -> R<()> {
        let (mut types, mut values): (Vec<Sym>, Vec<Sym>) = (Vec::new(), Vec::new());
        for item in items {
            let (ts, vs): (Vec<Sym>, Vec<Sym>) = match item {
                ModItem::Abs { name, up, down, .. } => (vec![*name], vec![*up, *down]),
                ModItem::Desc { name, .. } => (vec![*name], vec![]),
                ModItem::Val { name, .. } => (vec![], vec![*name]),
                ModItem::Rec(bs) => (vec![], bs.iter().map(|(n, _, _)| *n).collect()),
            };
            let twice = ts.iter().find(|n| types.contains(n)).or_else(|| vs.iter().find(|n| values.contains(n)));
            if let Some(n) = twice {
                return Err(FxError::at(span, format!("`{}` is defined twice in this module", self.name(*n))));
            }
            types.extend(ts);
            values.extend(vs);
        }
        Ok(())
    }

    /// A module's items. Its type abbreviations are declared ahead, as a
    /// program's are (`declare_ahead`): each defined once, by name, in
    /// scope before any is read, so that they may name each other, and
    /// themselves, in any order; each checked grounded once all are.
    /// A module file's items, each list a kernel's word heads that a
    /// binder around it binds, or an item before it defines, an
    /// application (`Macros::kernel_heads_written`, `TODO.md` §341, 2): its
    /// items a top level of their own, as a program's (`top_syn`). A
    /// `hide`'s items the module's, in order; `defined` the words defined.
    fn items_heads_written(&mut self, items: &[Syn], defined: &mut fixpt_hash::HashSet<Sym>) -> R<Vec<Syn>> {
        let mut out = Vec::new();
        for f in items {
            let listed = f.list();
            if let Some([h, inner @ ..]) = listed.as_deref()
                && h.sym().is_some_and(|h| self.name(h) == "hide")
            {
                let mut all = vec![h.clone()];
                all.extend(self.items_heads_written(inner, defined)?);
                out.push(Syn::lst(f.span(), all));
                continue;
            }
            let mut interner = std::mem::take(&mut self.interner);
            let mut seen = crate::macros::words_written(f, &interner).0;
            seen.extend(crate::macros::bound_standards_written(f, &interner));
            let here: fixpt_hash::HashSet<Sym> = seen.into_iter().filter(|w| defined.contains(w)).collect();
            let outer = std::mem::replace(&mut self.macros.withs.top_words, here);
            let r = self.macros.items_shaped(&mut interner, |m, i| m.kernel_heads_written(f, i));
            self.macros.withs.top_words = outer;
            self.interner = interner;
            let f = r?;
            defined.extend(self.defined_names_syn(&f).into_iter().filter(|n| crate::macros::spelt(self.name(*n))));
            out.push(f);
        }
        Ok(out)
    }

    fn parse_module_in(&mut self, forms: &[Syn]) -> R<Vec<ModItem>> {
        // What its `include`s give, as the expander found, in scope outside
        // its own types (declared ahead, below) and inside what is outside
        // it: `(with §include …)`'s, as its values are (`with_includes`).
        let includes = forms.iter().any(|f| self.includes_in(f));
        let frame = self.includes_relied(forms).map(|r| {
            self.arena.withs.frames.push((r, Vec::new()));
            let f = self.arena.withs.frames.len() - 1;
            let (mark, inc) = (self.interner.intern("§with"), self.interner.intern("§include"));
            self.dscope.push((mark, DScope::With(inc, Some(f))));
            self.with_depth += 1;
            f
        });
        if includes {
            self.arena.withs.include_frames.push(frame);
        }
        let r = self.parse_module_in_scope(forms);
        if includes {
            self.arena.withs.include_frames.pop();
        }
        if let Some(f) = frame {
            self.with_depth -= 1;
            self.arena.withs.frames.truncate(f);
        }
        r
    }

    /// What a module's `include`s, `forms`' (in `hide`s too), give, as the
    /// expander found (`#:relied`), together; none if one of them has no
    /// record.
    fn includes_relied(&self, forms: &[Syn]) -> Option<crate::ast::Relied> {
        let mut all = crate::ast::Relied { vals: Vec::new(), descs: Vec::new() };
        let mut any = false;
        let mut work: Vec<Syn> = forms.to_vec();
        while let Some(f) = work.pop() {
            let items = f.list().unwrap_or_default();
            match self.head(&items) {
                Some("hide") => work.extend(items[1..].iter().copied()),
                Some("include") => {
                    let (Some(Some(r)), _) = self.written_shape(&items[2..]).ok()? else { return None };
                    all.vals.extend(r.vals);
                    all.descs.extend(r.descs);
                    any = true;
                }
                _ => {}
            }
        }
        any.then_some(all)
    }

    /// Definition `init`, of signature `ty`: its `poly`s' binders in scope in
    /// it, as at a program's top level (`Checker::bind_signature`).
    fn parse_signed(&mut self, ty: TyId, init: &Syn) -> R<ExpId> {
        let depth = self.dscope.len();
        self.bind_signature(ty);
        let e = self.parse_exp_syn(init);
        self.dscope.truncate(depth);
        e
    }

    fn parse_module_in_scope(&mut self, forms: &[Syn]) -> R<Vec<ModItem>> {
        let outer = (std::mem::take(&mut self.ahead), std::mem::take(&mut self.ahead_filled));
        let mut names: Vec<Sym> = Vec::new();
        let mut twice: Vec<Sym> = Vec::new();
        // A `hide`'s items are the module's, its types declared ahead too, as
        // the FX-26 checker has them (`k-module-type-names`).
        let mut items_all: Vec<Syn> = Vec::new();
        let mut work: Vec<Syn> = forms.iter().rev().cloned().collect();
        while let Some(f) = work.pop() {
            let listed = f.list();
            match listed.as_deref() {
                Some([h, inner @ ..]) if h.sym().is_some_and(|h| self.name(h) == "hide") => work.extend(inner.iter().rev().cloned()),
                _ => items_all.push(f),
            }
        }
        for f in &items_all {
            let listed = f.list();
            let items = listed.as_deref().unwrap_or(&[]);
            if let [h, n, d] = items
                && h.sym().is_some_and(|h| self.name(h) == "define-type")
                && let Some(n) = n.sym()
                && self.head(d.list().as_deref().unwrap_or(&[])) != Some("dlambda")
            {
                if names.contains(&n) { twice.push(n) } else { names.push(n) }
            }
        }
        for n in names.into_iter().filter(|n| !twice.contains(n)) {
            let slot = self.arena.ty(Ty::Link(None));
            self.dscope.push((n, DScope::Rec(slot)));
            self.ahead.push((n, slot));
        }
        let r = self.parse_module_items(forms).and_then(|out| {
            for (slot, span) in std::mem::take(&mut self.ahead_filled) {
                self.grounded(slot, span)?;
                self.note_closed(slot);
            }
            Ok(out)
        });
        (self.ahead, self.ahead_filled) = outer;
        r
    }

    fn parse_module_items(&mut self, forms: &[Syn]) -> R<Vec<ModItem>> {
        let outer_runs = std::mem::replace(&mut self.run_items, 0);
        let r = self.parse_module_items_counted(forms);
        self.run_items = outer_runs;
        r
    }

    fn parse_module_items_counted(&mut self, forms: &[Syn]) -> R<Vec<ModItem>> {
        let mut out = Vec::new();
        // Each `(include m)`, and where each item's values are written (a
        // `define-rec`'s, each binding's), for `with_includes`.
        let (mut includes, mut spans): (Vec<(fixpt_read::Span, ExpId, bool)>, Vec<Vec<fixpt_read::Span>>) = (Vec::new(), Vec::new());
        // The forms to read, the first last, each hidden or not (`(hide
        // item …)`, `TODO.md` §69): the module's own borrowed, not copied
        // (`TODO.md` §126), and what a `hide` expands to owned.
        let work: Vec<(std::borrow::Cow<'_, Syn>, bool)> = forms.iter().rev().map(|f| (std::borrow::Cow::Borrowed(f), false)).collect();
        // A module with `include`s, in a `hide` or not: their types are in
        // scope in its items (`include_scope`).
        let includes_here = forms.iter().any(|f| self.includes_in(f));
        self.include_scope += usize::from(includes_here);
        let r = self.module_items_from(work, &mut out, &mut includes, &mut spans);
        self.include_scope -= usize::from(includes_here);
        r?;
        if !includes.is_empty() {
            self.with_includes(&mut out, &spans, includes);
        }
        Ok(out)
    }

    /// Whether form `f` is an `(include m)`, or a `hide` holding one.
    fn includes_in(&self, f: &Syn) -> bool {
        let listed = f.list();
        let items = listed.as_deref().unwrap_or(&[]);
        match self.head(items) {
            Some("include") => true,
            Some("hide") => items[1..].iter().any(|g| self.includes_in(g)),
            _ => false,
        }
    }

    /// `parse_module_items`' work: the forms of `work`, the first last, read
    /// into `out`, `includes` and `spans`.
    #[allow(clippy::type_complexity)]
    fn module_items_from(
        &mut self,
        mut work: Vec<(std::borrow::Cow<'_, Syn>, bool)>,
        out: &mut Vec<ModItem>,
        includes: &mut Vec<(fixpt_read::Span, ExpId, bool)>,
        spans: &mut Vec<Vec<fixpt_read::Span>>,
    ) -> R<()> {
        while let Some((f, hidden)) = work.pop() {
            let f: &Syn = &f;
            // A string: a comment, read past (in a `hide` too, and among a
            // module file's forms).
            if matches!(f.view(), V::Str(_)) {
                continue;
            }
            // A macro's name and the name what opens the module has it by,
            // which its shape reads (`Macros::module_syntax_written`).
            match self.head(&f.list().unwrap_or_default()) {
                Some("§module-syntax") => continue,
                Some("define-syntax" | "define-syntax-rec") => {
                    return Err(FxError::at(f.span(), "a `module`'s `define-syntax` that a macro's expansion makes: not yet, only in a `module` the program writes"));
                }
                _ => {}
            }
            // An expression: run for what it does as the module is made, in
            // order, as a hidden definition of its value (Heist's,
            // 2026-10-28; `parser.fx`'s `run-item`).
            if !is_item_form(f, &self.interner) {
                let n = self.run_items;
                self.run_items += 1;
                let sym = |c: &mut Self, s: &str| Syn::named(f.span(), s, &mut c.interner);
                let define = Syn::lst(f.span(), vec![sym(self, "define"), sym(self, &format!("§run-{n}")), f.clone()]);
                work.push((std::borrow::Cow::Owned(Syn::lst(f.span(), vec![sym(self, "hide"), define])), hidden));
                continue;
            }
            let parts = &self.items(f, "a module's definition")?[..];
            // `(hide item …)`: its items, their `define-datatype`s expanded,
            // each hidden.
            if self.head(&parts) == Some("hide") {
                let mut inner = Vec::new();
                for item in &parts[1..] {
                    self.expand_datatype(item.clone(), true, &mut inner)?;
                }
                work.extend(inner.into_iter().rev().map(|item| (std::borrow::Cow::Owned(item), true)));
                continue;
            }
            // Its files named in types, loaded first (`type_loads`).
            self.type_loads(f)?;
            let before = out.len();
            let name_of = |p: &Self, s: &Syn| s.sym().ok_or_else(|| FxError::at(s.span(), "a name")).map(|n| (n, p.name(n).to_string()));
            // `%keys-t` is what `#:identity-via-rep` gives its module's type
            // (`keys.rs`'s `KEYS_PREFIX`), saying how `t` compares: no item
            // defines it otherwise, or a module could say its abstract type
            // compares as something its representation is not.
            if let (Some("define-type" | "define-effect"), [_, n, t, ..]) = (self.head(&parts), &parts[..]) {
                let named = n.list().as_deref().and_then(|h| h.first().cloned()).unwrap_or_else(|| n.clone());
                if named.sym().is_some_and(|s| self.name(s).starts_with(crate::keys::KEYS_PREFIX)) {
                    return Err(FxError::at(t.span(), "a name `#:identity-via-rep` gives, `%keys-…`, is defined only by it"));
                }
            }
            match (self.head(&parts), &parts[..]) {
                (Some("define-generative"), [_, _, _, ..]) => {
                    let GenerativeParts { head, rep, seal, unseal, via_rep, show, invariant } = self.generative_parts(&parts, f.span())?;
                    if invariant.is_some() {
                        return Err(FxError::at(f.span(), MODULE_INVARIANT));
                    }
                    let (up, down) = (seal.sym().expect("a name"), unseal.sym().expect("a name"));
                    let made = self.abstract_head(f.span(), &head)?;
                    if let Some(s) = show {
                        if made.2 != Kind::Type {
                            return Err(FxError::at(rep.span(), SHOW_TYPE_ONLY));
                        }
                        self.arena.set_show(made.1, s);
                    }
                    let item = self.abstract_item(f.span(), made, &rep, (up, down), via_rep, false)?;
                    out.push(item);
                }
                // A group of datatypes (`crate::datatypes`): each an
                // abstract type, all in scope in every representation.
                (Some(crate::datatypes::GROUP), _) => {
                    let members = self.group_members(parts, f.span())?;
                    let made = members.iter().map(|m| self.abstract_head(f.span(), &m.head)).collect::<R<Vec<_>>>()?;
                    for (m, made) in members.iter().zip(made) {
                        let convs = (m.seal.expect("a module's is named"), m.unseal.expect("a module's is named"));
                        let item = self.abstract_item(f.span(), made, &m.rep, convs, false, true)?;
                        out.push(item);
                    }
                }
                // `(define-type (d (p k) …) T)`, a parameterised
                // description, is `(define-type d (dlambda ((p k) …) T))`:
                // what a `define-datatype` with parameters expands to, in a
                // `load-module`'s file too (PLAN.md Q13, O15). As the FX-26
                // parser's `parse-module-item`.
                (Some("define-type"), [_, head, t]) if head.list().as_deref().is_some_and(|h| h.len() > 1) => {
                    let listed = head.list();
                    let h = listed.as_deref().unwrap_or(&[]);
                    let (name, _) = name_of(self, &h[0])?;
                    let dlambda = Syn::named(head.span(), "dlambda", &mut self.interner);
                    let fun = Syn::lst(f.span(), vec![dlambda, Syn::lst(head.span(), h[1..].to_vec()), t.clone()]);
                    let ty = self.parse_fun(&fun, None)?;
                    self.dscope.push((name, DScope::Fun(ty)));
                    out.push(ModItem::Desc { name, ty });
                }
                (Some("define-type"), [_, n, t]) if self.head(t.list().as_deref().unwrap_or(&[])) == Some("dlambda") => {
                    let (name, _) = name_of(self, n)?;
                    let ty = self.parse_fun(t, None)?;
                    self.dscope.push((name, DScope::Fun(ty)));
                    out.push(ModItem::Desc { name, ty });
                }
                // As a program's: declared ahead, or a knot of its own.
                (Some("define-type"), [_, n, t]) => {
                    let (name, _) = name_of(self, n)?;
                    let ty = self.define_type(name, t, t.span())?;
                    out.push(ModItem::Desc { name, ty });
                }
                // `(define-effect e E)`: a transparent description of an
                // effect, as `define-type`'s of a type: `(desc e E)` in the
                // module's type, `(select m e)` outside.
                (Some("define-effect"), [_, n, e]) => {
                    let (name, _) = name_of(self, n)?;
                    let e = self.parse_effect(e)?;
                    self.dscope.push((name, DScope::Eff(e.clone())));
                    let ty = self.effect_desc(e);
                    out.push(ModItem::Desc { name, ty });
                }
                (Some("define"), [_, n, init]) => {
                    let (name, _) = name_of(self, n)?;
                    out.push(ModItem::Val { name, ty: None, init: self.parse_exp_syn(init)?, infer: false });
                }
                (Some(d @ ("define" | "define*")), [_, n, t, init]) => {
                    let infer = d == "define*";
                    let (name, _) = name_of(self, n)?;
                    self.arrow_star = self.written_arrow_star(t);
                    if infer && self.arrow_star {
                        self.arrow_star = false;
                        return Err(FxError::at(t.span(), "`define*` and `->*` each find what a procedure does: write one"));
                    }
                    let ty = self.parse_type_syn(t)?;
                    out.push(ModItem::Val { name, ty: Some(ty), init: self.parse_signed(ty, init)?, infer });
                }
                // `(include m)` (`TODO.md` §69): `m`'s values the module's own.
                (Some("include"), [_, _, ..]) if self.include_item(f) => {
                    includes.push((f.span(), self.parse_include_item(f)?, hidden));
                    continue;
                }
                (Some("define-rec"), [_, bs @ ..]) => {
                    let mut group = Vec::new();
                    spans.push(bs.iter().map(|b| b.span()).collect());
                    for b in bs {
                        let triple = self.items(b, "`(name type expression)`")?.to_vec();
                        let [n, t, init] = &triple[..] else {
                            return Err(FxError::at(b.span(), "`(define-rec (name type expression) …)`"));
                        };
                        let (name, _) = name_of(self, n)?;
                        self.arrow_star = self.written_arrow_star(t);
                        let ty = self.parse_type_syn(t)?;
                        group.push((name, ty, self.parse_signed(ty, init)?));
                    }
                    out.push(ModItem::Rec(group));
                }
                _ => {
                    return Err(FxError::at(
                        f.span(),
                        "a module holds `(define-generative t T)`, `(define-type d T)`, `(define-effect e E)`, `(define x [T] e)`, `(define* f T e)`, `(define-rec (f T e) …)`, `(include m)` and `(hide item …)`",
                    ));
                }
            }
            spans.resize(out.len(), vec![f.span()]);
            // Each name a hidden item defines, marked by a type of its own:
            // a type's `§hidden:name`, a value's `§hiddenv:name`, as a type
            // and a value may share a name; types, so that no compiler makes
            // a value of them. The checkers leave them out of the module's
            // type.
            if hidden {
                let mut names = Vec::new();
                for item in &out[before..] {
                    match item {
                        ModItem::Abs { name, up, down, .. } => names.extend([(*name, false), (*up, true), (*down, true)]),
                        ModItem::Desc { name, .. } => names.push((*name, false)),
                        ModItem::Val { name, .. } => names.push((*name, true)),
                        ModItem::Rec(bs) => names.extend(bs.iter().map(|(n, _, _)| (*n, true))),
                    }
                }
                for (n, value) in names {
                    let name = self.interner.intern(&format!("{}{}", if value { "§hiddenv:" } else { "§hidden:" }, self.name(n)));
                    out.push(ModItem::Desc { name, ty: self.unit });
                }
                spans.resize(out.len(), vec![f.span()]);
            }
        }
        Ok(())
    }

    /// A module's `(include m)`s (`TODO.md` §69): one hidden item first,
    /// `§include`, a module of hidden items `§include-0`, … that are the
    /// modules included, made before the module's own items and seeing
    /// none of them; each own item's value in a `(with §include …)` (a
    /// lambda's body, so that it stays a lambda), its place the item's, as
    /// the compilers find facts by place. The checkers make the module's
    /// type of its own values and those (`Checker::included`).
    fn with_includes(&mut self, out: &mut Vec<ModItem>, spans: &[Vec<fixpt_read::Span>], includes: Vec<(fixpt_read::Span, ExpId, bool)>) {
        let inc = self.interner.intern("§include");
        let first = includes[0].0;
        // A hidden one's, `§hinclude-k`: its values in scope, not in the
        // module's type.
        let included: Vec<ExpId> = includes.iter().map(|(_, m, _)| *m).collect();
        let bucket = includes
            .into_iter()
            .enumerate()
            .map(|(k, (_, m, hidden))| {
                let name = self.interner.intern(&format!("§{}include-{k}", if hidden { "h" } else { "" }));
                ModItem::Val { name, ty: None, init: m, infer: false }
            })
            .collect();
        let bucket = self.arena.exp(first, Exp::Module(bucket));
        let withs = self.arena.mark().exps();
        for (item, at) in out.iter_mut().zip(spans) {
            match item {
                ModItem::Val { init, .. } => *init = self.in_includes(*init, at[0], inc),
                ModItem::Rec(bs) => {
                    for (b, span) in bs.iter_mut().zip(at) {
                        b.2 = self.in_includes(b.2, *span, inc);
                    }
                }
                ModItem::Abs { .. } | ModItem::Desc { .. } => {}
            }
        }
        // What the expander relied on of the modules included, all of them:
        // each `(with §include …)` held to it (the values its items name),
        // and each module included to the descriptions read past them.
        if let Some(&Some(f)) = self.arena.withs.include_frames.last() {
            let (all, past) = self.arena.withs.frames[f].clone();
            for x in withs..self.arena.mark().exps() {
                if matches!(self.arena.exp_at(crate::ast::ExpId(x as u32)), Exp::With { module, .. } if *module == inc) {
                    self.arena.withs.opened.insert(crate::ast::ExpId(x as u32), Some(all.clone()));
                }
            }
            for m in &included {
                self.arena.withs.read_past.insert(*m, past.clone());
            }
        }
        out.insert(0, ModItem::Val { name: inc, ty: None, init: bucket, infer: false });
    }

    /// `x` in `(with inc …)` at `span`: a lambda's body, under any
    /// `plambda`, `the` or region lambda, so that it stays a lambda.
    fn in_includes(&mut self, x: ExpId, span: fixpt_read::Span, inc: Sym) -> ExpId {
        match self.arena.exp_at(x).clone() {
            Exp::Lambda { params, body } => {
                let body = self.arena.exp(span, Exp::With { module: inc, body });
                self.arena.replace_exp(x, Exp::Lambda { params, body });
                x
            }
            Exp::PLambda { binders, body } => {
                let body = self.in_includes(body, span, inc);
                self.arena.replace_exp(x, Exp::PLambda { binders, body });
                x
            }
            Exp::The { ty, exp } => {
                let exp = self.in_includes(exp, span, inc);
                self.arena.replace_exp(x, Exp::The { ty, exp });
                x
            }
            Exp::RLambda { region, lambda } => {
                let lambda = self.in_includes(lambda, span, inc);
                self.arena.replace_exp(x, Exp::RLambda { region, lambda });
                x
            }
            _ => self.arena.exp(span, Exp::With { module: inc, body: x }),
        }
    }

    /// A label or tag: a keyword, `#:name` (`docs/fx26.md`, "Keywords"), or
    /// the name bare, the same label; or a natural number, as a
    /// `define-datatype` numbers a variant's members.
    pub(crate) fn label(&mut self, s: &Syn) -> R<Sym> {
        if let V::Keyword(x) = s.view() {
            return Ok(x);
        }
        if let Some(x) = s.sym() {
            // A procedural macro's alias is its name: a label binds nothing.
            if let Some(base) = crate::macros::procedural::alias_base(self.name(x)) {
                let base = base.to_string();
                return Ok(self.interner.intern(&base));
            }
            return Ok(x);
        }
        match self.literal_int(s) {
            Some(n) if n >= 0 => Ok(self.interner.intern(&n.to_string())),
            _ => Err(FxError::at(s.span(), "a label is a keyword, a name or a natural number")),
        }
    }

    /// `(tagcase e (tag x body…) … [(else y body…)])`.
    fn parse_tagcase(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let Some((scrutinee, clauses)) = items.split_first() else {
            return Err(FxError::at(span, "`(tagcase expression (tag name body …) …)`"));
        };
        let scrutinee = self.parse_exp_syn(scrutinee)?;
        let mut arms: Vec<Arm> = Vec::new();
        let mut els = None;
        for (i, c) in clauses.iter().enumerate() {
            // An arm still to be written: an `else` whose body is the hole,
            // so that what it binds says which tags are left.
            if let Some(h) = self.holes
                && c.sym() == Some(h.exp)
            {
                let body = self.arena.exp(c.span(), Exp::Var(h.arm));
                els = Some((h.arm_var, body));
                break;
            }
            let parts = self.items(c, "a tagcase arm")?.to_vec();
            let [tag, bind, body @ ..] = &parts[..] else {
                return Err(FxError::at(c.span(), "a tagcase arm is `(tag name body …)`"));
            };
            if body.is_empty() {
                return Err(FxError::at(c.span(), "a tagcase arm needs a body"));
            }
            if tag.sym().map(|t| self.name(t)) == Some("else") {
                if i + 1 != clauses.len() {
                    return Err(FxError::at(c.span(), "`else` must be the last arm"));
                }
                let Some(y) = bind.sym() else {
                    return Err(FxError::at(bind.span(), "`else` binds one name"));
                };
                els = Some((y, self.parse_body(c.span(), body)?));
                continue;
            }
            let tag = self.label(tag)?;
            if arms.iter().any(|a| a.tag == tag) {
                return Err(FxError::at(c.span(), format!("`{}` has two arms", self.name(tag))));
            }
            let bind = match (bind.sym(), &bind.view()) {
                (Some(x), _) => ArmBind::Value(x),
                (None, V::Nil) => ArmBind::Fields(Vec::new()),
                _ => {
                    let names = &self.items(bind, "the names an arm binds")?[..];
                    let names = names
                        .iter()
                        .map(|n| n.sym().ok_or_else(|| FxError::at(n.span(), "a name")))
                        .collect::<R<Vec<_>>>()?;
                    ArmBind::Fields(names)
                }
            };
            let body = self.parse_body(c.span(), body)?;
            arms.push(Arm { tag, bind, body });
        }
        Ok(self.arena.exp(span, Exp::TagCase { scrutinee, arms, els }))
    }

    /// A bloblet form; see [`BlobletOp`].
    /// A `lambda`'s parameters and body, parsed.
    fn parse_lambda(&mut self, span: fixpt_read::Span, params: &Syn, body: &[Syn]) -> R<ExpId> {
        let params = match &params.view() {
            V::Nil => Vec::new(),
            _ => self
                .items(params, "parameters")?
                .to_vec()
                .iter()
                .map(|p| {
                    if self.holes.is_some_and(|h| p.sym() == Some(h.exp)) {
                        return Err(FxError::at(p.span(), "a parameter is `name` or `(name type)`"));
                    }
                    if let Some(name) = p.sym() {
                        return Ok((name, None));
                    }
                    let pair = self.items(p, "a parameter")?.to_vec();
                    let [name, ty] = &pair[..] else {
                        return Err(FxError::at(p.span(), "a parameter is `name` or `(name type)`"));
                    };
                    let name = name.sym().ok_or_else(|| FxError::at(name.span(), "a name"))?;
                    Ok((name, Some(self.parse_type_syn(ty)?)))
                })
                .collect::<R<Vec<_>>>()?,
        };
        let body = self.parse_body(span, body)?;
        Ok(self.arena.exp(span, Exp::Lambda { params, body }))
    }

    fn parse_bloblet(&mut self, span: fixpt_read::Span, name: &str, args: &[Syn]) -> R<ExpId> {
        let index = |p: &Self, s: &Syn| -> R<usize> {
            match p.literal_int(s) {
                Some(i) if i >= 0 => Ok(i as usize),
                _ => Err(FxError::at(s.span(), "a field index is a literal, non-negative integer")),
            }
        };
        let (op, rest): (BlobletOp, &[Syn]) = match (name, args) {
            ("make-bloblet", [_, ..]) => (BlobletOp::Make, args),
            ("rmake-bloblet", [_, _, ..]) => (BlobletOp::RMake, args),
            ("bloblet-ref", [b, i]) => (BlobletOp::Ref(index(self, i)?), std::slice::from_ref(b)),
            ("bloblet-set!", [b, i, v]) => {
                let i = index(self, i)?;
                let args = vec![self.parse_exp_syn(b)?, self.parse_exp_syn(v)?];
                return Ok(self.arena.exp(span, Exp::Bloblet { op: BlobletOp::Set(i), args }));
            }
            ("bloblet-freeze", [_]) => (BlobletOp::Freeze, args),
            ("bloblet-byte", [_, _]) => (BlobletOp::Byte, args),
            ("bloblet-set-byte!", [_, _, _]) => (BlobletOp::SetByte, args),
            ("bloblet-bytes", [_]) => (BlobletOp::Bytes, args),
            ("blobref-at", [_, _]) => (BlobletOp::RefAt, args),
            ("blobref+", [_, _]) => (BlobletOp::RefAdd, args),
            ("blobref-get", [_]) => (BlobletOp::RefGet, args),
            ("blobref-set!", [_, _]) => (BlobletOp::RefSet, args),
            ("blobref-index", [_, _]) => (BlobletOp::RefIndex, args),
            ("blobref-length", [_]) => (BlobletOp::RefLength, args),
            ("blobref-variant!", [_, _]) => (BlobletOp::RefVariant, args),
            _ => {
                let shape = match name {
                    "make-bloblet" => "(make-bloblet bytes field …)",
                    "rmake-bloblet" => "(rmake-bloblet region bytes field …)",
                    "bloblet-ref" => "(bloblet-ref bloblet index)",
                    "bloblet-set!" => "(bloblet-set! bloblet index value)",
                    "bloblet-freeze" => "(bloblet-freeze bloblet)",
                    "bloblet-byte" => "(bloblet-byte bloblet i)",
                    "bloblet-set-byte!" => "(bloblet-set-byte! bloblet i byte)",
                    "blobref-at" => "(blobref-at bloblet offset)",
                    "blobref+" => "(blobref+ blobref bytes)",
                    "blobref-get" => "(blobref-get blobref)",
                    "blobref-set!" => "(blobref-set! blobref value)",
                    "blobref-index" => "(blobref-index blobref i)",
                    "blobref-length" => "(blobref-length blobref)",
                    "blobref-variant!" => "(blobref-variant! blobref 'label)",
                    _ => "(bloblet-bytes bloblet)",
                };
                return Err(FxError::at(span, format!("`{shape}`")));
            }
        };
        let args = rest.iter().map(|a| self.parse_exp_syn(a)).collect::<R<Vec<_>>>()?;
        Ok(self.arena.exp(span, Exp::Bloblet { op, args }))
    }

    /// One or more expressions: an implicit `begin`.
    fn parse_body(&mut self, span: fixpt_read::Span, forms: &[Syn]) -> R<ExpId> {
        match forms {
            [] => Err(FxError::at(span, "an empty body")),
            [one] => self.parse_exp_syn(one),
            many => {
                let es = many.iter().map(|f| self.parse_exp_syn(f)).collect::<R<Vec<_>>>()?;
                Ok(self.arena.exp(span, Exp::Begin(es)))
            }
        }
    }
}

/// What a `case` tree's leaves give: the clause's index, for a second
/// search to choose its body by; or, a datum to a clause and an `else` of
/// one atom, the body itself, the `else` (its syntax) made at each leaf.
enum CaseLeaves<'a> {
    Index,
    Bodies(&'a [ExpId], &'a (fixpt_read::Span, Syn)),
}

/// The shapes `typecase` tests (`check::SHAPES`), each with its standard
/// predicate: those that have one.
impl Checker {
    /// What builds datum `x`, quoted (`depth` none) or quasiquoted at
    /// `depth` (TODO §51): atoms as themselves, symbols quoted, `()` as
    /// `nil`, lists as `cons`es, vectors from lists; a
    /// list or vector in `(the datum …)`. Under `quasiquote`, `(unquote e)`
    /// at depth 1 is `e`, and `(unquote-splicing e)` is `e` appended to
    /// what follows; nested `quasiquote`s count depth as R7RS does. The
    /// standard operations, through `#%fx`, so a program's own `cons` changes
    /// nothing; a bare `'()` is the plain `nil`, an empty list of any type. A
    /// datum is immutable and acyclic, so building it anew each time differs
    /// from Scheme's constant only in identity.
    pub(crate) fn quoted(&mut self, x: &Syn, depth: Option<u32>) -> Syn {
        let built = self.quoted_in(x, depth);
        match &x.view() {
            V::List { .. } | V::Vector(_) if self.unquoted(x, depth).is_none() => {
                let the = self.named(x.span(), "the");
                let datum = self.named(x.span(), "datum");
                Syn::lst(x.span(), vec![the, datum, built])
            }
            _ => built,
        }
    }

    /// `(quote x)`, `depth` none, or `(quasiquote x)`, `depth` 1, of
    /// `parse_exp`: what builds `x` (`quoted`).
    fn parse_quote_form(&mut self, span: fixpt_read::Span, items: &[Syn], depth: Option<u32>) -> R<ExpId> {
        match items {
            [_, x] if depth.is_none() && x.sym().is_some() => Ok(self.arena.exp(span, Exp::Symbol(x.sym().expect("a symbol")))),
            [_, x] => {
                let built = self.quoted(x, depth);
                self.parse_exp_syn(&built)
            }
            _ if depth.is_none() => Err(FxError::at(span, "`(quote datum)`")),
            _ => Err(FxError::at(span, "`(quasiquote datum)`")),
        }
    }

    /// `(§datum x)`: list or vector `x` as a constant (`parse_datum_form`).
    fn datum_node(&mut self, x: &Syn) -> Syn {
        let d = self.named(x.span(), "§datum");
        Syn::lst(x.span(), vec![d, x.clone()])
    }

    /// `(§datum x)`, which the quote rewrites make of a list or vector
    /// (`quoted_in`): one constant, made once and interned, not a `cons`
    /// at each pair, so that no phase recurses as deep as the list is long
    /// (TODO §229). Of the standard `(listof datum acyclic)` if `x` is a
    /// proper list, else of the standard `datum`, whatever the program
    /// binds those names to. As `datum-form` in `parser-forms.fx`.
    fn parse_datum_form(&mut self, span: fixpt_read::Span, items: &[Syn]) -> R<ExpId> {
        let usage = "`(§datum list-or-vector)`";
        let [_, x] = items else {
            return Err(FxError::at(span, usage));
        };
        let proper = match &x.view() {
            V::List { items, tail } if !items.is_empty() => tail.is_none(),
            V::Vector(_) => false,
            _ => return Err(FxError::at(x.span(), usage)),
        };
        Self::constant_atoms(x)?;
        let ty = if proper {
            let (l, d, a) = (self.named(span, "listof"), self.named(span, "datum"), self.named(span, "acyclic"));
            Syn::lst(span, vec![l, d, a])
        } else {
            self.named(span, "datum")
        };
        let outer = self.hidden.replace(((self.standard_len, self.env.len()), (self.standard_dscope, self.dscope.len())));
        let ty = self.parse_type_syn(&ty);
        self.hidden = outer;
        Ok(self.arena.exp(span, Exp::Quote { datum: crate::heap_syn::Form::new(*x), ty: ty? }))
    }

    /// Whether each number in constant `x` is one every compiler makes: an
    /// integer a fixnum, or a float; no ratio. As `constant-atoms` in
    /// `parser-exps.fx`.
    fn constant_atoms(x: &Syn) -> R<()> {
        match &x.view() {
            V::Number(fixpt_read::Num::Int(n)) if (FIXNUM_MIN..=FIXNUM_MAX).contains(n) => Ok(()),
            V::Number(fixpt_read::Num::Real(_)) => Ok(()),
            V::Number(_) => Err(FxError::at(x.span(), "an integer past a fixnum, or a ratio, cannot be quoted in a list or vector yet")),
            V::List { items, tail } => {
                items.iter().try_for_each(Self::constant_atoms)?;
                tail.as_ref().map_or(Ok(()), Self::constant_atoms)
            }
            V::Vector(items) => items.iter().try_for_each(Self::constant_atoms),
            _ => Ok(()),
        }
    }

    fn named(&mut self, span: fixpt_read::Span, name: &str) -> Syn {
        let s = self.interner.intern(name);
        Syn::symbol(span, s, &self.interner)
    }

    /// `(with #%fx name)`: the standard `name`, whatever a program binds it
    /// to.
    fn standard_named(&mut self, span: fixpt_read::Span, name: &str) -> Syn {
        let (with, fx, n) = (self.named(span, "with"), self.named(span, "#%fx"), self.named(span, name));
        Syn::lst(span, vec![with, fx, n])
    }

    fn call(&mut self, span: fixpt_read::Span, op: &str, mut args: Vec<Syn>) -> Syn {
        let mut items = vec![self.standard_named(span, op)];
        items.append(&mut args);
        Syn::lst(span, items)
    }

    /// `(form e)`, where `form` is `unquote` or `unquote-splicing`: `e`.
    fn unquote_of(&self, x: &Syn, form: &str) -> Option<Syn> {
        match &x.view() {
            V::List { items, tail: None } => match &items[..] {
                [h, e] if h.sym().is_some_and(|h| self.name(h) == form) => Some(*e),
                _ => None,
            },
            _ => None,
        }
    }

    /// `x`'s expression, if `x` is `(unquote e)` at depth 1.
    fn unquoted(&self, x: &Syn, depth: Option<u32>) -> Option<Syn> {
        if depth == Some(1) { self.unquote_of(x, "unquote") } else { None }
    }

    /// Whether no `unquote` or `unquote-splicing` at depth 1 is in `x`,
    /// quasiquoted at `depth`: then it is a constant.
    fn unquote_free(&self, x: &Syn, depth: Option<u32>) -> bool {
        if self.unquoted(x, depth).is_some() {
            return false;
        }
        match &x.view() {
            V::List { items, tail } => {
                let inner = self.quasi_inner(items, depth);
                items.iter().enumerate().all(|(i, item)| self.item_free(item, if i == 0 { depth } else { inner }))
                    && tail.as_ref().is_none_or(|t| self.unquote_free(t, depth))
            }
            V::Vector(items) => items.iter().all(|item| self.item_free(item, depth)),
            _ => true,
        }
    }

    /// Whether list item `x`, at `depth`, is neither spliced nor reached by
    /// an `unquote`.
    fn item_free(&self, x: &Syn, depth: Option<u32>) -> bool {
        !(depth == Some(1) && self.unquote_of(x, "unquote-splicing").is_some()) && self.unquote_free(x, depth)
    }

    /// The depth a list's items after its head are at: a nested
    /// `quasiquote` deepens; an `unquote` (or `unquote-splicing`) not at
    /// depth 1 shallows.
    fn quasi_inner(&self, items: &[Syn], depth: Option<u32>) -> Option<u32> {
        let head = items.first().and_then(|h| h.sym()).map(|h| self.name(h));
        match (depth, head) {
            (Some(d), Some("quasiquote")) if items.len() == 2 => Some(d + 1),
            (Some(d), Some("unquote" | "unquote-splicing")) if items.len() == 2 && d > 1 => Some(d - 1),
            _ => depth,
        }
    }

    fn quoted_in(&mut self, x: &Syn, depth: Option<u32>) -> Syn {
        let span = x.span();
        if let Some(e) = self.unquoted(x, depth) {
            return e.clone();
        }
        // A list or vector a quote makes, or no unquote of a quasiquote
        // reaches, is a constant (`§datum`).
        if matches!(&x.view(), V::List { items, .. } if !items.is_empty()) || matches!(x.view(), V::Vector(_)) {
            if depth.is_none() || self.unquote_free(x, depth) {
                return self.datum_node(x);
            }
        }
        match &x.view() {
            // A symbol whatever its name: `|#t|` a symbol, as `#t` a boolean
            // (`TODO.md` §371).
            V::Symbol(_) => {
                let q = self.named(span, "quote");
                Syn::lst(span, vec![q, x.clone()])
            }
            V::Nil => self.named(span, "nil"),
            V::Bool(_) | V::Unit | V::Number(_) | V::Char(_) | V::Str(_) | V::Keyword(_) | V::Utf8(_) | V::Bytevector(_) => x.clone(),
            V::List { items, tail } => {
                let inner = self.quasi_inner(items, depth);
                // Under a quasiquote, the items after the last that an
                // unquote reaches, with the tail, are a constant: one quote
                // (`k` the first of them), made once.
                let mut k = items.len();
                if depth.is_some() && tail.as_ref().is_none_or(|t| self.unquote_free(t, depth)) {
                    while k > 1 && self.item_free(&items[k - 1], inner) {
                        k -= 1;
                    }
                }
                // `nil` at the list, each `cons` from its item, a constant
                // suffix one `§datum` from its first item to the end.
                let mut acc = if k < items.len() {
                    let rest = Syn::of_list(fixpt_read::Span { start: items[k].span().start, ..span }, &items[k..], *tail);
                    self.datum_node(&rest)
                } else {
                    match tail {
                        Some(t) => self.quoted_in(t, depth),
                        None => self.standard_named(span, "nil"),
                    }
                };
                for (i, item) in items[..k].iter().enumerate().rev() {
                    let d = if i == 0 { depth } else { inner };
                    if d == Some(1)
                        && let Some(e) = self.unquote_of(item, "unquote-splicing")
                    {
                        let the = self.named(span, "the");
                        let ty = {
                            let (l, d, a) = (self.named(span, "listof"), self.named(span, "datum"), self.named(span, "acyclic"));
                            Syn::lst(span, vec![l, d, a])
                        };
                        let rest = Syn::lst(span, vec![the, ty, acc]);
                        acc = self.call(item.span(), "append", vec![e.clone(), rest]);
                        continue;
                    }
                    let q = self.quoted_in(item, d);
                    acc = self.call(item.span(), "cons", vec![q, acc]);
                }
                acc
            }
            V::Vector(items) => {
                let list = Syn::datum(span, V::List { items: items.clone(), tail: None });
                let l = self.quoted_in(&list, depth);
                self.call(span, "datum-list->vector", vec![l])
            }
        }
    }
}

const TYPECASE_SHAPES: &[(&str, &str)] = &[
    ("int", "int?"),
    ("char", "char?"),
    ("bool", "bool?"),
    ("nil", "null?"),
    ("pair", "pair?"),
    ("string", "string?"),
    ("symbol", "symbol?"),
    ("procedure", "procedure?"),
    ("bloblet", "array?"),
    ("f64", "f64?"),
    ("f32", "f32?"),
    ("box", "ref?"),
    ("sum", "sum?"),
    ("product", "product?"),
    ("vector", "vector?"),
    ("bytevector", "bytevector?"),
    ("keyword", "keyword?"),
    ("utf8", "utf8?"),
    ("unit", "unit?"),
];

fn typecase_predicate(shape: &str) -> Option<&'static str> {
    TYPECASE_SHAPES.iter().find(|(s, _)| *s == shape).map(|(_, p)| *p)
}

/// The binders of `(module-parameters (binder …))`, if `f` is one.
pub(crate) fn module_parameters_of(f: &Syn, interner: &fixpt_read::Interner) -> Option<Vec<Syn>> {
    match f.list().as_deref()? {
        [h, bs] if h.sym().is_some_and(|h| interner.name(h) == "module-parameters") => Some(bs.list().as_deref()?.to_vec()),
        _ => None,
    }
}

/// Whether binder `b` of a `module-parameters` binds a description, `(name
/// kind)` or `(r region p)`; else it is `(m T)`, `(m T #:qualified)` or `(m
/// T #:unqualified)`, a module parameter. A `(m T qualified)`, the mark's
/// spelling before keywords, is a module parameter too, which its
/// `lambda` then refuses (`modules_made`).
pub(crate) fn binder_is_kind(b: &Syn, interner: &fixpt_read::Interner) -> bool {
    match b.list().as_deref() {
        Some([_, k]) => is_kind_form(k, interner),
        Some([_, k, q]) => is_kind_form(k, interner) || (binder_mark(q, interner).is_none() && !q.sym().is_some_and(|q| interner.name(q) == "qualified")),
        _ => true,
    }
}

/// Why a `module-parameters` binder's old mark, the symbol `qualified`, is
/// refused (`old_qualified`; the parser written in FX-26 says it so too).
pub(crate) const OLD_QUALIFIED: &str = "a module parameter's mark is a keyword now: `#:qualified`, its names reached by `m::name`, `with` or `import`; or `#:unqualified`, its names the file's own, as a parameter with no mark's are for now";

/// Where the first binder of `module-parameters` form `first` marked as
/// before keywords, `(m T qualified)`, has its mark, if one is.
pub(crate) fn old_qualified(first: &Syn, interner: &fixpt_read::Interner) -> Option<fixpt_read::Span> {
    module_parameters_of(first, interner)?.iter().find_map(|b| match b.list().as_deref() {
        Some([_, _, q]) if q.sym().is_some_and(|s| interner.name(s) == "qualified") => Some(q.span()),
        _ => None,
    })
}

/// Each module parameter of `module-parameters` form `first`, of the file
/// `path` (as written) of text `text`, that has no mark, warned of, once a
/// thread each: it is included, as `#:unqualified` says, for now; a future
/// version will make a parameter with no mark qualified, which will likely
/// break the file (the user's, 2026-11-26).
fn warn_unmarked(first: &Syn, path: &str, text: &str, interner: &fixpt_read::Interner) {
    thread_local! {
        static SAID: std::cell::RefCell<fixpt_hash::HashSet<String>> = std::cell::RefCell::new(fixpt_hash::HashSet::default());
    }
    let Some(binders) = module_parameters_of(first, interner) else { return };
    for b in &binders {
        let listed = b.list();
        let Some([m, t]) = listed.as_deref() else { continue };
        if is_kind_form(t, interner) {
            continue;
        }
        let name = m.sym().map(|s| interner.name(s).to_string()).unwrap_or_default();
        let start = m.span().start as usize;
        let before: String = text.chars().take(start).collect();
        let line = before.matches('\n').count() + 1;
        let col = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
        let said = format!("in `{path}`, {line}:{col}: module parameter `{name}` has no mark, so its names are this file's own, as `#:unqualified` says: write `#:unqualified` to keep them so; a future version will make a parameter with no mark qualified, `#:qualified`, its names reached as `{name}::name`, which will likely break this file");
        if SAID.with(|s| s.borrow_mut().insert(said.clone())) {
            eprintln!("fixpt: warning: {said}");
        }
    }
}

/// Whether module parameter `b` (not a kind's binder) is included in its
/// file's items: with no mark, for now (`warn_unmarked`), or marked
/// `#:unqualified`. Every reader of a file's parameters asks this.
pub(crate) fn binder_included(b: &Syn, interner: &fixpt_read::Interner) -> bool {
    match b.list().as_deref() {
        Some([_, _]) => true,
        Some([_, _, q]) => binder_mark(q, interner) == Some(true),
        _ => false,
    }
}

/// The first sum label module file `path` (as written), of text `text`,
/// writes bare, and how many more, warned of once a thread each
/// (`crate::labels`).
fn warn_bare_labels(path: &str, text: &str) {
    thread_local! {
        static SAID: std::cell::RefCell<fixpt_hash::HashSet<String>> = std::cell::RefCell::new(fixpt_hash::HashSet::default());
    }
    let Some((at, label, more)) = crate::labels::bare_labels(text) else { return };
    let before: String = text.chars().take(at).collect();
    let line = before.matches('\n').count() + 1;
    let col = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
    let said = format!("in `{path}`, {line}:{col}: {}", crate::labels::bare_label_warning(&label, more));
    if SAID.with(|s| s.borrow_mut().insert(said.clone())) {
        eprintln!("fixpt: {said}");
    }
}

/// A module parameter's mark (the user's, 2026-11-26): `#:qualified`, not
/// included, its names reached by `with`, `m::name` or `import`, as a
/// parameter with no mark is; `#:unqualified`, included, each of its names
/// the file's own (hidden), as every parameter was before. `Some(true)` for
/// included; none if `q` is no mark.
fn binder_mark(q: &Syn, interner: &fixpt_read::Interner) -> Option<bool> {
    match q.view() {
        V::Keyword(w) if interner.name(w) == "qualified" => Some(false),
        V::Keyword(w) if interner.name(w) == "unqualified" => Some(true),
        _ => None,
    }
}

fn is_kind_form(k: &Syn, interner: &fixpt_read::Interner) -> bool {
    match k.list().as_deref() {
        Some([h, ..]) => h.sym().is_some_and(|h| interner.name(h) == "=>"),
        _ => k.sym().is_some_and(|k| {
            matches!(interner.name(k), "region" | "place" | "effect" | "type" | "data" | "sendable" | "flat" | "size" | "conv")
        }),
    }
}

/// Whether forms `forms` are a file of module parameters: its first form a
/// `module-parameters` with a module among its binders.
pub(crate) fn takes_modules(forms: &[Syn], interner: &fixpt_read::Interner) -> bool {
    forms
        .first()
        .and_then(|f| module_parameters_of(f, interner))
        .is_some_and(|bs| bs.iter().any(|b| !binder_is_kind(b, interner)))
}

/// Whether the file at `at`, `path` as written, is a file of module
/// parameters, read apart (as the driver reads it, `syn::supply_loaded_in`).
pub(crate) fn takes_modules_at(at: &std::path::Path, path: &str) -> bool {
    first_form_at(at, path, takes_modules)
}

/// Whether the file at `at`, `path` as written, takes parameters of any
/// kind: its first form a `module-parameters`, so that what it loads as is
/// no module, until applied (`binding-shapes.md`, step 4 (c)).
pub(crate) fn takes_parameters_at(at: &std::path::Path, path: &str) -> bool {
    first_form_at(at, path, |forms, interner| forms.first().and_then(|f| module_parameters_of(f, interner)).is_some())
}

/// `test` of the first form of the file at `at`, `path` as written, read
/// apart: false if it has none, or no `module-parameters` in it.
fn first_form_at(at: &std::path::Path, path: &str, test: impl Fn(&[Syn], &fixpt_read::Interner) -> bool) -> bool {
    let text = match crate::built_in_module(path) {
        Some(t) => t.to_string(),
        None => match crate::reads::read_file(at) {
            Ok(t) => t,
            Err(_) => return false,
        },
    };
    // Only a file that begins so: the rest is not read (it was, every
    // file loaded read whole for its first form: Heist's request,
    // 2026-10-29, combo's start 282 ms to 163 ms).
    if !text.contains("module-parameters") {
        return false;
    }
    crate::heap_syn::aside(|names| match crate::heap_syn::read_syn_first(&text, names) {
        Ok(Some(first)) => test(&[first], names),
        _ => false,
    })
}

/// Whether module item `f` is a form a module item may be, by its head
/// (the parsers refuse it if it is not well made); else a list is an
/// expression, run for what it does as the module is made. An atom is
/// refused as it was.
pub(crate) fn is_item_form(f: &Syn, interner: &fixpt_read::Interner) -> bool {
    match f.list().as_deref() {
        Some([]) | None => true,
        Some([h, ..]) => h.sym().is_some_and(|h| {
            matches!(
                interner.name(h),
                "define-generative" | "define-type" | "define-effect" | "define" | "define*" | "include" | "define-rec" | "hide" | "define-datatype" | "define-datatypes" | crate::datatypes::GROUP | "import"
            )
        }),
    }
}

#[cfg(test)]
mod takes_modules_tests {
    /// A maker is known by its first form, the rest not read (Heist's
    /// request, 2026-10-29): what follows it may be anything, even what does
    /// not read; a file that does not begin so is no maker, whatever it
    /// says later.
    #[test]
    fn a_maker_is_known_by_its_first_form_alone() {
        let dir = std::env::temp_dir().join(format!("fixpt-takes-modules-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let cases = [
            ("maker.fx", "(module-parameters ((z (load-moduleof \"z.fx\"))))\n(define v int 1)\n", true),
            ("maker-unread-after.fx", "(module-parameters ((z (load-moduleof \"z.fx\"))))\n(define v int (+ 1\n", true),
            ("kinds-only.fx", "(module-parameters ((r region)))\n(define v int 1)\n", false),
            ("later.fx", "(define v int 1)\n(module-parameters ((z (load-moduleof \"z.fx\"))))\n", false),
        ];
        for (name, text, maker) in cases {
            let at = dir.join(name);
            std::fs::write(&at, text).unwrap();
            assert_eq!(super::takes_modules_at(&at, name), maker, "{name}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// A `define-generative`'s parts (`Checker::generative_parts`).
pub(crate) struct GenerativeParts {
    pub head: Syn,
    pub rep: Syn,
    pub seal: Syn,
    pub unseal: Syn,
    /// `#:identity-via-rep` (`TODO.md` §324): its values compare, as a
    /// mapping's keys and by `eqv?`, as its representation's do, wherever
    /// the type is seen.
    pub via_rep: bool,
    /// The text it shows, `#:show "…"` (§359).
    pub show: Option<String>,
    /// `#:invariant (x p) #:witness e` (§362): `x`, `p`, which holds of
    /// what each of its values is made of, and `e`, of which it holds.
    pub invariant: Option<(Syn, Syn, Syn)>,
}

const INVARIANT_USAGE: &str = "an invariant is `#:invariant (x p) #:witness e`: `p` what holds of `x`, what a value is made of, and `e` one it holds of";
/// A specification calls globals only, so not a module's own (§362).
pub(crate) const MODULE_INVARIANT: &str = "a module's type has no `#:invariant` yet: only a program's own";
pub(crate) const FAMILY_INVARIANT: &str = "a type with parameters has no `#:invariant` yet";

/// What a `define-generative` naming no conversions is refused with
/// (`docs/research/generative-types.md` §7): how to name them as they were.
/// As the FX-26 parser's `generative-conversions` says it.
pub(crate) fn unnamed_conversions(name: &str) -> String {
    format!("a generative type names its conversions, `#:seal` and `#:unseal`: as they were, `(define-generative {name} … #:seal up-{name} #:unseal down-{name})`")
}

/// Where `#:show` is refused (`TODO.md` §359).
pub(crate) const SHOW_TYPE_ONLY: &str = "`#:show \"text\"` is given to a type: a `(t type …)` binder, an `(abs t type …)`, a `define-generative` of no parameters";
