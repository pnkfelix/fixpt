//! Bidirectional checking: what an expression is *expected* to be, used.
//!
//! [`synth`](Checker::synth) says what an expression is; [`check`](Checker::check)
//! is told what it should be, and uses that to fill in what the program left
//! out. Two things can be left out:
//!
//! * **A `lambda`'s parameter types**, when the `lambda` is checked against a
//!   subroutine type — the signature of a `define`, the parameter it is
//!   passed to, the handler position of a `prompt`.
//! * **A projection**, when a polymorphic value is applied or used where a
//!   known type is expected. Its binders are solved by matching: the
//!   parameter types against the arguments' types, and the result type
//!   against what is expected (Pierce & Turner's *local type inference*,
//!   specialised to FX's three kinds: a type binder by bounds from both
//!   sides, [`Bounds`]). A type binder must be solved, or it is
//!   an error to say so. An effect binder nothing constrains is `pure`. A
//!   region binder nothing constrains is a **fresh region**, one no other
//!   value is in: sound, since a region only partitions the store, and it is
//!   what makes `(car (cons 1 #t))` need no annotation.
//!
//! Everything inferred is what an explicit `proj` would have said, so the
//! rules of the kernel — masking included — apply unchanged afterwards.

use crate::ast::{Atom, Conv, D, DVar, Effect, Exp, ExpId, Kind, Region, Size, Ty, TyId};
use fixpt_read::Sym;
use crate::check::{Checker, CodeFact};
use crate::error::{FxError, R};
use fixpt_hash::{HashMap, HashSet};

/// An argument already synthesised: its type and effect.
type Synthesised = Option<(TyId, Effect)>;

/// What a call's union argument is taken apart by (rule 5): a variable, by
/// its name and binding; or the `i`th argument, at its place.
#[derive(Clone, Copy)]
enum Split {
    Var(Sym, usize),
    Arg(usize, ExpId),
}

/// What has been said of a type binder (`TODO.md` §66, Pierce and Turner's
/// local type inference): at least `lower`, what the arguments are, joined;
/// at most `upper`, what the context expects, met; and, where it stands
/// inside something mutable, so invariant, `exact`. Where the bounds meet,
/// or it is exact, it is known, and is used to tell the arguments still to
/// be checked what they are; until then it is the exact type, else the
/// lower bound, else the upper.
#[derive(Clone, Default)]
struct Bounds {
    lower: Option<TyId>,
    upper: Option<TyId>,
    exact: Option<TyId>,
}

/// The solution so far for a projection's binders.
struct Unknowns {
    kinds: Vec<(DVar, Kind)>,
    solved: HashMap<DVar, D>,
    bounds: HashMap<DVar, Bounds>,
    /// The region binders that are more than a pair's region written by no
    /// one (`not_only_data_regions`): not made `acyclic` if nothing solves
    /// them, but fresh (`default_regions`).
    keep_fresh: HashSet<DVar>,
}

impl Unknowns {
    fn new(kinds: Vec<(DVar, Kind)>) -> Unknowns {
        Unknowns { kinds, solved: HashMap::default(), bounds: HashMap::default(), keep_fresh: HashSet::default() }
    }

    fn is_unknown(&self, v: DVar) -> bool {
        self.kinds.iter().any(|(u, _)| *u == v)
    }

    /// Whether type binder `v` has bounds that have not yet met: neither
    /// fixed, nor at least and at most the same type. What it is so far is
    /// then no answer to tell an argument (`Checker::unsettled`).
    fn bounded(&self, v: DVar) -> Option<&Bounds> {
        self.bounds.get(&v).filter(|b| b.exact.is_none())
    }
}

/// What an argument that is a list, where a `nlist` is expected, is told
/// (`k-list-length-hint`).
const LIST_LENGTH_HINT: &str = "; a `listof` is no `nlist`, whose length is in its type: `list-length` measures a list";

impl Checker {
    /// The range of the fixed-width integer type `t` is, if it is one.
    pub(crate) fn fixed_expected(&self, t: TyId) -> Option<(i128, i128)> {
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Base(b) => crate::check::fixed_range(self.interner.name(*b)),
            _ => None,
        }
    }

    /// Literal `e`, of value `v`, checked against fixed-width `t`: in its
    /// range, or refused, the range said.
    pub(crate) fn literal_in_range(&self, e: ExpId, v: i128, t: TyId) -> R<()> {
        let (lo, hi) = self.fixed_expected(t).expect("a fixed-width type");
        if (lo..=hi).contains(&v) {
            return Ok(());
        }
        Err(FxError::at(self.arena.span_of(e), format!("{v} is not a {}: its range is {lo} to {hi}", self.show_ty(t))))
    }

    /// The integer literal `e` is, as the parsers write one: a fixnum; or,
    /// past one, arithmetic on fixnums by the standard `+`, `*` and `-`,
    /// every node spanning the literal (`Checker::big_literal`), which no
    /// arithmetic written out does.
    pub(crate) fn literal_value(&self, e: ExpId) -> Option<i128> {
        self.literal_value_in(e, self.arena.span_of(e))
    }

    fn literal_value_in(&self, e: ExpId, span: fixpt_read::Span) -> Option<i128> {
        if self.arena.span_of(e) != span {
            return None;
        }
        match self.arena.exp_at(e) {
            Exp::Int(k) => Some(*k as i128),
            Exp::App { fun, args } if args.len() == 2 && self.arena.span_of(*fun) == span => {
                let Exp::Var(f) = self.arena.exp_at(*fun) else { return None };
                if !self.is_standard(*f) {
                    return None;
                }
                let (a, b) = (self.literal_value_in(args[0], span)?, self.literal_value_in(args[1], span)?);
                match self.interner.name(*f) {
                    "+" => a.checked_add(b),
                    "*" => a.checked_mul(b),
                    "-" => a.checked_sub(b),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    // ----------------------------------------------------------- check mode

    /// Check `e` against `expected`, returning its effect; an error found,
    /// found in `e` unless in what is in it (`FxError::origin`).
    pub fn check(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        crate::debug_stack::enter("check", self.arena.span_of(e));
        // As `synth`: tagged by a plain `match`, the frame no larger.
        if self.holes.is_some()
            && let Err(err) = self.at_hole(e, Some(expected))
        {
            return Err(err.found_in(e));
        }
        let eff = match self.check_node(e, expected) {
            Ok(eff) => eff,
            Err(err) => return Err(err.found_in(e)),
        };
        let eff = match self.frozen(e, eff) {
            Ok(eff) => eff,
            Err(err) => return Err(err.found_in(e)),
        };
        if let Err(err) = self.tempest_kept(e, &eff) {
            return Err(err.found_in(e));
        }
        self.facts.effects.insert(e, eff.clone());
        if self.record_types {
            self.facts.types.insert(e, expected);
        }
        self.kill_paths(&eff);
        Ok(eff)
    }

    /// Whether `t` is `false`, or a union with it.
    /// `t`, under binders `from`, with each renamed to its fellow in `to`
    /// (of the same kinds): a `poly`'s body seen under another's binders.
    pub(crate) fn renamed(&mut self, t: TyId, from: &[(DVar, Kind)], to: &[(DVar, Kind)]) -> TyId {
        let map: HashMap<DVar, D> = from
            .iter()
            .zip(to)
            .map(|((vb, k), (va, _))| {
                let d = match k {
                    Kind::Region | Kind::Place => D::Region(Region::Var(*va)),
                    Kind::Effect => D::Effect(Effect::atom(Atom::Var(*va))),
                    Kind::Type | Kind::Data | Kind::Sendable | Kind::Flat => D::Type(self.arena.ty(Ty::Var(*va))),
                    Kind::Size => D::Size(Size::var(*va)),
                    Kind::Conv => D::Conv(crate::ast::Conv::Var(*va)),
                    Kind::Arrow(_) => D::Fun(self.arena.ty(Ty::Var(*va))),
                };
                (*vb, d)
            })
            .collect();
        self.subst(t, &map)
    }

    fn false_expected(&self, t: TyId) -> bool {
        let is = |c: &Self, t: TyId| matches!(c.arena.get(c.arena.resolve(t)), Ty::False);
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Union(ms) => ms.iter().any(|m| is(self, *m)),
            _ => is(self, t),
        }
    }

    fn check_node(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let expected_ty = self.arena.get(expected).clone();
        // Each large arm its own function, out of this one: every level of
        // nesting has this frame, which a debug build makes room in for
        // every local of every arm.
        match self.arena.exp_at(e).clone() {
            // `#f` where `false` is expected, or a union with it.
            Exp::Bool(false) if self.false_expected(expected) => Ok(Effect::pure()),
            // Against a `poly` type, anything but a `plambda` (or a `let`,
            // below, which passes the `poly` to its body) is checked with
            // the binders held abstract, as though it were wrapped in a
            // `plambda` binding them — so it must be pure, as a `plambda`
            // body must.
            _ if matches!(expected_ty, Ty::Poly { .. }) && !matches!(self.arena.exp_at(e), Exp::PLambda { .. } | Exp::Let { .. }) => self.check_node_against_poly(e, expected),
            // A `plambda` against a `poly` of the same binders: the body is
            // checked against the `poly`'s body, its binders renamed to the
            // `plambda`'s, so what the signature says reaches inside.
            Exp::PLambda { binders, .. }
                if matches!(&expected_ty, Ty::Poly { binders: bs, .. } if bs.len() == binders.len()
                    && bs.iter().zip(&binders).all(|((_, a), (_, b))| a == b)) =>
            {
                self.check_node_plambda(e, expected)
            }
            Exp::Lambda { .. } if matches!(expected_ty, Ty::AllOf(_)) => {
                let Ty::AllOf(members) = expected_ty else { unreachable!() };
                self.check_allof_lambda(e, &members)
            }
            Exp::Lambda { .. } if expected_ty.as_subr().is_some() => self.check_node_lambda(e, expected),
            Exp::Lambda { params, .. } if params.iter().any(|(_, t)| t.is_none()) => {
                Err(FxError::at(span, format!("a `lambda` cannot be a {}", self.show_ty(expected))))
            }
            Exp::RLambda { region, lambda } if expected_ty.as_subr().is_some() => {
                let (t, eff) = self.synth_rlambda(e, region, lambda, Some(expected))?;
                self.expect(e, t, expected)?;
                Ok(eff)
            }
            Exp::App { .. } => self.check_node_app(e, expected),
            Exp::Bloblet { op, args } => {
                let (t, eff) = self.synth_bloblet(e, op, &args, Some(expected))?;
                self.expect(e, t, expected)?;
                Ok(eff)
            }
            Exp::TagCase { scrutinee, arms, els } => Ok(self.synth_tagcase(e, scrutinee, &arms, &els, Some(expected))?.1),
            // A product checked against a product type of the same labels,
            // and a sum against a sum with its tag: the parts are checked
            // against theirs, so their lambdas and projections are inferred.
            Exp::Product(fields)
                if matches!(&expected_ty, Ty::Product(fs, _) if fs.len() == fields.len()
                    && fs.iter().zip(&fields).all(|((a, _), (b, _))| a == b)) =>
            {
                self.check_node_product(e, expected)
            }
            // A constructor's, inside its datatype: the sum it is.
            Exp::Sum(..) if matches!(&expected_ty, Ty::Named { which, .. } if self.transparent.contains(which)) => {
                let Ty::Named { which, args } = expected_ty else { unreachable!("matched") };
                let rep = self.unfold(which, &args);
                self.check(e, rep)
            }
            Exp::Sum(tag, _) if matches!(&expected_ty, Ty::Sum(vs, _) if vs.iter().any(|(l, _)| *l == tag)) => self.check_node_sum(e, expected),
            // A natural literal is a `nat`, and a `(nat k)`.
            Exp::Int(k) if k >= 0 && matches!(&expected_ty, Ty::Nat(s) if self.size_le(&Size::lit(k), s)) => Ok(Effect::pure()),
            // A literal in a fixed-width type's range is one; past it, an
            // error saying the range.
            Exp::Int(k) if self.fixed_expected(expected).is_some() => {
                self.literal_in_range(e, k as i128, expected)?;
                Ok(Effect::pure())
            }
            // `nil` is a `nlist` of no elements, or of some.
            Exp::Var(s)
                if self.interner.name(s) == "nil"
                    && self.is_standard(s)
                    && matches!(&expected_ty, Ty::NList { size, .. } if matches!(size, Size::Finite) || self.size_eq(size, &Size::lit(0))) =>
            {
                Ok(Effect::pure())
            }
            // A standard polymorphic value through `#%fx` (`(with #%fx
            // nil)`), instantiated as the plain name is (`TODO.md` §46).
            Exp::With { module, body } if self.fx_poly(module, body).is_some() => self.check_node_fx_poly(e, expected),
            // A procedure of the scheduler's, at the type its form gives
            // it (`library_type`).
            Exp::With { module, body } if self.library_type(module, body).is_some() => self.check_node_library(e, expected),
            // `(with m e)` checked as its body is, `m`'s values in scope:
            // so an `include`'s module item, `(with §include e)`, is checked
            // against the type the item declares (`TODO.md` §69).
            Exp::With { module, body } if !self.is_named_module(module) => Ok(self.with_as(e, module, body, Some(expected))?.1),
            Exp::Var(s) if self.lookup(s).is_some_and(|t| matches!(self.arena.get(t), Ty::Poly { .. })) => self.check_node_var(e, expected),
            Exp::If { .. } => self.check_node_if(e, expected),
            Exp::Begin(..) => self.check_node_begin(e, expected),
            // A `letrec`'s body, as a `let`'s, against what is expected.
            Exp::Letrec { bindings, body } => Ok(self.letrec(e, &bindings, body, Some(expected))?.1),
            Exp::Let { .. } => self.check_node_let(e, expected),
            _ => {
                let (t, eff) = self.synth(e)?;
                self.expect(e, t, expected)?;
                Ok(eff)
            }
        }
    }

    /// A `plambda` against a `poly` of the same binders, of `check_node`.
    fn check_node_plambda(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let (Exp::PLambda { binders, body }, Ty::Poly { binders: bs, body: want }) = (self.arena.exp_at(e).clone(), self.arena.get(expected).clone()) else {
            unreachable!("check_node: a plambda against a poly")
        };
        // Each binder showing as the one it is checked against does
        // (`#:show`, `TODO.md` §359), as `poly_sub` pairs them.
        if let Some((v, _)) = binders.iter().zip(&bs).map(|((v, _), (w, _))| (*v, *w)).find(|(v, w)| self.arena.show_of(*v) != self.arena.show_of(*w)) {
            let n = self.interner.name(self.arena.dvar_name(v));
            return Err(FxError::at(span, format!("`{n}` shows differently from the `poly` it is checked against: `#:show` is part of the type")));
        }
        let want = self.renamed(want, &bs, &binders);
        self.note_generalized(e, &binders, false);
        let eff = self.check(body, want)?;
        if !self.generalizable(body, &eff) {
            return Err(FxError::at(span, format!("a `plambda` body must be pure, and this one has {}", self.show_effect(&eff))));
        }
        Ok(eff)
    }

    /// A product against a product type of the same labels, of `check_node`.
    fn check_node_product(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let (Exp::Product(fields), Ty::Product(fs, _)) = (self.arena.exp_at(e).clone(), self.arena.get(expected).clone()) else {
            unreachable!("check_node: a product against a product")
        };
        let mut eff = Effect::pure();
        for ((_, x), (_, t)) in fields.iter().zip(&fs) {
            eff = eff.union(&self.check(*x, *t)?);
        }
        Ok(self.mask(e, &eff, expected))
    }

    /// A sum against a sum type with its tag, of `check_node`.
    fn check_node_sum(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let (Exp::Sum(tag, x), Ty::Sum(vs, _)) = (self.arena.exp_at(e).clone(), self.arena.get(expected).clone()) else {
            unreachable!("check_node: a sum against a sum")
        };
        let t = vs.iter().find(|(l, _)| *l == tag).expect("matched").1;
        let eff = self.check(x, t)?;
        Ok(self.mask(e, &eff, expected))
    }

    /// Any expression against a `poly`, of `check_node`.
    fn check_node_against_poly(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let expected_ty = self.arena.get(expected).clone();
        let Ty::Poly { binders, body } = expected_ty else { unreachable!() };
        let deeper = matches!(self.arena.get(self.arena.resolve(body)), Ty::Poly { .. });
        self.note_generalized(e, &binders, deeper);
        let eff = self.check(e, body)?;
        if !self.generalizable(e, &eff) {
            return Err(FxError::at(span, format!("a polymorphic value must be pure, and this has {}", self.show_effect(&eff))));
        }
        Ok(eff)
    }

    /// `Exp::Lambda`, of `check_node`.
    fn check_node_lambda(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let expected_ty = self.arena.get(expected).clone();
        let Exp::Lambda { params, .. } = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a Lambda") };
        let (_, want, result) = expected_ty.as_subr().expect("a subroutine");
        if want.len() != params.len() {
            return Err(FxError::at(span, format!("a subroutine of {} parameter(s) is expected, and this `lambda` has {}", want.len(), params.len())));
        }
        let spec = self.spec_of(expected);
        let (t, eff) = self.synth_lambda_as(e, Some(&want), Some(result), spec)?;
        self.expect(e, t, expected)?;
        Ok(eff)
    }

    /// `Exp::App`, of `check_node`.
    fn check_node_app(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let Exp::App { fun, args } = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a App") };
        let (t, eff) = self.synth_app(e, fun, &args, Some(expected))?;
        let t = self.pinned_type(e).unwrap_or(t);
        // A literal past a fixnum, as the parsers write one.
        match self.literal_value(e) {
            Some(v) if self.fixed_expected(expected).is_some() => self.literal_in_range(e, v, expected)?,
            _ => self.expect(e, t, expected)?,
        }
        self.checked_call = Some((e, t));
        Ok(eff)
    }

    /// A standard polymorphic value through `#%fx`, of `check_node`.
    fn check_node_fx_poly(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let Exp::With { module, body } = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a With") };
        let t = self.fx_poly(module, body).expect("matched");
        self.inst_for = Some(e);
        let inst = self.instantiate_against(t, expected, span)?;
        self.expect(e, inst, expected)?;
        self.plain_fx(e);
        Ok(Effect::pure())
    }

    /// A procedure of the scheduler's, at its form's type, of `check_node`.
    fn check_node_library(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let Exp::With { module, body } = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a With") };
        let t = self.library_type(module, body).expect("matched");
        self.inst_for = Some(e);
        let inst = if matches!(self.arena.get(t), Ty::Poly { .. }) { self.instantiate_against(t, expected, span)? } else { t };
        self.expect(e, inst, expected)?;
        self.with_as(e, module, body, None)?;
        Ok(Effect::pure())
    }

    /// `Exp::Var`, of `check_node`.
    fn check_node_var(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let Exp::Var(s) = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a Var") };
        let t = self.lookup(s).expect("bound");
        self.inst_for = Some(e);
        let inst = self.instantiate_against(t, expected, span)?;
        self.expect(e, inst, expected)?;
        Ok(self.naming_effect(s, t))
    }

    /// `Exp::If`, of `check_node`.
    fn check_node_if(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let Exp::If { test, then, els } = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a If") };
        let te = self.check(test, self.bool_ty())?;
        let certified = self.acyclic_test(test);
        self.certified.extend(certified);
        let lengths = self.length_test(test);
        self.certified_lengths.extend(lengths.clone());
        let nats = self.nat_test(test);
        self.certified_nats.extend(nats);
        let (yes, no) = self.test_facts(test);
        let (narrow_yes, narrow_no) = self.narrowings(test);
        let depth = self.size_facts.len();
        let narrowed = (self.narrowed.len(), self.path_narrowed.len());
        let dead = [self.dead_branch(e, 0, &narrow_yes), self.dead_branch(e, 1, &narrow_no)];
        self.size_facts.extend(yes);
        self.push_narrowings(narrow_yes);
        let ae = if dead[0] { Ok(Effect::pure()) } else { self.check(then, expected) };
        self.size_facts.truncate(depth);
        self.narrowed.truncate(narrowed.0);
        self.path_narrowed.truncate(narrowed.1);
        if certified.is_some() {
            self.certified.pop();
        }
        if lengths.is_some() {
            self.certified_lengths.pop();
        }
        if nats.is_some() {
            self.certified_nats.pop();
        }
        let ae = ae?;
        self.size_facts.extend(no);
        self.push_narrowings(narrow_no);
        let be = if dead[1] { Ok(Effect::pure()) } else { self.check(els, expected) };
        self.size_facts.truncate(depth);
        self.narrowed.truncate(narrowed.0);
        self.path_narrowed.truncate(narrowed.1);
        let be = be?;
        Ok(self.mask(e, &te.union(&ae).union(&be), expected))
    }

    /// `Exp::Begin`, of `check_node`.
    fn check_node_begin(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let Exp::Begin(items) = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a Begin") };
        let (last, init) = items.split_last().expect("a body is not empty");
        let mut eff = Effect::pure();
        for i in init {
            eff = eff.union(&self.synth(*i)?.1);
        }
        eff = eff.union(&self.check(*last, expected)?);
        Ok(self.mask(e, &eff, expected))
    }

    /// `Exp::Let`, of `check_node`.
    fn check_node_let(&mut self, e: ExpId, expected: TyId) -> R<Effect> {
        let span = self.arena.span_of(e);
        let expected_ty = self.arena.get(expected).clone();
        let Exp::Let { bindings, body } = self.arena.exp_at(e).clone() else { unreachable!("check_node: not a Let") };
        let mut eff = Effect::pure();
        let mut bound = Vec::new();
        // Where the bindings will be in `env`.
        let base = self.env.len();
        for (i, (n, init)) in bindings.iter().enumerate() {
            let (t, ie) = self.synth(*init)?;
            eff = eff.union(&ie);
            if self.is_lambda(*init) {
                self.known.insert((*n, base + i));
            }
            // A path to a module keeps the path's types (`module_path_type`).
            bound.push((*n, t, self.module_path_type(*init)));
        }
        let depth = self.env.len();
        let named = self.skolems.len();
        for ((n, t, kept), (_, init)) in bound.into_iter().zip(bindings.iter()) {
            if let Some((k, at)) = kept {
                let k = self.kept_here(k, at);
                self.env.push((n, k));
                continue;
            }
            let opened_from = self.skolems.len();
            let opened = self.name_nat(n, t);
            if self.record_types && opened != t {
                let vars = self.skolems[opened_from..].to_vec();
                self.facts.let_opened.insert(*init, (opened, vars));
            }
            self.env.push((n, opened));
        }
        let r = self.check(body, expected);
        self.truncate_env(depth);
        self.skolems.truncate(named);
        let eff = self.mask(e, &eff.union(&r?), expected);
        // A `let` whose value is polymorphic (a `plambda` under it,
        // say) must be pure, as a `plambda` body must.
        if matches!(expected_ty, Ty::Poly { .. }) && !self.generalizable(e, &eff) {
            return Err(FxError::at(span, format!("a polymorphic value must be pure, and this has {}", self.show_effect(&eff))));
        }
        Ok(eff)
    }


    /// `lambda` `e` checked against each of `members`, an `allof`'s
    /// (`docs/research/logical-types.md` §8.5): a `tagcase` arm a member's
    /// type rules out is skipped while it is checked against that one, and
    /// is an error only if every member skips it (rule 2); the facts the
    /// compilers read must be found alike under every member, since the
    /// body is compiled once (rule 3); each expression's effect is what it
    /// is under any member, so the greatest of them is kept.
    fn check_allof_lambda(&mut self, e: ExpId, members: &[TyId]) -> R<Effect> {
        let saved = self.facts.code_saved();
        let effects_before = self.facts.effects.clone();
        let mut effects: HashMap<ExpId, Effect> = HashMap::default();
        // Each member's code facts, and where it checked nothing.
        let mut found: Vec<(HashMap<(ExpId, u8), CodeFact>, fixpt_hash::HashSet<ExpId>)> = Vec::new();
        let mut eff = Effect::pure();
        self.dead_arms.push(crate::check::DeadArms { members: members.len(), ..Default::default() });
        // Each lambda's signature, from here in, at each member, for the
        // verifier (`lambda_variants`). One a member skipped has the last
        // member's that checked it, again: harmless.
        let mut variants: Vec<(ExpId, crate::check::LambdaSig, std::rc::Rc<crate::check::MemberFacts>)> = Vec::new();
        let whole = crate::ids::subtrees(self, &[e]);
        let mut checked = || -> R<()> {
            for (at, m) in members.iter().enumerate() {
                self.facts.code_put_back(&saved);
                let dead = self.dead_arms.last_mut().expect("pushed");
                dead.now.clear();
                dead.at = at;
                eff = self.check(e, *m)?;
                let skipped = std::mem::take(&mut self.dead_arms.last_mut().expect("pushed").now);
                let skipped = crate::ids::subtrees(self, &skipped);
                if self.record_types {
                    let here = |x: &ExpId| whole.contains(x);
                    let member = std::rc::Rc::new(crate::check::MemberFacts {
                        types: self.facts.types.iter().filter(|(x, _)| here(x)).map(|(x, t)| (*x, *t)).collect(),
                        insts: self.facts.insts.iter().filter(|(x, _)| here(x)).map(|(x, i)| (*x, i.clone())).collect(),
                        value_insts: self.facts.value_insts.iter().filter(|(x, _)| here(x)).map(|(x, i)| (*x, i.clone())).collect(),
                        proj_args: self.facts.proj_args.iter().filter(|(x, _)| here(x)).map(|(x, i)| (*x, i.clone())).collect(),
                    });
                    for (l, sig) in &self.facts.lambdas {
                        if here(l) {
                            variants.push((*l, sig.clone(), member.clone()));
                        }
                    }
                }
                found.push((self.facts.code_facts(), skipped));
                for (x, xe) in &self.facts.effects {
                    if effects_before.get(x).is_none_or(|b| b.0 != xe.0) {
                        let joined = effects.get(x).map_or_else(|| xe.clone(), |j| j.union(xe));
                        effects.insert(*x, joined);
                    }
                }
            }
            Ok(())
        };
        let r = checked();
        let dead = self.dead_arms.pop().expect("pushed");
        r?;
        if let Some((_, err)) = dead.counts.into_values().filter(|(n, _)| *n == members.len()).min_by_key(|(_, err)| (err.span.start, err.span.end)) {
            return Err(err);
        }
        // Two members' facts compared where both checked.
        for j in 1..found.len() {
            for i in 0..j {
                let ((fi, si), (fj, sj)) = (&found[i], &found[j]);
                let both = |k: &(ExpId, u8)| !si.contains(&k.0) && !sj.contains(&k.0);
                // What an `equal?` runs as aside: each member's kept, the
                // call `equal?` where they differ (`NodeFacts::note_equal`).
                let compared = |k: &(ExpId, u8)| k.1 != crate::check::EQUAL_AS_KIND;
                let differs = fi.keys().chain(fj.keys()).any(|k| both(k) && compared(k) && fi.get(k) != fj.get(k));
                if differs {
                    return Err(FxError::at(
                        self.arena.span_of(e),
                        format!(
                            "one body cannot be each member of this `allof`: checked as a {} and as a {}, it would be compiled differently",
                            self.show_ty(members[i]),
                            self.show_ty(members[j])
                        ),
                    ));
                }
            }
        }
        // What every member found, together.
        self.facts.code_put_back(&saved);
        for (facts, _) in found {
            for (k, fact) in facts {
                self.facts.code_insert(k, fact);
            }
        }
        self.facts.effects.extend(effects);
        for (l, sig, member) in variants {
            self.facts.lambda_variants.entry(l).or_default().push((sig, member));
        }
        Ok(eff)
    }

    /// A call of `fun`, of type `ft`, an `allof` of `members` (`docs/research/logical-types.md`
    /// §8.5, rule 4): each argument synthesized once, and every member
    /// whose parameters take them fits; the call's result is the meet of
    /// theirs, its latent effect the least of theirs if one is, else the
    /// first's (any one member's typing is sound alone).
    #[allow(clippy::too_many_arguments)]
    fn synth_allof_call(
        &mut self,
        e: ExpId,
        fun: ExpId,
        args: &[ExpId],
        ft: TyId,
        members: &[TyId],
        fe: Effect,
        mut done: Vec<Synthesised>,
    ) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        // The callee's own group, judged member by member: its name is the
        // operator here, so the `spin` naming it says is the call's, below.
        let own = self.callee_binding(fun).filter(|b| self.recursive.contains(b)).and_then(|b| self.member_spins.get(&b).cloned());
        let mut effect = fe;
        if own.is_some() {
            effect.0.remove(&Atom::Spin);
        }
        // Each argument synthesized once; but a `lambda` with a parameter of
        // no type, which has no type of its own: it fits a member whose
        // parameter is a procedure of its arity, and is checked once the
        // members are known, below.
        let mut tys: Vec<Option<TyId>> = Vec::new();
        for (i, a) in args.iter().enumerate() {
            if done[i].is_none() && self.untyped_lambda(*a).is_some() {
                tys.push(None);
                continue;
            }
            let (t, eff) = match done[i].take() {
                Some(x) => x,
                None => self.synth(*a).map_err(|err| self.as_argument(err, *a, i))?,
            };
            effect = effect.union(&eff);
            tys.push(Some(t));
        }
        let mut fits: Vec<(TyId, Effect, TyId, Conv)> = Vec::new();
        let mut fit_at = Vec::new();
        // Each argument, whether a member it fits takes it only as converted
        // (its procedure to another convention) or reshaped (a module).
        let mut adapted = vec![false; args.len()];
        for (k, m) in members.iter().enumerate() {
            let Ty::Subr { conv, effect: latent, params, result, .. } = self.arena.get(*m).clone() else { continue };
            if params.len() != tys.len() {
                continue;
            }
            let mut by = vec![false; args.len()];
            let mut all = true;
            for (i, (t, p)) in tys.iter().zip(&params).enumerate() {
                let ok = match t {
                    Some(t) if self.subtype(*t, *p) => true,
                    Some(t) if self.conversion(*t, *p).is_some() || self.reshape(*t, *p).is_some() => {
                        by[i] = true;
                        true
                    }
                    Some(_) => false,
                    None => self.untyped_lambda(args[i]).is_some_and(|n| self.procedure_arity(*p) == Some(n)),
                };
                if !ok {
                    all = false;
                    break;
                }
            }
            if all {
                fits.push((*m, latent, result, conv));
                fit_at.push(k);
                adapted.iter_mut().zip(by).for_each(|(a, b)| *a |= b);
            }
        }
        let Some(&(m0, ref latent0, result0, conv)) = fits.first() else {
            let shown: Vec<String> = tys
                .iter()
                .map(|t| match t {
                    Some(t) => format!("a {}", self.show_ty(*t)),
                    None => "a `lambda` with a parameter of no type".to_string(),
                })
                .collect();
            return Err(FxError::at(span, format!("this call fits no member of a {}: its arguments are {}", self.show_ty(ft), shown.join(", "))));
        };
        self.note_call_conv(fun, conv, tys.len());
        // An argument converted or reshaped for a member is one value made
        // once: so only where every member it fits takes the same there.
        for (i, t) in tys.iter().enumerate() {
            let (Some(t), true) = (t, adapted[i]) else { continue };
            let ps: Vec<TyId> = fits.iter().filter_map(|(m, ..)| self.arena.get(*m).as_subr().map(|(_, ps, _)| ps[i])).collect();
            if let Some(p) = ps.iter().find(|p| !self.same_ty(ps[0], **p, &mut Vec::new())) {
                return Err(FxError::at(
                    self.arena.span_of(args[i]),
                    format!(
                        "argument {} is a {}, made a {} for one member this call fits and a {} for another: one value cannot be both",
                        i + 1,
                        self.show_ty(*t),
                        self.show_ty(ps[0]),
                        self.show_ty(*p)
                    ),
                ));
            }
            self.expect(args[i], *t, ps[0])?;
        }
        // Each `lambda` with a parameter of no type, checked against what the
        // members it fits take there: their `allof` where they differ.
        for (i, t) in tys.iter().enumerate() {
            if t.is_some() {
                continue;
            }
            let ps: Vec<TyId> = fits.iter().filter_map(|(m, ..)| self.arena.get(*m).as_subr().map(|(_, ps, _)| ps[i])).collect();
            let want = if ps.iter().all(|p| self.same_ty(ps[0], *p, &mut Vec::new())) {
                ps[0]
            } else {
                let mut flat = Vec::new();
                for p in &ps {
                    match self.arena.get(self.arena.resolve(*p)).clone() {
                        Ty::AllOf(ms) => flat.extend(ms),
                        _ => flat.push(self.arena.resolve(*p)),
                    }
                }
                self.allof_of(&flat, self.arena.span_of(args[i]))?
            };
            let eff = self.check(args[i], want).map_err(|err| self.as_argument(err, args[i], i))?;
            effect = effect.union(&eff);
        }
        // Where any member it fits allocates, but not frozen data.
        let mut fresh: Vec<Region> = Vec::new();
        for (_, l, _, _) in &fits {
            for a in &l.0 {
                if let Atom::Alloc(r) = a {
                    if !matches!(r, Region::Frozen(..)) && !fresh.contains(r) {
                        fresh.push(*r);
                    }
                }
            }
        }
        let mut result = result0;
        for &(m, _, r, _) in &fits[1..] {
            result = match self.meet(result, r, &fresh) {
                Ok(met) => met,
                Err(kept) => {
                    let why = if kept {
                        ", whose results are procedures that may keep what the call allocates: one value would be both"
                    } else {
                        ", whose results have no meet"
                    };
                    return Err(FxError::at(span, format!("this call fits a {} and a {}{why}", self.show_ty(m0), self.show_ty(m))));
                }
            };
        }
        let latent = fits.iter().map(|(_, l, _, _)| l).find(|l| fits.iter().all(|(_, o, _, _)| l.within(o))).unwrap_or(latent0).clone();
        let mut effect = effect.union(&latent);
        // A call of its own recursive group: `spin` if a member it fits may
        // not end (`termination_by_member`).
        let spins = match own {
            Some(m) => fit_at.iter().any(|k| m.get(*k).copied().unwrap_or(true)),
            None => self.may_spin(fun, ft, args),
        };
        if spins {
            effect.0.insert(Atom::Spin);
        }
        let effect = self.mask(e, &effect, result);
        Ok((result, effect))
    }

    /// Of `e`, a `lambda` with a parameter of no type, as written (not one
    /// under `the` or a projection): its arity.
    pub(crate) fn untyped_lambda(&self, e: ExpId) -> Option<usize> {
        match self.arena.exp_at(e) {
            Exp::Lambda { params, .. } if params.iter().any(|(_, t)| t.is_none()) => Some(params.len()),
            _ => None,
        }
    }

    /// The arity of a procedure of type `t`, a `subr` or an `allof` of them.
    pub(crate) fn procedure_arity(&self, t: TyId) -> Option<usize> {
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Subr { params, .. } => Some(params.len()),
            Ty::AllOf(ms) => self.procedure_arity(ms[0]),
            _ => None,
        }
    }

    /// `got ≤ want`, or an error at `e` saying so.
    pub(crate) fn expect(&mut self, e: ExpId, got: TyId, want: TyId) -> R<()> {
        if self.subtype(got, want) {
            return Ok(());
        }
        if let Some((c, n, held)) = self.conversion(got, want) {
            self.convert_at(e, c, n, held);
            return Ok(());
        }
        if let Some((at, chosen)) = self.reshape(got, want) {
            if self.record_types {
                self.facts.reshape_chosen.insert(e, chosen);
            }
            // Made already of another's values (`extend`): the two at once.
            // Checked again (a call's arguments are, as its operator is
            // instantiated and then called), onto what it was made of then.
            let base = match self.facts.reshape_bases.get(&e) {
                Some(base) => base.clone(),
                None => self.facts.reshaped.get(&e).cloned(),
            };
            self.facts.reshape_bases.insert(e, base.clone());
            let at = match base {
                Some(inner) => at.iter().map(|i| inner[*i]).collect(),
                None => at.into_iter().map(crate::check::Pick::Value).collect(),
            };
            self.facts.reshaped.insert(e, at);
            return Ok(());
        }
        // Where only what a place that can be written holds keeps it out,
        // said (`TODO.md` §361).
        let loosened = self.loosened(got, want);
        let (texts, hint) = self.show_apart(|c| {
            let note = loosened.map(|l| c.loosened_note(&l)).unwrap_or_default();
            vec![c.show_ty(want), c.show_ty(got), c.effect_delta(got, want) + &note]
        });
        Err(FxError::at(self.arena.span_of(e), format!("a {} is expected here, and this is a {}{}{hint}", texts[0], texts[1], texts[2])))
    }

    /// The convention `want` asks of `got`, where a procedure differs from
    /// what is expected only in its convention, so that a conversion makes
    /// it one (`docs/research/native-conventions.md`); its arity; and
    /// whether it is of the other state (`Conv::Held`, `TODO.md` §352). A
    /// convention binder is of the program's own state, so none is made of
    /// a procedure of the other: a binder solved by one is solved to
    /// `native` (`unify_conv`), and one already bound refuses it.
    fn conversion(&mut self, got: TyId, want: TyId) -> Option<(Conv, usize, bool)> {
        let (g, w) = (self.arena.resolve(got), self.arena.resolve(want));
        let (Ty::Subr { conv: from, effect, params, result, spec }, Ty::Subr { conv: to, .. }) = (self.arena.get(g).clone(), self.arena.get(w).clone()) else {
            return None;
        };
        if from == to || (from == Conv::Held && matches!(to, Conv::Var(_))) {
            return None;
        }
        let n = params.len();
        let t = self.arena.ty(Ty::Subr { conv: to, effect, params, result, spec });
        self.subtype(t, want).then_some((to, n, from == Conv::Held))
    }

    /// A conversion of `e`'s procedure, of `arity` arguments, to `to`, from
    /// the other state if `held`. From the program's own state to `fx` or
    /// to a convention binder it does nothing at run time; to `cellular`
    /// or `native` it is `%fx26-convert`, which gives the value if it is
    /// already one of those, and otherwise an adapter: a procedure of the
    /// convention asked for that calls it. Into or out of the other state,
    /// always an adapter (`NodeFacts::conversion_code`).
    pub(crate) fn convert_at(&mut self, e: ExpId, to: Conv, arity: usize, held: bool) {
        self.facts.converted.insert(e, (to, arity, held));
    }

    /// A call whose operator is `fun`, of `arity` arguments, in its
    /// callee's convention `conv`, noted so for the compilers
    /// (`NodeFacts::call_conv`). A procedure of the other state is called
    /// through an adapter, made of it as the call is (a conversion to
    /// `native` at the operator, every compiler making the operator's
    /// value as any expression's): the program's code is of its own state
    /// (`TODO.md` §352).
    pub(crate) fn note_call_conv(&mut self, fun: ExpId, conv: Conv, arity: usize) {
        if conv == Conv::Held {
            self.convert_at(fun, Conv::Native, arity, true);
            self.facts.call_convs.insert(fun, Conv::Native);
        } else {
            self.facts.call_convs.insert(fun, conv);
        }
    }

    // --------------------------------------------------------------- lambda

    /// A `lambda`'s type. `hint` supplies the types of parameters the
    /// program left out; without it, every parameter must have one.
    pub(crate) fn synth_lambda(&mut self, e: ExpId, hint: Option<&[TyId]>) -> R<(TyId, Effect)> {
        self.synth_lambda_as(e, hint, None, None)
    }

    /// The same, with the body checked against `result` when it is known;
    /// with `spec`, the procedure's type has that specification, which the
    /// cells' verifier proves of the body (`docs/research/typed-cellular-code.md`,
    /// §8), not checking.
    pub(crate) fn synth_lambda_as(&mut self, e: ExpId, hint: Option<&[TyId]>, result: Option<TyId>, spec: Option<std::rc::Rc<crate::ast::Spec>>) -> R<(TyId, Effect)> {
        let Exp::Lambda { params, body } = self.arena.exp_at(e).clone() else { unreachable!() };
        let mut typed = Vec::new();
        for (i, (n, t)) in params.iter().enumerate() {
            match (t, hint.and_then(|h| h.get(i))) {
                (Some(t), _) => typed.push((*n, *t)),
                (None, Some(h)) => typed.push((*n, *h)),
                (None, None) => {
                    return Err(FxError::at(
                        self.arena.span_of(e),
                        format!(
                            "the type of parameter `{}` cannot be known here: write `({} type)`, or check the `lambda` against a type",
                            self.interner.name(*n),
                            self.interner.name(*n)
                        ),
                    ));
                }
            }
        }
        // Bound in order: a parameter's type may name a module in scope, or
        // an earlier parameter (`(select m t)`), a dependent procedure
        // (`first-class-modules.md`, M5). What it names of an earlier one is,
        // in the procedure's type, `(select $k t)`; a type told it (`hint`,
        // `result`) says it so, and is given the earlier parameter's.
        let span = self.arena.span_of(e);
        let names: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
        let depth = self.env.len();
        // Each parameter as bound in the body: `name_nat`'s opening of it.
        let mut inside: Vec<(TyId, Vec<DVar>)> = Vec::new();
        let named = self.skolems.len();
        let (mut given, mut back): (HashMap<crate::check::ParamKey, TyId>, HashMap<DVar, D>) = (HashMap::default(), HashMap::default());
        // Each module parameter's anchor, whose paths' abstract types are
        // its members', `(select (with $k m) t)` (`params_paths_back`).
        let mut anchors: Vec<(usize, DVar)> = Vec::new();
        for (j, (n, t)) in typed.iter_mut().enumerate() {
            let resolved = match self.resolve_selects_outside(*t, &names[j..], span) {
                Ok(r) => r,
                Err(err) => {
                    self.truncate_env(depth);
                    self.skolems.truncate(named);
                    return Err(err);
                }
            };
            let resolved = self.instantiate_params(resolved, &given);
            let opened_from = self.skolems.len();
            let bound = self.name_nat(*n, resolved);
            inside.push((bound, self.skolems[opened_from..].to_vec()));
            self.env.push((*n, bound));
            self.params_paths_back(&anchors, &mut given, &mut back);
            *t = if back.is_empty() { resolved } else { self.subst(resolved, &back) };
            if let Ty::Module { abs, .. } = self.arena.get(self.arena.resolve(bound)).clone() {
                for (a, w) in abs {
                    given.insert((j, Vec::new(), a), self.arena.ty(Ty::Var(w)));
                    back.insert(w, D::Type(self.arena.ty(Ty::ParamSel(j, Vec::new(), a))));
                }
            }
            if let Some(a) = self.module_anchors.get(&bound) {
                anchors.push((j, a.anchor));
            }
        }
        self.params_paths_back(&anchors, &mut given, &mut back);
        let result = result.map(|r| self.instantiate_params(r, &given));
        // The body's effect is masked *with the parameters in scope*: they
        // are free in the body, so what reaches them stays.
        // A closure may run later, after any write: no path's fact holds in
        // its body (`Checker::path_fact`).
        self.closure_depth += 1;
        let r = match result {
            Some(want) => self.check(body, want).map(|eff| (want, self.mask(body, &eff, want))),
            None => self.synth(body).map(|(t, eff)| (t, self.mask(body, &eff, t))),
        };
        self.closure_depth -= 1;
        self.truncate_env(depth);
        let span = self.arena.span_of(e);
        // What the result says of a parameter's types, it says as the
        // procedure's type does: a path's from it too, read in the body.
        self.params_paths_back(&anchors, &mut given, &mut back);
        let r = r.map(|(t, latent)| (if back.is_empty() { t } else { self.subst(t, &back) }, latent));
        let r = r.and_then(|(t, latent)| Ok((self.forget_nats(named, t, span)?, latent)));
        self.skolems.truncate(named);
        let (result, latent) = r?;
        // What a test proves of its arguments the checker trusts at a branch
        // on it (`Checker::narrowings`), and does not prove of a body.
        if let Some(spec) = &spec {
            let (then, els) = (crate::specs::latent_facts(&spec.ensures, true), crate::specs::latent_facts(&spec.ensures, false));
            if !then.is_empty() || !els.is_empty() {
                let side = |c: &Self, which: &str, ps: &[crate::ast::Prop]| format!("({which}{})", ps.iter().map(|p| format!(" {}", c.show_prop(p))).collect::<String>());
                let says = format!("{} {}", side(self, "then", &then), side(self, "else", &els));
                return Err(FxError::at(self.arena.span_of(body), format!("what a test proves, {says}, a `lambda` is not checked to prove")));
            }
        }
        if self.record_types {
            // Its free variables as bound where it is, found once its body
            // is checked: a name a `with` in it binds is not free
            // (`NodeFacts::with_vals`).
            let frees = self.free_vars(e).into_iter().filter_map(|s| Some((s, self.lookup(s)?))).collect();
            let sig = crate::check::LambdaSig { params: typed.clone(), frees, result, effect: latent.clone(), inside, spec: spec.clone() };
            self.facts.lambdas.insert(body, sig);
        }
        let t = self.arena.ty(Ty::Subr { conv: self.conv_default, effect: latent, params: typed.iter().map(|(_, t)| *t).collect(), result, spec });
        Ok((t, Effect::pure()))
    }

    fn unannotated_lambda(&self, e: ExpId) -> bool {
        matches!(self.arena.exp_at(e), Exp::Lambda { params, .. } if params.iter().any(|(_, t)| t.is_none()))
    }

    /// An argument that is better told what it is than asked: a `lambda`
    /// missing parameter types, or a thunk, whose body may need to know the
    /// result it must produce.
    fn needs_telling(&self, e: ExpId) -> bool {
        self.unannotated_lambda(e)
            || matches!(self.arena.exp_at(e), Exp::Lambda { params, .. } if params.is_empty())
            || matches!(self.arena.exp_at(e), Exp::Materialize { ty: None, .. })
    }

    // ----------------------------------------------------------- application

    /// An application, with the operator instantiated first if it is
    /// polymorphic. `expected` is the type the application should have, when
    /// that is known; it helps solve the operator's binders.
    pub(crate) fn synth_app(&mut self, e: ExpId, fun: ExpId, args: &[ExpId], expected: Option<TyId>) -> R<(TyId, Effect)> {
        let (t, eff) = self.synth_app_split(e, fun, args, expected)?;
        let t = self.array_sized(e, fun, args, t);
        // `native-procedure` (`TODO.md` §97) makes a native closure: the
        // type stated is of the native convention, or `fx`.
        let t = match self.standard_ref(fun) {
            Some(op) if self.interner.name(op) == "native-procedure" => self.made_native(e, t)?,
            _ => t,
        };
        // `stage` (`docs/research/eval.md`): its module given by its name,
        // the checker that runs then taking `M` from its type, as the one
        // written in FX-26 does (`k-staged`); and a session's, its session
        // by its name, `M` from the session's type.
        if let Exp::Proj { body, .. } = self.arena.exp_at(fun).clone()
            && let Some(op) = self.standard_ref(body).map(|op| self.interner.name(op).to_string())
            && matches!(op.as_str(), "%stage" | "§session-check")
            && let Some(&target) = args.first()
        {
            self.note_staged(&op, target, args.get(1).copied(), args.get(2).copied(), t)?;
        }
        // Evidence (`docs/research/eval.md`, "Evidence"): what it is of,
        // printed whole, noted at its operand, with the evidence of what
        // that names.
        if let Exp::Proj { body, .. } = self.arena.exp_at(fun).clone()
            && let Some(op) = self.standard_ref(body).map(|op| self.interner.name(op).to_string())
            && matches!(op.as_str(), "§reify-effect" | "§reify-region" | "§reify-type")
            && let Some(&arg) = args.first()
        {
            self.note_reified(&op, arg, t)?;
        }
        // A path a fact in force narrows (`(car x)` …), its type there.
        let t = self.path_typed(e, t);
        Ok((t, eff))
    }

    /// A call, or, where it fails whole, union elimination at an argument
    /// (`docs/research/logical-types.md` §8.5, rule 5; U3): the first
    /// argument that is a variable of a union, and with which each member
    /// makes the call check, is taken as each member in turn. Its value is
    /// one of them, found once, before the call. The call's type is the
    /// `anyof` of what each gives, its effect theirs together; what the
    /// compilers read of it must be alike under every member, as of an
    /// `allof`'s body, since it is compiled once.
    fn synth_app_split(&mut self, e: ExpId, fun: ExpId, args: &[ExpId], expected: Option<TyId>) -> R<(TyId, Effect)> {
        let err = match self.synth_app_of(e, fun, args, expected) {
            // Checks, but not as what is expected: as its members, if
            // their union is (`swap` of an `(anyof expr op)` an `(anyof
            // expr op)`); else as it is, for the expectation to refuse.
            Ok((t, eff)) => match expected {
                Some(want) if !self.subtype(t, want) && !self.union_arguments(args).is_empty() => {
                    let (whole, effects) = (self.facts.code_saved(), self.facts.effects.clone());
                    let err = FxError::at(self.arena.span_of(e), "");
                    match self.split_tries(e, fun, args, expected, err) {
                        Ok((u, ueff)) if self.subtype(u, want) => return Ok((u, ueff)),
                        _ => {
                            self.facts.code_put_back(&whole);
                            self.facts.effects = effects;
                            return Ok((t, eff));
                        }
                    }
                }
                _ => return Ok((t, eff)),
            },
            Err(err) => err,
        };
        // An error found inside an argument that is not a variable is that
        // argument's, which no member of another makes go away. Inside by
        // structure, not by place: a macro's expansion may give its nodes
        // one place, and an argument it copies the place of another's.
        if let Some(o) = err.origin
            && args.iter().any(|a| !matches!(self.arena.exp_at(*a), Exp::Var(_)) && crate::ids::subtrees(self, &[*a]).contains(&o))
        {
            return Err(err);
        }
        self.split_tries(e, fun, args, expected, err)
    }

    /// Each argument of `args` whose type is a union, in order, as it is
    /// taken apart: a variable, by its name and binding (`narrowed`); any
    /// other, by its place (`pinned`), its type synthesized; and its members.
    fn union_arguments(&mut self, args: &[ExpId]) -> Vec<(Split, Vec<TyId>)> {
        let mut tried = Vec::new();
        for (i, &a) in args.iter().enumerate() {
            if let Exp::Var(v) = self.arena.exp_at(a).clone() {
                let (Some(at), Some(t)) = (self.env.rpos(v), self.lookup(v)) else { continue };
                if let Ty::Union(ms) = self.arena.get(self.arena.resolve(t)).clone() {
                    tried.push((Split::Var(v, at), ms));
                }
                continue;
            }
            let Ok((t, _)) = self.synth(a) else { continue };
            if let Ty::Union(ms) = self.arena.get(self.arena.resolve(t)).clone() {
                tried.push((Split::Arg(i, a), ms));
            }
        }
        tried
    }

    /// Call `e` taken apart by each of its union arguments in turn
    /// (`synth_app_split`), until one whose every member checks; none, `err`.
    fn split_tries(&mut self, e: ExpId, fun: ExpId, args: &[ExpId], expected: Option<TyId>, err: FxError) -> R<(TyId, Effect)> {
        let tried = self.union_arguments(args);
        if tried.is_empty() {
            return Err(err);
        }
        // What was found before, but in this call: the failed try's.
        let inside = crate::ids::subtrees(self, &[e]);
        let saved = self.facts.code_saved_but(|x| inside.contains(&x));
        let mut effects_before = self.facts.effects.clone();
        effects_before.retain(|x, _| !inside.contains(x));
        for (split, ms) in tried {
            if let Some(r) = self.app_by_members(e, fun, args, expected, split, &ms, &saved, &effects_before)? {
                return Ok(r);
            }
        }
        Err(err)
    }

    /// Call `e` with variable `v`, at binding `at`, each of `ms` in turn
    /// (`synth_app_split`), from the facts `saved` and effects
    /// `effects_before`: none if one of them does not check.
    #[allow(clippy::too_many_arguments)]
    fn app_by_members(
        &mut self,
        e: ExpId,
        fun: ExpId,
        args: &[ExpId],
        expected: Option<TyId>,
        split: Split,
        ms: &[TyId],
        saved: &crate::check::CodeSaved,
        effects_before: &HashMap<ExpId, Effect>,
    ) -> R<Option<(TyId, Effect)>> {
        let (mut found, mut tys, mut eff) = (Vec::new(), Vec::new(), Effect::pure());
        let mut effects: HashMap<ExpId, Effect> = HashMap::default();
        for m in ms {
            self.facts.code_put_back(saved);
            self.facts.effects = effects_before.clone();
            match split {
                Split::Var(v, at) => self.narrowed.push((v, at, *m)),
                Split::Arg(_, a) => self.pinned.push((a, *m)),
            }
            let r = self.synth_app_of(e, fun, args, expected);
            match split {
                Split::Var(..) => drop(self.narrowed.pop()),
                Split::Arg(..) => drop(self.pinned.pop()),
            }
            let Ok((t, x)) = r else { return Ok(None) };
            found.push(self.facts.code_facts());
            for (y, ye) in &self.facts.effects {
                if !effects_before.contains_key(y) {
                    let joined = effects.get(y).map_or_else(|| ye.clone(), |j| j.union(ye));
                    effects.insert(*y, joined);
                }
            }
            tys.push(t);
            eff = eff.union(&x);
        }
        let span = self.arena.span_of(e);
        // What an `equal?` runs as aside (`NodeFacts::note_equal`).
        let alike = |x: &HashMap<(ExpId, u8), crate::check::CodeFact>, y: &HashMap<(ExpId, u8), crate::check::CodeFact>| {
            let compared = |k: &&(ExpId, u8)| k.1 != crate::check::EQUAL_AS_KIND;
            x.keys().filter(compared).count() == y.keys().filter(compared).count() && x.iter().filter(|(k, _)| compared(k)).all(|(k, v)| y.get(k) == Some(v))
        };
        if let Some(j) = (1..found.len()).find(|j| !alike(&found[*j], &found[0])) {
            let by = match split {
                Split::Var(v, _) => format!("`{}`'s", self.interner.name(v)),
                Split::Arg(i, _) => format!("argument {}'s", i + 1),
            };
            return Err(FxError::at(
                span,
                format!(
                    "this call, taken apart by {by} members, would be compiled differently with a {} and with a {}",
                    self.show_ty(ms[0]),
                    self.show_ty(ms[j])
                ),
            ));
        }
        // What every member found, together.
        self.facts.code_put_back(saved);
        for facts in found {
            for (k, fact) in facts {
                self.facts.code_insert(k, fact);
            }
        }
        self.facts.effects = effects_before.clone();
        self.facts.effects.extend(effects);
        Ok(Some((self.anyof_of(&tys, span)?, eff)))
    }

    /// `stage`'s call, or a session's (`op`), of module or session
    /// `target` and code `code`, of type `t`: what the code is checked as,
    /// as a rep, noted at the code for the lowering (`facts.staged`).
    fn note_staged(&mut self, op: &str, target: ExpId, code: Option<ExpId>, given: Option<ExpId>, t: TyId) -> R<()> {
        let span = self.arena.span_of(target);
        let what = if op == "%stage" { "a module" } else { "a session" };
        let Exp::Var(_) = self.arena.exp_at(target) else {
            return Err(FxError::at(span, format!("`{}` takes {what} by its name", form_of(op))));
        };
        let (tt, _) = self.synth(target)?;
        let tt = self.arena.resolve(tt);
        let mt = match (op, self.arena.get(tt).clone()) {
            ("%stage", Ty::Module { .. }) => tt,
            (_, Ty::Named { which: crate::check::SESSIONOF_INDEX, args }) if op != "%stage" => match args.first() {
                Some(D::Type(m)) => *m,
                _ => return Err(FxError::at(span, "a session's module type")),
            },
            _ => return Err(FxError::at(span, format!("`{}` takes {what}, not a {}", form_of(op), self.show_ty(tt)))),
        };
        // `(sumof (ok X) …)`: `X` `(subr E () R)`; a session's, `(sumof
        // (expression (subr E () R)) (definition …))`.
        let part = |c: &Self, t: TyId, l: &str| match c.arena.get(c.arena.resolve(t)) {
            Ty::Sum(parts, _) => parts.iter().find(|(n, _)| c.interner.name(*n) == l).map(|(_, t)| *t),
            _ => None,
        };
        let Some(ok) = part(self, t, "ok") else { return Ok(()) };
        let ok = if op == "§session-check" { part(self, ok, "expression") } else { Some(ok) };
        let Some(Ty::Subr { conv, effect, result, .. }) = ok.map(|ok| self.arena.get(self.arena.resolve(ok)).clone()) else { return Ok(()) };
        if let Some(code) = code {
            // What the code is checked as, `(subr pure (M) (subr E () R))`.
            let inner = self.arena.ty(Ty::Subr { conv, effect: effect.clone(), params: Vec::new(), result, spec: None });
            let checked = self.arena.ty(Ty::Subr { conv, effect: Effect::pure(), params: vec![mt], result: inner, spec: None });
            let exported = self.export_ty(checked).ok();
            // The variables it names, its rep's holes; where no rep takes
            // it (refused as it runs), as it prints, to say what is missing.
            let free = match &exported {
                Some(ex) => ex.holes.clone(),
                None => self.free_in_shown(|c| vec![c.show_ty(mt), c.show_effect(&effect), c.show_ty(result)]),
            };
            let evidence = self.evidence(&free, Some(checked), given, true, form_of(op), span)?;
            let rep = exported.map(|ex| fixpt_reps::binary::encode(&ex.rep));
            let staged = crate::check::Staged { fresh: false, evidence, rep };
            self.facts.staged.insert(code, staged);
        }
        Ok(())
    }

    /// A `reify-…`'s call (`op`), of operand `arg` and type `t`, its
    /// `(effectrep E)`, `(regionrep r)` or `(typerep T)`: what it is of,
    /// as a rep, noted at the operand, with the evidence of each variable
    /// it names. A region's needs none: one of none is a region of
    /// its own (`stage.rs`, "Evidence").
    fn note_reified(&mut self, op: &str, arg: ExpId, t: TyId) -> R<()> {
        let span = self.arena.span_of(arg);
        let Ty::Named { args, .. } = self.arena.get(self.arena.resolve(t)).clone() else { return Ok(()) };
        let mut staged = crate::check::Staged::default();
        let shown = match (op, args.first()) {
            ("§reify-effect", Some(D::Effect(e))) => self.free_in_shown(|c| vec![c.show_effect(e)]),
            ("§reify-type", Some(D::Type(x))) => self.free_in_shown(|c| vec![c.show_ty(*x)]),
            ("§reify-region", Some(D::Region(r))) => self.free_in_shown(|c| vec![c.show_region(*r)]),
            _ => return Ok(()),
        };
        let exported = args.first().and_then(|d| self.export_evidence(d).ok());
        // The variables it names, its rep's holes (as with `note_staged`).
        let free = exported.as_ref().map_or(shown, |ex| ex.holes.clone());
        staged.evidence = self.evidence(&free, None, Some(arg), op != "§reify-region", form_of(op), span)?;
        // A region a variable names, of no evidence: one of its own.
        if op == "§reify-region" && !free.is_empty() && staged.evidence.is_empty() {
            staged.fresh = true;
        } else {
            staged.rep = exported.map(|ex| fixpt_reps::binary::encode(&ex.rep));
        }
        self.facts.staged.insert(arg, staged);
        Ok(())
    }

    /// The names, as printed, of the variables of which the evidence
    /// `given`, a product (`(given g …)`), is, in its order: each of
    /// `(effectrep v)`, `(regionrep v)` or `(typerep v)`, `v` a variable.
    /// Each of variables `free` must be one, if `needed`: else the `form`
    /// at `span` is refused, saying what to give it. Two of one name are
    /// refused, as the staged check could not tell them apart. A bound,
    /// `(effectbound v)` or `(typebound v)`, may be of less than `v` (its
    /// type is covariant), so a variable given one must stand in `checked`,
    /// the type the code is checked as, only where less is more cautious:
    /// `checked` must be monotone in `v`, which, `v` rigid, is that it is
    /// a supertype of itself with `v` the least there is, `pure` or `void`
    /// (each place `v` is taken, or compared exactly, then asks `v ≤
    /// least`). So each rule of subtyping's says where less is safe.
    fn evidence(&mut self, free: &[DVar], checked: Option<TyId>, given: Option<ExpId>, needed: bool, form: &str, span: fixpt_read::Span) -> R<Vec<String>> {
        let fields = match given {
            Some(g) => {
                let (t, _) = self.synth(g)?;
                match self.arena.get(self.arena.resolve(t)).clone() {
                    Ty::Product(fs, _) => fs.into_iter().map(|(_, t)| t).collect(),
                    _ => Vec::new(),
                }
            }
            None => Vec::new(),
        };
        let at = given.map_or(span, |g| self.arena.span_of(g));
        let mut names: Vec<String> = Vec::new();
        let mut of: Vec<DVar> = Vec::new();
        use crate::check::{EFFECTBOUND_INDEX, EFFECTREP_INDEX, REGIONREP_INDEX, TYPEBOUND_INDEX, TYPEREP_INDEX};
        for t in fields {
            let (v, bounded) = match self.arena.get(self.arena.resolve(t)).clone() {
                Ty::Named { which, args } if [EFFECTREP_INDEX, REGIONREP_INDEX, TYPEREP_INDEX, EFFECTBOUND_INDEX, TYPEBOUND_INDEX].contains(&which) => {
                    let v = match args.first() {
                        Some(D::Effect(e)) if e.0.len() == 1 => match e.0.iter().next() {
                            Some(Atom::Var(v)) => Some(*v),
                            _ => None,
                        },
                        Some(D::Region(Region::Var(v))) => Some(*v),
                        Some(D::Type(x)) => match self.arena.get(self.arena.resolve(*x)) {
                            Ty::Var(v) => Some(*v),
                            _ => None,
                        },
                        _ => None,
                    };
                    (v, [EFFECTBOUND_INDEX, TYPEBOUND_INDEX].contains(&which))
                }
                _ => (None, false),
            };
            let Some(v) = v else {
                return Err(FxError::at(at, format!("`{form}` is given evidence of a variable, an `(effectrep e)`, a `(regionrep r)`, a `(typerep t)`, an `(effectbound e)` or a `(typebound t)`, and this is a {}", self.show_ty(t))));
            };
            let name = self.interner.name(self.arena.dvar_name(v)).to_string();
            if names.contains(&name) && !of.contains(&v) {
                return Err(FxError::at(at, format!("`{form}` is given evidence of two variables `{name}`: rename one, so that the code can be checked against each")));
            }
            // Exact evidence made of a bound would say more than is known.
            if bounded && form.starts_with("reify-") {
                return Err(FxError::at(at, format!("`{form}` makes exact evidence, so it is given exact evidence, and this is a bound of `{name}`")));
            }
            if bounded && let Some(t) = checked && !self.monotone_in(t, v) {
                return Err(FxError::at(
                    span,
                    format!("`{form}` is given a bound of `{name}`, which may be of less than `{name}` is: `{name}` may stand only where less is safe, in the effect, and in what is given, not taken; or give its exact evidence"),
                ));
            }
            names.push(name);
            of.push(v);
        }
        for &v in free {
            if needed && !of.contains(&v) {
                let name = self.interner.name(self.arena.dvar_name(v)).to_string();
                let (kind, maker) = match self.arena.dvar_kind_known(v) {
                    Some(Kind::Effect) => ("effectrep", "reify-effect"),
                    Some(Kind::Region) => ("regionrep", "reify-region"),
                    _ => ("typerep", "reify-type"),
                };
                return Err(FxError::at(
                    span,
                    format!("`{form}`'s code is checked, as the program runs, against `{name}`, a variable: give it its evidence, a `({kind} {name})` (`{maker}`), in `(given …)`"),
                ));
            }
        }
        Ok(names)
    }

    /// Whether type `t` is monotone in variable `v`, an effect's or a
    /// type's, rigid: a supertype of itself with `v` the least there is.
    fn monotone_in(&mut self, t: TyId, v: DVar) -> bool {
        let least = match self.arena.dvar_kind_known(v) {
            Some(Kind::Effect) => D::Effect(Effect::pure()),
            _ => D::Type(self.arena.ty(Ty::Void)),
        };
        let lower = self.subst(t, &HashMap::from_iter([(v, least)]));
        self.subtype(lower, t)
    }

    fn made_native(&mut self, e: ExpId, t: TyId) -> R<TyId> {
        let t = self.arena.resolve(t);
        let span = self.arena.span_of(e);
        match self.arena.get(t) {
            Ty::Subr { conv: crate::ast::Conv::Native | crate::ast::Conv::Fx | crate::ast::Conv::Held, .. } => Ok(t),
            Ty::Subr { .. } => Err(FxError::at(span, "`native-procedure` makes a native procedure: state `(conv native)` in its type, or a convention a `define-convention` names")),
            _ => Err(FxError::at(span, "`native-procedure` makes a procedure, of the type stated: `(the (subr …) (native-procedure c))`")),
        }
    }

    /// `cons` at `e` onto a `nlist`, by its own rule: what `cons` is then
    /// instantiated at, for the cells' verifier (`Facts::insts`), which
    /// makes the pair a `nlist` one longer.
    fn note_nlist_cons(&mut self, e: ExpId, elem: TyId, tail: TyId, region: Region) {
        if self.record_types {
            self.facts.insts.insert(e, vec![D::Region(region), D::Type(elem), D::Type(tail)]);
        }
    }

    fn synth_app_of(&mut self, e: ExpId, fun: ExpId, args: &[ExpId], expected: Option<TyId>) -> R<(TyId, Effect)> {
        // The operator `(with #%fx n)` noted plain where it is, by this rule
        // whether or not the rules below look at the operator itself.
        let mut op = fun;
        while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = self.arena.exp_at(op) {
            op = *body;
        }
        self.plain_fx(op);
        self.plain_syscall(fun);
        // The forms of processes and `par` (`processes.rs`).
        match (self.library_op(fun).map(str::to_string).as_deref(), args) {
            (Some("spawn-process"), [body]) => return self.synth_spawn(e, fun, *body, expected),
            (Some("spawn-monitored"), [w, f, body]) => return self.synth_spawn_monitored(e, fun, *w, *f, *body, expected),
            (Some("par2"), _) => return self.synth_par(e, fun, args),
            (Some("race2"), _) => return self.synth_race(e, fun, args),
            (Some("attempt1" | "attempt-within1"), _) => return self.synth_attempt(e, fun, args),
            _ => {}
        }
        // `(certify-length v k)`: `v`'s value as a `(nlist T k)`, where
        // `length-is?` has just found it so; nowhere else.
        if let Some(op) = self.standard_ref(fun)
            && self.interner.name(op) == "certify-length"
        {
            return self.synth_certify_length(e, args);
        }
        // `+` and `-` of naturals: a natural, of a size when both are known.
        if let Some(op) = self.standard_ref(fun)
            && let name @ ("+" | "-") = self.interner.name(op)
            && let [a, b] = args
        {
            let name = name.to_string();
            return self.synth_nat_arith(e, op, &name, *a, *b);
        }
        // `cons` onto a `nlist`: one more element. Where a `nlist` is expected,
        // the tail is checked as one shorter; otherwise, a tail that is a
        // variable of `nlist` type gives a `nlist` one longer.
        if let Some(op) = self.standard_ref(fun)
            && self.interner.name(op) == "cons"
            && let [x, tail] = args
            && let Some(r) = self.synth_nlist_cons(e, *x, *tail, expected)?
        {
            return Ok(r);
        }
        // `(certify-nat v)`: `v`'s value as a `nat`, where `nat?` has just
        // found `v` no less than 0; nowhere else.
        if let Some(op) = self.standard_ref(fun)
            && self.interner.name(op) == "certify-nat"
        {
            return self.synth_certify_nat(e, args);
        }
        // `(certify-acyclic v)`: `v`'s value at `acyclic`, where `acyclic?`
        // has just found `v` acyclic; nowhere else.
        if let Some(op) = self.standard_ref(fun)
            && self.interner.name(op) == "certify-acyclic"
        {
            return self.synth_certify_acyclic(e, args);
        }
        let span = self.arena.span_of(e);
        if let Some(s) = self.standard_ref(fun) {
            self.facts.standard_operator.insert(e, s);
        }
        let mut op = fun;
        while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = self.arena.exp_at(op) {
            op = *body;
        }
        let outer = self.operator_at.replace(op);
        let synthesised = self.synth(fun);
        self.operator_at = outer;
        let (mut ft, fe) = synthesised?;
        let mut done: Vec<Synthesised> = vec![None; args.len()];
        if matches!(self.arena.get(ft), Ty::Poly { .. }) {
            let (inst, cached) = self.instantiate(e, ft, args, expected, span)?;
            if self.record_operands && self.facts.standard_operator.contains_key(&e) {
                self.facts.operand_types.insert(e, cached.iter().map(|c| c.as_ref().map(|(t, _)| *t)).collect());
            }
            // `equal?`: what its operands' types say it runs as; itself
            // where they were not synthesised, so that no other check's
            // finding is kept alone.
            if matches!(self.facts.standard_operator.get(&e), Some(s) if self.interner.name(*s) == "equal?") {
                let k = match &cached[..] {
                    [Some((x, _)), Some((y, _))] => self.equal_as(*x, *y),
                    _ => None,
                };
                self.facts.note_equal(e, k);
            }
            self.note_flat_at(e, inst);
            self.no_knot(inst, span)?;
            ft = inst;
            done = cached;
        }
        let callee = self.arena.get(ft).clone();
        if let Ty::AllOf(members) = &callee {
            return self.synth_allof_call(e, fun, args, ft, members, fe, done);
        }
        self.synth_subr_call(e, fun, args, ft, fe, done, callee, span)
    }

    /// `(certify-length v k)`, of `synth_app_of`.
    fn synth_certify_length(&mut self, e: ExpId, args: &[ExpId]) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let found = match &args[..] {
            [a, n] => self.length_arg(*a, *n),
            _ => None,
        };
        let Some((_, _, k)) = found.filter(|f| self.certified_lengths.contains(f)) else {
            return Err(FxError::at(span, "`certify-length` takes only a variable and a length `length-is?` has just confirmed"));
        };
        let (t, eff) = self.synth(args[0])?;
        let t = self.arena.resolve(t);
        let (elem, region) = match self.arena.get(t).clone() {
            Ty::Pair(elem, tail, r, _) if self.arena.resolve(tail) == t && r.is_frozen() => (elem, r),
            Ty::NList { elem, region, .. } => (elem, region),
            _ => return Err(FxError::at(span, format!("`certify-length` takes a frozen list, and this is a {}", self.show_ty(t)))),
        };
        let region = match region {
            Region::Frozen(p, _) => Region::Frozen(p, true),
            r => r,
        };
        return Ok((self.arena.ty(Ty::NList { elem, size: k, region }), eff));
    }

    /// `+` or `-`, `name`, the standard operation `op`, of `a` and `b`, of
    /// `synth_app_of`.
    fn synth_nat_arith(&mut self, e: ExpId, op: Sym, name: &str, a: ExpId, b: ExpId) -> R<(TyId, Effect)> {
        // Still the standard operation, for the lowering to integrate.
        self.facts.standard_operator.insert(e, op);
        let mut eff = Effect::pure();
        let mut sizes = Vec::new();
        for (i, x) in [a, b].into_iter().enumerate() {
            // Only what has a type of its own is asked for it; anything
            // else is told it is an int, as for any call.
            if !self.natural_by_itself(x) {
                eff = eff.union(&self.check(x, self.int).map_err(|err| self.as_argument(err, x, i))?);
                sizes.push(None);
                continue;
            }
            let (t, xe) = self.synth(x)?;
            self.expect(x, t, self.int).map_err(|err| self.as_argument(err, x, i))?;
            eff = eff.union(&xe);
            sizes.push(match (self.arena.exp_at(x), self.arena.get(self.arena.resolve(t))) {
                (Exp::Int(k), _) if *k >= 0 => Some(Size::lit(*k)),
                (_, Ty::Nat(s)) => Some(s.clone()),
                _ => None,
            });
        }
        let t = match (&sizes[0], &sizes[1]) {
            (Some(x), Some(y)) => self.nat_arith(name, x, y).map(|s| self.arena.ty(Ty::Nat(s))),
            _ => None,
        };
        return Ok((t.unwrap_or(self.int), eff));
    }

    /// `(cons x tail)` onto a `nlist`, of `synth_app_of`: none where it is not
    /// one.
    fn synth_nlist_cons(&mut self, e: ExpId, x: ExpId, tail: ExpId, expected: Option<TyId>) -> R<Option<(TyId, Effect)>> {
        let want = expected.map(|t| self.arena.get(self.arena.resolve(t)).clone());
        if let Some(Ty::NList { elem, size, region }) = want
            && (matches!(size, Size::Finite) || self.size_nonneg(&size.plus(-1)))
        {
            let tail_ty = self.arena.ty(Ty::NList { elem, size: size.plus(-1), region });
            let xe = self.check(x, elem)?;
            let te = self.check(tail, tail_ty)?;
            self.note_nlist_cons(e, elem, tail_ty, region);
            return Ok(Some((expected.expect("an nlist"), xe.union(&te))));
        }
        if let Exp::Var(v) = self.arena.exp_at(tail)
            && let Some(t) = self.lookup(*v)
            && let Ty::NList { elem, size, region } = self.arena.get(self.arena.resolve(t)).clone()
        {
            let xe = self.check(x, elem)?;
            let (_, te) = self.synth(tail)?;
            self.note_nlist_cons(e, elem, t, region);
            let t = self.arena.ty(Ty::NList { elem, size: size.plus(1), region });
            return Ok(Some((t, xe.union(&te))));
        }
        Ok(None)
    }

    /// `(certify-nat v)`, of `synth_app_of`.
    fn synth_certify_nat(&mut self, e: ExpId, args: &[ExpId]) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let v = match &args[..] {
            [a] => match self.arena.exp_at(*a) {
                Exp::Var(v) => self.env.rpos(*v).map(|i| (*v, i)),
                _ => None,
            },
            _ => None,
        };
        if !v.is_some_and(|v| self.certified_nats.contains(&v)) {
            return Err(FxError::at(span, "`certify-nat` takes only a variable `nat?` has just found no less than 0"));
        }
        let (t, eff) = self.synth(args[0])?;
        self.expect(args[0], t, self.int)?;
        return Ok((self.arena.ty(Ty::Nat(Size::Finite)), eff));
    }

    /// `(certify-acyclic v)`, of `synth_app_of`.
    fn synth_certify_acyclic(&mut self, e: ExpId, args: &[ExpId]) -> R<(TyId, Effect)> {
        let span = self.arena.span_of(e);
        let v = match &args[..] {
            [a] => match self.arena.exp_at(*a) {
                Exp::Var(v) => self.env.rpos(*v).map(|i| (*v, i)),
                _ => None,
            },
            _ => None,
        };
        if !v.is_some_and(|v| self.certified.contains(&v)) {
            return Err(FxError::at(span, "`certify-acyclic` takes only a variable `acyclic?` has just found acyclic"));
        }
        let (t, eff) = self.synth(args[0])?;
        if !self.is_data(t) {
            return Err(FxError::at(span, format!("`certify-acyclic` takes data, and a {} is not data", self.show_ty(t))));
        }
        return Ok((self.finitized(t), eff));
    }

    /// Argument `i`, `a`, of a call, for a parameter of type `p`: its
    /// effect. Where it was found already (to instantiate the callee), of
    /// type `t` and effect `eff`, that, converted if need be; else checked
    /// against `p`. Each argument is so looked at once.
    fn argument(&mut self, a: ExpId, i: usize, p: TyId, found: Option<(TyId, Effect)>) -> R<Effect> {
        match found {
            Some((t, eff)) => {
                if !self.subtype(t, p) {
                    let Some((c, n, held)) = self.conversion(t, p) else {
                        return Err(FxError::at(
                            self.arena.span_of(a),
                            format!("argument {} is a {}, where a {} is expected{}", i + 1, self.show_ty(t), self.show_ty(p), self.spec_delta(t, p)),
                        ));
                    };
                    self.convert_at(a, c, n, held);
                }
                Ok(eff)
            }
            None => self.check(a, p).map_err(|err| self.as_argument(err, a, i)),
        }
    }

    /// The call `e` of `fun`, of type `ft` (`callee`), effect `fe`, to
    /// `args`, those `done` already synthesized, of `synth_app_of`.
    #[allow(clippy::too_many_arguments)]
    fn synth_subr_call(&mut self, e: ExpId, fun: ExpId, args: &[ExpId], ft: TyId, fe: Effect, mut done: Vec<Synthesised>, callee: Ty, span: fixpt_read::Span) -> R<(TyId, Effect)> {
        // A `vsubr` (generative type 0): any number of arguments, each of
        // its element type; each found already, to instantiate it, taken
        // as found, as a `subr`'s are (checked again, nested calls of
        // `append` took time exponential in their depth: `TODO.md` §277).
        if let Ty::Named { which: 0, args: ds } = &callee
            && let [D::Effect(latent), D::Type(elem), D::Type(result)] = &ds[..]
        {
            let (latent, elem, result) = (latent.clone(), *elem, *result);
            let mut effect = fe;
            for (i, a) in args.iter().enumerate() {
                let found = done.get_mut(i).and_then(Option::take);
                effect = effect.union(&self.argument(*a, i, elem, found)?);
            }
            let mut effect = effect.union(&latent);
            if self.may_spin(fun, ft, args) {
                effect.0.insert(Atom::Spin);
            }
            let effect = self.mask(e, &effect, result);
            return Ok((result, effect));
        }
        let Some((latent, params, result)) = callee.as_subr() else {
            return Err(FxError::at(span, format!("not a subroutine: {}", self.show_ty(ft))));
        };
        // A dependent procedure: its types given the modules its arguments
        // name.
        let (params, result) = self.dependent_args(&params, result, args, span)?;
        // `apply` of a list at `acyclic`: no copy.
        if matches!(self.facts.standard_operator.get(&e), Some(s) if self.interner.name(*s) == "apply")
            && let [_, list] = params[..]
            && matches!(self.arena.get(self.arena.resolve(list)), Ty::Pair(_, _, Region::Frozen(_, true), _))
        {
            self.facts.apply_shares.insert(e);
        }
        // `(eqv? a b)`, read `(%eqv? w a b)`, `w` its operands' type's
        // identity (`keys.rs`, `TODO.md` §360): the call noted as `%eqv?`'s
        // at `k`, for what it runs as (`cellular::run_as`), whether `%eqv?`
        // is named alone or under a `proj`.
        let mut op = fun;
        while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = self.arena.exp_at(op) {
            op = *body;
        }
        if let Some(s) = self.standard_ref(op).filter(|s| self.interner.name(*s) == "%eqv?")
            && let [_, k, ..] = params[..]
        {
            self.facts.standard_operator.insert(e, s);
            // Under a `proj`, instantiated there: so at the call too.
            if self.record_types && op != fun {
                self.facts.insts.insert(e, vec![D::Type(k)]);
            }
        }
        // Called in its callee's convention, which the compilers read
        // (`NodeFacts::call_conv`), noted at the operator, which every
        // place a compiler makes the call has.
        if let Ty::Subr { conv, ref params, .. } = callee {
            self.note_call_conv(fun, conv, params.len());
        }
        if params.len() != args.len() {
            return Err(FxError::at(span, format!("expected {} argument(s), got {}", params.len(), args.len())));
        }
        let mut effect = fe;
        for (i, (a, p)) in args.iter().zip(&params).enumerate() {
            let found = done[i].take();
            effect = effect.union(&self.argument(*a, i, *p, found)?);
        }
        let mut effect = effect.union(&latent);
        if self.may_spin(fun, ft, args) {
            effect.0.insert(Atom::Spin);
        }
        let effect = self.mask(e, &effect, result);
        Ok((result, effect))
    }

    /// Whether a call of `fun` (instantiated to `ft`) may run for an
    /// unbounded time beyond what its latent effect says
    /// (`docs/research/type-and-effect-directions.md`, R6):
    /// - a call, in a recursive group's lambdas, of the group, whose types
    ///   say `spin` only once checked;
    /// - a call through a recursive type of anything but known code: a
    ///   procedure can be given itself, and loop with no store at all.
    ///
    /// A knot tied through the store needs nothing here: a procedure kept
    /// in storage whose latent effect reads that storage must say `spin`
    /// (`no_knot`), so latent effects can be trusted.
    fn may_spin(&self, fun: ExpId, ft: TyId, args: &[ExpId]) -> bool {
        let binding = self.callee_binding(fun);
        let mut op = fun;
        while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = self.arena.exp_at(op) {
            op = *body;
        }
        let standard = self.standard_ref(op);
        // A continuation called after `cwcc` has returned comes back to it
        // again, as often as it is called: recursion with no procedure at
        // all (`docs/research/soundness-findings.md`, F3). Only one that
        // cannot outlive the call, so can only leave it, needs no `spin`.
        // `cwcc` is named nowhere else (F15), so every call of it is here.
        if standard.is_some_and(|s| self.interner.name(s) == "cwcc") {
            // And the receiver must capture no continuation: one captured
            // inside it could hold a call of `k`, and be run after `cwcc`
            // has returned (F9). A capture shows as a `comefrom` in the
            // receiver's latent effect, what `cwcc`'s `e` was solved to,
            // or may be in an effect not known here.
            let captures = self.arena.get(ft).as_subr().and_then(|(_, ps, _)| {
                let p = *ps.first()?;
                self.arena.get(self.arena.resolve(p)).as_subr().map(|(e, _, _)| e.0.iter().any(|a| matches!(a, Atom::Comefrom(_) | Atom::Var(_) | Atom::App(_))))
            });
            return captures != Some(false) || !matches!(args, [r] if self.escape_only(*r));
        }
        if let Some(b) = binding {
            if self.recursive.contains(&b) {
                // Of a group with an `allof`, as its own member ends or not.
                return self.member_spins.get(&b).is_none_or(|m| m.iter().any(|s| *s));
            }
            let at = self.env.rpos(b.0);
            if at.is_some_and(|i| self.known.contains(&(b.0, i))) || self.is_standard(b.0) {
                return false;
            }
        }
        if standard.is_some() {
            return false;
        }
        // A `lambda` applied where it is written is known code too.
        let mut f = fun;
        while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = self.arena.exp_at(f) {
            f = *body;
        }
        !self.is_lambda(f) && self.cyclic(ft)
    }

    /// Whether `receiver`, given to `cwcc`, is a `lambda` whose continuation
    /// can only be called while `cwcc` runs: its parameter is named only as
    /// the operator of calls in its body, outside any `lambda` (which could
    /// be called later) and any prompt (whose captures could be composed
    /// later).
    fn escape_only(&self, receiver: ExpId) -> bool {
        let mut r = receiver;
        while let Exp::The { exp, .. } = self.arena.exp_at(r) {
            r = *exp;
        }
        match self.arena.exp_at(r) {
            Exp::Lambda { params, body } if params.len() == 1 => self.only_called(*body, params[0].0),
            _ => false,
        }
    }

    /// Whether `k` is named in `e` only as the operator of calls, evaluated
    /// as `e` is.
    fn only_called(&self, e: ExpId, k: Sym) -> bool {
        let all = |xs: Vec<ExpId>| xs.into_iter().all(|x| self.only_called(x, k));
        match self.arena.exp_at(e).clone() {
            Exp::Var(s) => s != k,
            Exp::App { fun, args } => {
                (matches!(self.arena.exp_at(fun), Exp::Var(s) if *s == k) || self.only_called(fun, k)) && all(args)
            }
            Exp::Lambda { .. } | Exp::PLambda { .. } | Exp::RLambda { .. } | Exp::Letrec { .. } | Exp::Prompt { .. } | Exp::Module(_) | Exp::With { .. } => {
                !self.free_vars(e).contains(&k)
            }
            Exp::Let { bindings, body } => {
                all(bindings.iter().map(|(_, x)| *x).collect()) && (bindings.iter().any(|(n, _)| *n == k) || self.only_called(body, k))
            }
            Exp::LetRegion { region, body, .. } => self.arena.dvar_name(region) == k || self.only_called(body, k),
            Exp::TagCase { scrutinee, arms, els } => {
                self.only_called(scrutinee, k)
                    && arms.iter().all(|arm| arm.names().contains(&k) || self.only_called(arm.body, k))
                    && els.is_none_or(|(y, body)| y == k || self.only_called(body, k))
            }
            Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } | Exp::Extract(body, _) | Exp::Sum(_, body) => self.only_called(body, k),
            Exp::If { test, then, els } => all(vec![test, then, els]),
            Exp::Begin(items) | Exp::Bloblet { args: items, .. } => all(items),
            Exp::Product(fields) => all(fields.into_iter().map(|(_, x)| x).collect()),
            Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => true,
        }
    }

    /// The binding `f` names, under any projections and ascriptions: its
    /// name and type, if it is a variable.
    pub(crate) fn callee_binding(&self, mut f: ExpId) -> Option<(Sym, TyId)> {
        while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = self.arena.exp_at(f) {
            f = *body;
        }
        match self.arena.exp_at(f) {
            Exp::Var(s) => self.lookup(*s).map(|t| (*s, t)),
            _ => None,
        }
    }

    /// Whether a procedure of type `t` could be given itself: a cycle in `t`
    /// runs through a parameter of a procedure (or the argument of a
    /// continuation). A type that is merely recursive, as a list is, does not
    /// let anything loop.
    pub(crate) fn cyclic(&self, t: TyId) -> bool {
        // `path`: the nodes on the way down, each with whether it was
        // reached through a parameter.
        fn walk(c: &Checker, t: TyId, by_param: bool, path: &mut Vec<(TyId, bool)>) -> bool {
            let t = c.arena.resolve(t);
            if let Some(i) = path.iter().position(|(x, _)| *x == t) {
                return by_param || path[i + 1..].iter().any(|(_, p)| *p);
            }
            // Too deep to follow: say it may loop, as the cautious answer
            // (`docs/research/soundness-findings.md`, F5).
            if path.len() > 64 {
                return true;
            }
            path.push((t, by_param));
            // Each kid walked in turn, and none after one that may loop: no
            // vector of them made (`TODO.md` §126).
            let mut r = false;
            let mut go = |k: TyId, p: bool| {
                if !r {
                    r = walk(c, k, p, path);
                }
            };
            match c.arena.get(t) {
                Ty::Subr { params, result, .. } => {
                    params.iter().for_each(|p| go(*p, true));
                    go(*result, false);
                }
                Ty::Composable { arg, answer, .. } => [(*arg, true), (*answer, false)].into_iter().for_each(|(k, p)| go(k, p)),
                Ty::PromptTag { answer, payload, .. } => [*answer, *payload].into_iter().for_each(|k| go(k, false)),
                Ty::Poly { body, .. } => go(*body, false),
                Ty::Ref(a, _) | Ty::Array(a, _, _) | Ty::ICell(a, _) | Ty::MarkKey(a, _) => go(*a, false),
                Ty::Pair(a, b, _, _) => [*a, *b].into_iter().for_each(|k| go(k, false)),
                Ty::Bloblet { fields, .. } => fields.iter().for_each(|f| go(*f, false)),
                Ty::Product(ps, _) | Ty::Sum(ps, _) => ps.iter().for_each(|(_, t)| go(*t, false)),
                Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().for_each(|t| go(*t, false)),
                // Only where a value of the module's has a part of the
                // module's own type: a call through a member's cycle says
                // `spin` where it is made.
                Ty::Module { vals, .. } if c.within_itself(t) => vals.iter().for_each(|(_, t)| go(*t, false)),
                Ty::NList { elem, .. } => go(*elem, false),
                // Through its representation; what it was given, cautiously,
                // as if taken as a parameter.
                Ty::Named { which, args } => {
                    go(c.generatives[*which as usize].rep, false);
                    args.iter().flat_map(|d| c.d_types(d)).for_each(|x| go(x, true));
                }
                // A description function applied, unseen: what it was
                // given, cautiously, as if taken as a parameter.
                Ty::App { args, .. } => args.iter().flat_map(|d| c.d_types(d)).for_each(|x| go(x, true)),
                _ => {}
            }
            path.pop();
            r
        }
        walk(self, t, false, &mut Vec::new())
    }

    /// An argument that failed to check is reported as that argument.
    fn as_argument(&self, err: FxError, a: ExpId, i: usize) -> FxError {
        // One `a ` only: the type may itself be called `a`.
        if err.span == self.arena.span_of(a)
            && let Some((want, got, delta)) = crate::check::expected_and_found(&err.message)
        {
            return err.reworded(err.span, format!("argument {} is a {got}, where a {want} is expected{delta}", i + 1));
        }
        err
    }

    // --------------------------------------------------------- instantiation

    /// The binders of `t`, through every nested `poly`, and the type under
    /// them all.
    pub(crate) fn binders_of(&self, t: TyId) -> (Vec<(DVar, Kind)>, TyId) {
        let mut all = Vec::new();
        let mut t = self.arena.resolve(t);
        while let Ty::Poly { binders, body } = self.arena.get(t).clone() {
            all.extend(binders);
            t = self.arena.resolve(body);
        }
        (all, t)
    }

    /// Instantiate the polymorphic operator type `ft` for a call with `args`,
    /// synthesising the arguments on the way. Returns the instantiated type
    /// and, for each argument already synthesised, its type and effect.
    fn instantiate(
        &mut self,
        e: ExpId,
        ft: TyId,
        args: &[ExpId],
        expected: Option<TyId>,
        span: fixpt_read::Span,
    ) -> R<(TyId, Vec<Synthesised>)> {
        let (kinds, inner) = self.binders_of(ft);
        // A `vsubr` (a standard `list`): a subroutine of as many parameters
        // as there are arguments, each of its argument type.
        let callee = match self.arena.get(inner) {
            Ty::Named { which: 0, args: ds } => match &ds[..] {
                [D::Effect(e), D::Type(elem), D::Type(r)] => Some((e.clone(), vec![*elem; args.len()], *r)),
                _ => None,
            },
            t => t.as_subr(),
        };
        let Some((_, params, result)) = callee else {
            return Err(FxError::at(span, format!("not a subroutine, even once projected: {}", self.show_ty(ft))));
        };
        if params.len() != args.len() {
            return Err(FxError::at(span, format!("expected {} argument(s), got {}", params.len(), args.len())));
        }
        let mut u = Unknowns::new(kinds);
        u.keep_fresh = self.not_only_data_regions(inner);
        let mut done: Vec<Synthesised> = vec![None; args.len()];
        // What the whole is expected to be, first: it often fixes enough that
        // an argument can be told its type rather than asked — which is what
        // puts every pair of `(cons a (cons b nil))` in the expected region.
        // It bounds the result's binders from above; inside a pair, an
        // array or a reference, where they are invariant, it fixes them.
        if let Some(want) = expected {
            let outer = std::mem::replace(&mut self.unify_upper, true);
            self.unify(result, want, &mut u, &mut HashSet::default());
            self.unify_upper = outer;
        }
        // What the arguments are, except the ones that need to be told.
        for (i, a) in args.iter().enumerate() {
            if self.needs_telling(*a) {
                continue;
            }
            let p = self.subst(params[i], &u.solved);
            if !self.mentions_any_unknown(p, &u) {
                done[i] = Some(self.bounded_argument(*a, params[i], p, &mut u)?);
                continue;
            }
            let (t, eff) = self.synth(*a)?;
            if matches!(self.arena.get(t), Ty::Poly { .. }) {
                continue;
            }
            self.unify(params[i], t, &mut u, &mut HashSet::default());
            done[i] = Some((t, eff));
        }
        self.partial_pair_argument(e, &params, &mut done, &mut u);
        // A shape conflict is the error to report, before any binder is
        // found unsolved (`DONE.md` §20): the result against what the
        // context expects, which `unify` only uses as a hint, then each
        // argument found so far against its parameter.
        if let Some(want) = expected
            && self.result_misfits(want, result)
        {
            return Err(self.result_misfit(want, result, &u, span));
        }
        self.shape_errors(args, &params, &done, &u)?;
        // The arguments that needed telling: each is checked against its
        // parameter as solved so far, and what it turns out to be solves more.
        for (i, a) in args.iter().enumerate() {
            if done[i].is_none() {
                done[i] = Some(self.told_argument(*a, i, params[i], &mut u)?);
            }
        }
        self.instantiated(e, args, &params, done, u, expected, result, inner, ft, span)
    }

    /// The error that the call's result, `result`, solved as far as `u`
    /// goes, is not the `want` expected, of `instantiate`.
    fn result_misfit(&mut self, want: TyId, result: TyId, u: &Unknowns, span: fixpt_read::Span) -> FxError {
        let map = self.partial_map(u);
        let got = self.subst(result, &map);
        let got = self.show_open(got, u);
        FxError::at(span, format!("this is a {got}, where a {} is expected", self.show_ty(want)))
    }

    /// Argument `i`, `a`, which needed telling, checked against its
    /// parameter `param` as solved so far in `u`, which what it turns out to
    /// be solves more: its type and effect, of `instantiate`.
    fn told_argument(&mut self, a: ExpId, i: usize, param: TyId, u: &mut Unknowns) -> R<(TyId, Effect)> {
        self.default_regions(u);
        let map = self.partial_map(u);
        let p = self.subst(param, &map);
        let not_known = |c: &Checker, t: TyId| {
            FxError::at(
                c.arena.span_of(a),
                format!(
                    "argument {} must be a {}, which is not yet known here; give the other arguments first, or `proj` the operator",
                    i + 1,
                    c.show_ty(t)
                ),
            )
        };
        // A value materialized of the type its parameter's first type
        // argument is, known by now (`TODO.md` §360): `display`'s rep, of
        // its operand's type.
        if let Exp::Materialize { ty: None, .. } = self.arena.exp_at(a) {
            let t = match self.arena.get(self.arena.resolve(p)).clone() {
                Ty::Named { args, .. } => match args.first() {
                    Some(D::Type(t)) if !self.mentions_unknown_type(*t, u) => *t,
                    _ => return Err(not_known(self, p)),
                },
                _ => return Err(not_known(self, p)),
            };
            self.told_materialize.insert(a, t);
            let made = self.synth(a);
            self.told_materialize.remove(&a);
            let (t, eff) = made?;
            self.unify(param, t, u, &mut HashSet::default());
            return Ok((t, eff));
        }
        if self.needs_telling(a) {
            // The parameter types must be known; the result helps if it
            // is, and otherwise the body says what it is.
            let Some((_, ps, res)) = self.arena.get(p).as_subr() else {
                // A thunk has no parameters to be told: told nothing, it
                // says what it is, as any argument does.
                if !self.unannotated_lambda(a) {
                    let (t, eff) = self.synth(a)?;
                    self.unify(param, t, u, &mut HashSet::default());
                    return Ok((t, eff));
                }
                return Err(not_known(self, p));
            };
            if ps.iter().any(|t| self.mentions_unknown_type(*t, u)) {
                return Err(not_known(self, p));
            }
            let res = (!self.mentions_unknown_type(res, u)).then_some(res);
            let spec = self.spec_of(p);
            let (t, eff) = self.synth_lambda_as(a, Some(&ps), res, spec)?;
            self.unify(param, t, u, &mut HashSet::default());
            Ok((t, eff))
        } else if self.mentions_unknown_type(p, u)
            && let Exp::Var(s) = *self.arena.exp_at(a)
            && let Some(t) = self.lookup(s).filter(|t| self.list_of_any(*t))
        {
            // `nil` where nothing yet says which list: the type `nil`
            // (`TODO.md` §48), heard last, after what the context
            // expects and every other argument.
            let nil = self.arena.ty(Ty::Nil);
            self.unify(param, nil, u, &mut HashSet::default());
            if self.mentions_unknown_type(param, u) {
                return Err(not_known(self, p));
            }
            Ok((nil, self.naming_effect(s, t)))
        } else if self.mentions_unknown_type(p, u) {
            Err(not_known(self, p))
        } else if let Exp::Var(s) = *self.arena.exp_at(a)
            && let Some(t) = self.lookup(s).filter(|t| matches!(self.arena.get(*t), Ty::Poly { .. }))
        {
            // A variable of a polymorphic type: instantiated at the
            // parameter, and what it turns out to be solves more
            // (`(apply list xs)`: `apply`'s effect).
            self.inst_for = Some(a);
            let inst = self.instantiate_against(t, p, self.arena.span_of(a))?;
            self.unify(param, inst, u, &mut HashSet::default());
            Ok((inst, self.naming_effect(s, t)))
        } else {
            let eff = self.check(a, p)?;
            Ok((p, eff))
        }
    }

    /// The instantiation, once every argument is known (`done`), of
    /// `instantiate`: the binders `u` solves, checked, and `inner`, the
    /// operator's type under them, of them.
    #[allow(clippy::too_many_arguments)]
    fn instantiated(
        &mut self,
        e: ExpId,
        args: &[ExpId],
        params: &[TyId],
        done: Vec<Synthesised>,
        mut u: Unknowns,
        expected: Option<TyId>,
        result: TyId,
        inner: TyId,
        ft: TyId,
        span: fixpt_read::Span,
    ) -> R<(TyId, Vec<Synthesised>)> {
        // An argument of the wrong shape altogether is the error to report,
        // before any binder it left unsolved.
        self.shape_errors(args, params, &done, &u)?;
        self.default_regions(&mut u);
        if expected.is_none() {
            self.widen_nil_tail(result, &mut u);
        }
        let map = self.finish(&u, span, ft)?;
        self.check_bounds(&u.kinds, &map, span)?;
        self.check_distinct(&u.kinds, &map, inner, span)?;
        self.check_finite_sizes(&u.kinds, &map, inner, span)?;
        if self.record_types
            && let Some(ds) = u.kinds.iter().map(|(v, _)| map.get(v).cloned()).collect::<Option<Vec<D>>>()
        {
            self.facts.insts.insert(e, ds);
        }
        let inst = self.subst(inner, &map);
        self.no_hidden_knot(inner, &map, span)?;
        let inst = self.spin_for_cyclic(inner, inst, &map);
        Ok((inst, done))
    }

    /// What argument `index` of `op` must be, given some of the others: the
    /// operator's parameter, with whatever the given arguments solve filled
    /// in. For the REPL's hint, so nothing here is an error.
    pub(crate) fn argument_want(&mut self, op: ExpId, given: &[(usize, ExpId)], index: usize) -> Option<TyId> {
        let (ft, _) = self.synth(op).ok()?;
        let (kinds, inner) = self.binders_of(ft);
        let (_, params, _) = self.arena.get(inner).as_subr()?;
        let want = *params.get(index)?;
        let mut u = Unknowns::new(kinds);
        for (i, a) in given {
            let Some(p) = params.get(*i) else { continue };
            if let Ok((t, _)) = self.synth(*a) {
                self.unify(*p, t, &mut u, &mut HashSet::default());
            }
        }
        Some(self.subst(want, &u.solved))
    }

    /// Instantiate a polymorphic value used, unapplied, where `expected` is
    /// wanted.
    pub(crate) fn instantiate_against(&mut self, t: TyId, expected: TyId, span: fixpt_read::Span) -> R<TyId> {
        // A list of any elements (`nil`, `no-pair`) is the empty list, so
        // `nil` where that is wanted, or a pair that may be `nil` but is no
        // list (its tail another type), which only `nil` fits; where a union
        // is, the union's pair if it has one, else its `nil`.
        if self.list_of_any(t) {
            let e = self.arena.resolve(expected);
            match self.arena.get(e).clone() {
                Ty::Nil => return Ok(e),
                Ty::Pair(_, tail, _, true) if self.arena.resolve(tail) != e => return Ok(self.arena.ty(Ty::Nil)),
                Ty::Union(ns) => {
                    let is = |c: &Self, n: TyId, nil: bool| match c.arena.get(c.arena.resolve(n)) {
                        Ty::Pair(..) => !nil,
                        Ty::Nil => nil,
                        _ => false,
                    };
                    if let Some(p) = ns.iter().find(|n| is(self, **n, false)) {
                        return self.instantiate_against(t, *p, span);
                    }
                    if let Some(n) = ns.iter().find(|n| is(self, **n, true)) {
                        return Ok(*n);
                    }
                }
                _ => {}
            }
        }
        let (kinds, inner) = self.binders_of(t);
        let mut u = Unknowns::new(kinds);
        u.keep_fresh = self.not_only_data_regions(inner);
        let outer = std::mem::replace(&mut self.unify_upper, true);
        self.unify(inner, expected, &mut u, &mut HashSet::default());
        self.unify_upper = outer;
        self.default_regions(&mut u);
        let map = self.finish(&u, span, t)?;
        self.check_bounds(&u.kinds, &map, span)?;
        self.check_distinct(&u.kinds, &map, inner, span)?;
        self.check_finite_sizes(&u.kinds, &map, inner, span)?;
        if let Some(at) = self.inst_for.take()
            && self.record_types
            && let Some(ds) = u.kinds.iter().map(|(v, _)| map.get(v).cloned()).collect::<Option<Vec<D>>>()
        {
            self.facts.value_insts.insert(at, ds);
        }
        let inst = self.subst(inner, &map);
        self.no_hidden_knot(inner, &map, span)?;
        let inst = self.spin_for_cyclic(inner, inst, &map);
        self.no_knot(inst, span)?;
        Ok(inst)
    }

    /// Whether `t` is a list, or a pair that may be `nil`, whose elements are
    /// a binder of its own: a type only the empty list has.
    pub(crate) fn list_of_any(&self, t: TyId) -> bool {
        let (kinds, inner) = self.binders_of(t);
        match self.arena.get(self.arena.resolve(inner)) {
            Ty::Pair(a, _, _, true) => {
                matches!(self.arena.get(self.arena.resolve(*a)), Ty::Var(v) if kinds.iter().any(|(k, _)| k == v))
            }
            _ => false,
        }
    }

    /// A result `(pairof A v R)`, `v` solved to `nil` and nothing expected
    /// of it, has `v` a `(listof A R)` instead (`DONE.md` §48): the pair is
    /// new, so no alias sees its tail as `nil` alone, and `(cons 1 nil)` is
    /// a list. Each argument is checked against what its parameter then is.
    fn widen_nil_tail(&mut self, result: TyId, u: &mut Unknowns) {
        let Ty::Pair(head, tail, region, _) = self.arena.get(self.arena.resolve(result)).clone() else { return };
        let Ty::Var(v) = *self.arena.get(self.arena.resolve(tail)) else { return };
        let Some(D::Type(t)) = u.solved.get(&v) else { return };
        if !u.is_unknown(v) || !matches!(self.arena.get(self.arena.resolve(*t)), Ty::Nil) {
            return;
        }
        let head = self.subst(head, &u.solved);
        if self.mentions_unknown_type(head, u) {
            return;
        }
        let slot = self.arena.ty(Ty::Link(None));
        let pair = self.arena.ty(Ty::Pair(head, slot, region, true));
        self.arena.set_link(slot, pair);
        let list = self.subst(slot, &u.solved);
        u.solved.insert(v, D::Type(list));
    }

    /// Branches' types, each `nil` (`nil_if_any`) the type `nil`, and, if
    /// one is, each pair one that may be `nil`: their join, if they have one,
    /// is then one of them.
    pub(crate) fn join_with_nil(&mut self, ts: &[TyId]) -> Vec<TyId> {
        let ts: Vec<TyId> = ts.iter().map(|t| self.nil_if_any(*t)).collect();
        if !ts.iter().any(|t| matches!(self.arena.get(self.arena.resolve(*t)), Ty::Nil)) {
            return ts;
        }
        ts.into_iter()
            .map(|t| match self.arena.get(self.arena.resolve(t)).clone() {
                Ty::Pair(a, b, r, false) => self.arena.ty(Ty::Pair(a, b, r, true)),
                _ => t,
            })
            .collect()
    }

    /// `car` or `cdr` of a union with a pair member (a `datum`, say) takes
    /// that member apart, of several the greatest (`greatest_of`): every
    /// machine's `car` checks its argument is a pair, and traps if not, as
    /// it does on `nil` (TODO §51).
    fn partial_pair_argument(&mut self, e: ExpId, params: &[TyId], done: &mut [Synthesised], u: &mut Unknowns) {
        let car = |c: &Self| matches!(c.facts.standard_operator.get(&e), Some(s) if matches!(c.interner.name(*s), "car" | "cdr"));
        if !car(self) {
            return;
        }
        let Some(Some((t, eff))) = done.first().cloned() else { return };
        let Ty::Union(ms) = self.arena.get(self.arena.resolve(t)).clone() else { return };
        let pairs: Vec<TyId> = ms.iter().copied().filter(|m| matches!(self.arena.get(self.arena.resolve(*m)), Ty::Pair(..))).collect();
        if let Some(m) = self.greatest_of(&pairs) {
            self.unify(params[0], m, u, &mut HashSet::default());
            done[0] = Some((m, eff));
        }
    }

    /// `t`, or, if a list of any elements (`nil`), the type `nil`.
    pub(crate) fn nil_if_any(&mut self, t: TyId) -> TyId {
        if self.list_of_any(t) { self.arena.ty(Ty::Nil) } else { t }
    }

    /// Give each region binder nothing has solved a fresh region of its own;
    /// or, if it has a bound, its bound, as solved (so `(rcons p x y)`,
    /// with nothing else saying, allocates at `p`'s own region).
    fn default_regions(&mut self, u: &mut Unknowns) {
        // A place binder nothing solves is the heap: it outlives every
        // place, so allocating there is always sound; and data frozen into
        // it is what `(acyclic p)` matched against the heap's (or a
        // constant's) frozen data, which does not say which place. But a
        // `data` binder's place, which `finish` finds from its data (F13).
        for (v, k) in u.kinds.clone() {
            let data_at = |w: &DVar, j: &Kind| *j == Kind::Data && self.arena.bound(*w) == Some(Region::Var(v));
            if k == Kind::Place && !u.solved.contains_key(&v) && !u.kinds.iter().any(|(w, j)| data_at(w, j)) {
                u.solved.insert(v, D::Region(Region::Heap));
            }
        }
        for (v, k) in u.kinds.clone() {
            if k == Kind::Region
                && !u.solved.contains_key(&v)
                && let Some(b) = self.arena.bound(v)
            {
                let b = match b {
                    Region::Var(w) => match u.solved.get(&w) {
                        Some(D::Region(x)) => *x,
                        _ if u.is_unknown(w) => continue,
                        _ => b,
                    },
                    b => b,
                };
                u.solved.insert(v, D::Region(b));
            }
        }
        for (v, k) in u.kinds.clone() {
            // A bounded binder waits for its bound to be solved.
            let waits = matches!(self.arena.bound(v), Some(Region::Var(w)) if u.is_unknown(w));
            if k == Kind::Region && !u.solved.contains_key(&v) && !waits {
                // Where the `poly` only makes data there (pairs, read and
                // allocated), `acyclic`: what it makes is built and never
                // written, so a caller may give it to what takes
                // `(listof a (acyclic p))` with nothing said (Heist's
                // request, `TODO.md` §174). Else a region of its own.
                let r = if u.keep_fresh.contains(&v) { self.fresh_region(v) } else { Region::Frozen(None, true) };
                u.solved.insert(v, D::Region(r));
            }
        }
    }

    /// Each bounded region binder, as solved, won't outlive its bound, as
    /// solved; or an error saying which would.
    /// Whether regions `p` and `q` are known not to overlap: one is a
    /// `distinct` region (a binder so marked, in whose scope we are, or a
    /// `letregion`'s fresh one), or both are different constants, the heap,
    /// or different globals. Else they may be one
    /// (`docs/research/region-anti-aliasing.md`, (C)).
    pub(crate) fn regions_distinct(&self, p: Region, q: Region) -> bool {
        if p == q {
            return false;
        }
        let distinct_var = |r: Region| matches!(r, Region::Var(v) if self.arena.is_distinct(v));
        let constant = |r: Region| matches!(r, Region::Const(_) | Region::Heap | Region::Global(_));
        distinct_var(p) || distinct_var(q) || (constant(p) && constant(q))
    }

    /// Each `distinct` region binder of `kinds`, instantiated by `map`, given
    /// a region known not to overlap any other binder's, nor any region the
    /// type `inner` mentions besides its binders: Lucassen's rule
    /// (MIT/LCS/TR-408 §3.6.3), where it is asked for.
    pub(crate) fn check_distinct(&self, kinds: &[(DVar, Kind)], map: &HashMap<DVar, D>, inner: TyId, span: fixpt_read::Span) -> R<()> {
        if !kinds.iter().any(|(v, _)| self.arena.is_distinct(*v)) {
            return Ok(());
        }
        let given = |v: DVar| match map.get(&v) {
            Some(D::Region(r)) => Some(*r),
            _ => None,
        };
        let mut mentioned = HashSet::default();
        self.regions_in(inner, &mut mentioned);
        let own: HashSet<Region> = kinds.iter().map(|(v, _)| Region::Var(*v)).collect();
        let name = |v: DVar| self.interner.name(self.arena.dvar_name(v));
        for (v, _) in kinds.iter().filter(|(v, _)| self.arena.is_distinct(*v)) {
            let Some(p) = given(*v) else { continue };
            for (w, _) in kinds.iter().filter(|(w, _)| w != v) {
                if let Some(q) = given(*w)
                    && !self.regions_distinct(p, q)
                {
                    let said = if p == q {
                        format!("`{}` is distinct, and is given {}, as `{}` is", name(*v), self.show_region(p), name(*w))
                    } else {
                        format!("`{}` is distinct, and {} may be {}, given for `{}`", name(*v), self.show_region(p), self.show_region(q), name(*w))
                    };
                    return Err(FxError::at(span, said));
                }
            }
            if mentioned.iter().any(|q| !own.contains(q) && !q.is_frozen() && !self.regions_distinct(p, *q)) {
                return Err(FxError::at(
                    span,
                    format!("`{}` is distinct, and {} may be a region the procedure's type mentions", name(*v), self.show_region(p)),
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn check_bounds(&self, kinds: &[(DVar, Kind)], map: &HashMap<DVar, D>, span: fixpt_read::Span) -> R<()> {
        let region = |r: Region| match r {
            Region::Var(w) => match map.get(&w) {
                Some(D::Region(x)) => *x,
                _ => r,
            },
            r => r,
        };
        for (v, k) in kinds {
            // An effect binder with a bound takes only an effect within it,
            // the bound's binders as given (`TODO.md` §226).
            if *k == Kind::Effect
                && let Some(bound) = self.arena.effect_bound(*v).cloned()
            {
                let Some(D::Effect(given)) = map.get(v) else { continue };
                let bound = crate::check::subst_effect(&bound, map, &self.arena);
                if !self.effect_le(given, &bound) {
                    let beyond = Effect(given.0.iter().copied().filter(|a| !self.effect_le(&Effect::atom(*a), &bound)).collect());
                    let name = self.interner.name(self.arena.dvar_name(*v));
                    return Err(FxError::at(
                        span,
                        format!(
                            "`{name}` is bound within {}, and {} is not: it has {}",
                            self.show_effect(&bound),
                            self.show_effect(given),
                            self.show_effect(&beyond)
                        ),
                    ));
                }
                continue;
            }
            // A `data` binder takes only data, at its place: the heap, or
            // the place its bound says (F13).
            // A `sendable` binder takes only what may be sent to a process.
            if *k == Kind::Sendable {
                let Some(D::Type(t)) = map.get(v) else { continue };
                if let Some(why) = self.untransmissible(*t) {
                    let name = self.interner.name(self.arena.dvar_name(*v));
                    return Err(FxError::at(span, format!("`{name}` is bound as sendable, and a {} is not: {why}", self.show_ty(*t))));
                }
                continue;
            }
            if *k == Kind::Data {
                let Some(D::Type(t)) = map.get(v) else { continue };
                let name = self.interner.name(self.arena.dvar_name(*v));
                if !self.is_data(*t) {
                    return Err(FxError::at(span, format!("`{name}` is bound as data, and a {} is not data", self.show_ty(*t))));
                }
                let place = region(self.arena.bound(*v).unwrap_or(Region::Heap));
                if !self.is_data_at(*t, place) {
                    return Err(FxError::at(
                        span,
                        format!(
                            "`{name}` is bound as data at {}, and a {} is data in another place",
                            self.show_region(place),
                            self.show_ty(*t)
                        ),
                    ));
                }
                continue;
            }
            let Some(b) = self.arena.bound(*v) else { continue };
            let (r, b) = (region(Region::Var(*v)), region(b));
            if !self.arena.outlived(r, b) {
                return Err(FxError::at(
                    span,
                    format!(
                        "`{}` must not outlive `{}`, and {} could outlive {}",
                        self.interner.name(self.arena.dvar_name(*v)),
                        self.show_region(self.arena.bound(*v).expect("bounded")),
                        self.show_region(r),
                        self.show_region(b)
                    ),
                ));
            }
        }
        Ok(())
    }

    /// A region made up, named after the binder it stands for.
    fn fresh_region(&mut self, v: DVar) -> Region {
        let base = format!("@{}", self.interner.name(self.arena.dvar_name(v)));
        self.fresh_region_named(&base)
    }

    /// A region made up: a constant, `base`, the definition being checked
    /// if any, and how many it has made up (TODO §305), as the FX-26
    /// checker's `k-fresh-region`. Interned, so that a definition checked
    /// from source and one whose type a `.fasl` kept give it one name: two
    /// constants are taken not to overlap (`regions_distinct`), so one
    /// region must never be two. Two regions so made one, of definitions
    /// of one name, say, are merely less precise.
    pub(crate) fn fresh_region_named(&mut self, base: &str) -> Region {
        self.fresh_regions += 1;
        let name = match &self.fresh_scope {
            Some(d) => format!("{base}.{d}.{}", self.fresh_regions),
            None => format!("{base}.{}", self.fresh_regions),
        };
        Region::Const(self.interner.intern(&name))
    }

    fn partial_map(&self, u: &Unknowns) -> HashMap<DVar, D> {
        u.solved.clone()
    }

    /// The whole solution: every type binder solved, effects defaulting to
    /// `pure`.
    fn finish(&self, u: &Unknowns, span: fixpt_read::Span, ft: TyId) -> R<HashMap<DVar, D>> {
        let mut map = u.solved.clone();
        // A `data` binder's place nothing else says is where its data is:
        // the one place its parts are in, or the heap (F13).
        for (v, k) in &u.kinds {
            if *k == Kind::Data
                && let Some(Region::Var(p)) = self.arena.bound(*v)
                && !map.contains_key(&p)
                && u.kinds.iter().any(|(w, _)| *w == p)
                && let Some(D::Type(t)) = map.get(v)
            {
                let mut places = Vec::new();
                self.data_places(*t, &mut Default::default(), &mut places);
                match places[..] {
                    [] => {
                        map.insert(p, D::Region(Region::Heap));
                    }
                    [q] => {
                        map.insert(p, D::Region(q));
                    }
                    _ => {}
                }
            }
        }
        for (v, k) in &u.kinds {
            if map.contains_key(v) {
                continue;
            }
            match k {
                Kind::Effect => {
                    map.insert(*v, D::Effect(Effect::pure()));
                }
                // A convention nothing says is the program's.
                Kind::Conv => {
                    map.insert(*v, D::Conv(self.conv_default));
                }
                // A size nothing says is some size.
                Kind::Size => {
                    map.insert(*v, D::Size(Size::Finite));
                }
                Kind::Type | Kind::Data | Kind::Sendable | Kind::Flat | Kind::Place | Kind::Arrow(_) => {
                    return Err(FxError::at(
                        span,
                        format!(
                            "`{}` cannot be inferred for {}: nothing here says what it is. Use `proj`, or `the`",
                            self.interner.name(self.arena.dvar_name(*v)),
                            self.show_ty(ft)
                        ),
                    ));
                }
                Kind::Region => unreachable!("defaulted"),
            }
        }
        Ok(map)
    }

    /// Whether no instantiation of `pattern` could fit `actual`: they are
    /// different constructors.
    /// An argument of the wrong shape altogether, among those found: the
    /// error, naming it.
    fn shape_errors(&mut self, args: &[ExpId], params: &[TyId], done: &[Synthesised], u: &Unknowns) -> R<()> {
        for (i, a) in args.iter().enumerate() {
            if let Some((t, _)) = done[i]
                && self.wrong_shape(params[i], t)
            {
                // A list where a `nlist` is wanted, `length`'s: the
                // operation that measures a list said (kayak's, 2026-10-11).
                let hint = match (self.arena.get(params[i]), self.arena.get(t)) {
                    (Ty::NList { .. }, Ty::Pair(..)) => LIST_LENGTH_HINT,
                    _ => "",
                };
                let map = self.partial_map(u);
                let p = self.subst(params[i], &map);
                let p = self.show_open(p, u);
                return Err(FxError::at(
                    self.arena.span_of(*a),
                    format!("argument {} is a {}, where a {} is expected{hint}", i + 1, self.show_ty(t), p),
                ));
            }
        }
        Ok(())
    }

    /// Whether no instantiation of a callee's `result` could fit `want`,
    /// what the context expects, by their outermost shapes. An unknown
    /// fits anything; a pair may be told to be a `nlist`.
    fn result_misfits(&self, want: TyId, result: TyId) -> bool {
        let (w, r) = (self.arena.resolve(want), self.arena.resolve(result));
        match (self.arena.get(w), self.arena.get(r)) {
            (_, Ty::Var(_)) | (Ty::NList { .. }, Ty::Pair(..)) => false,
            _ => self.wrong_shape(w, r),
        }
    }

    /// `t` as a message shows it, each type binder not yet solved shown as
    /// `?`: what it is is not known, and its name is the callee's own.
    fn show_open(&mut self, t: TyId, u: &Unknowns) -> String {
        let hole = self.interner.intern("?");
        let hole = self.arena.ty(Ty::Base(hole));
        let open: HashMap<DVar, D> =
            u.kinds.iter().filter(|(v, k)| matches!(k, Kind::Type) && !u.solved.contains_key(v)).map(|(v, _)| (*v, D::Type(hole))).collect();
        let t = self.subst(t, &open);
        self.show_ty(t)
    }

    fn wrong_shape(&self, pattern: TyId, actual: TyId) -> bool {
        let (p, a) = (self.arena.get(pattern).clone(), self.arena.get(actual).clone());
        let (p, a) = (self.string_as_named(p.clone(), &a), self.string_as_named(a, &p));
        match (&p, &a) {
            // An application may become anything its function gives.
            (Ty::Var(_) | Ty::App { .. }, _) | (_, Ty::Void) => false,
            // A union: only if what is given is of none of its shapes.
            (Ty::Union(_), _) => match (self.shape(pattern), self.shape(actual)) {
                (Some(w), Some(g)) => w & g == 0,
                _ => false,
            },
            (Ty::Subr { .. }, _) => a.as_subr().is_none(),
            // A `nlist` is a list; a list at `acyclic`, a `nlist`.
            (Ty::Pair(..), Ty::NList { .. }) => false,
            (Ty::NList { .. }, Ty::Pair(_, _, Region::Frozen(_, true), _)) => false,
            // A `nat` is an `int`.
            (Ty::Base(_), Ty::Nat(_)) => false,
            _ => std::mem::discriminant(&p) != std::mem::discriminant(&a),
        }
    }

    /// Whether `t` mentions a binder of any kind not yet solved.
    fn mentions_any_unknown(&self, t: TyId, u: &Unknowns) -> bool {
        let open = |v: DVar| u.is_unknown(v) && !u.solved.contains_key(&v);
        let region = |r: Region| matches!(r, Region::Var(v) | Region::Frozen(Some(v), _) if open(v));
        let effect = |e: &Effect| {
            e.0.iter().any(|a| match *a {
                Atom::Var(v) => open(v),
                Atom::App(n) => self.arena.effect_apps.mentions(n, &open),
                a => a.region().is_some_and(region),
            })
        };
        // A description: whether it is open, its types onto `stack`.
        let d_hit = |d: &D, stack: &mut Vec<TyId>| match d {
            D::Type(x) | D::Fun(x) => {
                stack.push(*x);
                false
            }
            D::Region(r) => region(*r),
            D::Effect(e) => effect(e),
            D::Size(z) => matches!(z, Size::Lin { terms, .. } if terms.iter().any(|(v, _)| open(*v))),
            D::Conv(c) => matches!(c, crate::ast::Conv::Var(v) if open(*v)),
        };
        let mut seen = HashSet::default();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            let t = self.arena.resolve(t);
            if !seen.insert(t) {
                continue;
            }
            let hit = match self.arena.get(t).clone() {
                Ty::Var(v) => open(v),
                Ty::Subr { conv, effect: e, params, result, .. } => {
                    stack.extend(params);
                    stack.push(result);
                    effect(&e) || matches!(conv, Conv::Var(v) if open(v))
                }
                Ty::Poly { body, .. } => {
                    stack.push(body);
                    false
                }
                Ty::Ref(x, r) | Ty::MarkKey(x, r) | Ty::ICell(x, r) => {
                    stack.push(x);
                    region(r)
                }
                Ty::Array(x, size, r) => {
                    stack.push(x);
                    region(r) || matches!(&size, Size::Lin { terms, .. } if terms.iter().any(|(v, _)| open(*v)))
                }
                Ty::Place(r) => region(r),
                Ty::Pair(x, y, r, _) => {
                    stack.extend([x, y]);
                    region(r)
                }
                Ty::Bloblet { fields, region: r, .. } => {
                    stack.extend(fields);
                    region(r)
                }
                Ty::Product(parts, r) | Ty::Sum(parts, r) => {
                    stack.extend(parts.iter().map(|(_, t)| *t));
                    region(r)
                }
                Ty::Union(ms) | Ty::AllOf(ms) => {
                    stack.extend(ms);
                    false
                }
                Ty::Module { descs, vals, .. } => {
                    stack.extend(descs.iter().chain(&vals).map(|(_, t)| *t));
                    false
                }
                Ty::Select(..) | Ty::ParamSel(..) | Ty::MemberSel(..) => false,
                Ty::PromptTag { answer: x, payload: y, effect: e, region: r }
                | Ty::Composable { arg: x, answer: y, effect: e, region: r, .. } => {
                    stack.extend([x, y]);
                    region(r) || effect(&e)
                }
                Ty::Base(_) | Ty::Void | Ty::Nil | Ty::False | Ty::Link(_) => false,
                Ty::Nat(size) => matches!(&size, Size::Lin { terms, .. } if terms.iter().any(|(v, _)| open(*v))),
                Ty::NList { elem, size, region: r } => {
                    stack.push(elem);
                    region(r) || matches!(&size, Size::Lin { terms, .. } if terms.iter().any(|(v, _)| open(*v)))
                }
                Ty::Named { args, .. } => args.iter().fold(false, |hit, d| d_hit(d, &mut stack) || hit),
                Ty::App { fun, args } => {
                    stack.push(fun);
                    args.iter().fold(false, |hit, d| d_hit(d, &mut stack) || hit)
                }
                Ty::Lam { body, .. } => d_hit(&body, &mut stack),
            };
            if hit {
                return true;
            }
        }
        false
    }

    /// The type binders whose bounds have not met, of those `u` has bounds
    /// for: neither fixed, nor at least and at most one type.
    fn unsettled(&mut self, u: &Unknowns) -> HashSet<DVar> {
        let mut out = HashSet::default();
        for (v, b) in &u.bounds {
            if u.bounded(*v).is_none() {
                continue;
            }
            let met = match (b.lower, b.upper) {
                (Some(l), Some(h)) => self.subtype(h, l),
                _ => false,
            };
            if !met {
                out.insert(*v);
            }
        }
        out
    }

    /// Argument `a`, of parameter type `param`, which is `p` as solved so
    /// far: checked against `p`, its type and effect. Where `param` mentions
    /// a type binder whose bounds have not met, what the argument is bounds
    /// it too, rather than being told (`TODO.md` §66): a variable says its
    /// own type; a call, checked against the binders' upper bounds where
    /// they have them (else what they are so far), its own result there;
    /// anything else, checked so, is what it was checked against.
    fn bounded_argument(&mut self, a: ExpId, param: TyId, p: TyId, u: &mut Unknowns) -> R<(TyId, Effect)> {
        let open = self.unsettled(u);
        let mut seen = crate::ast::TySet::default();
        if !self.walk_vars(param, &mut seen, &mut |v| open.contains(&v)) {
            let eff = self.check(a, p)?;
            return Ok((p, eff));
        }
        // A binder at least a sum, and bounded no other way: what the
        // argument is raises it to the two's join (`branch_join`), as an
        // `if`'s branches join, so that `(list (sum #:a 1) (sum #:b "x"))`
        // is a list of the one sum. With no join, it stays, and the
        // argument is refused at the end, as before.
        if let Some(lower) = self.sum_lower_only(param, u) {
            let (t, eff) = self.synth(a)?;
            let raised = self.branch_join(lower, t, 0).unwrap_or(t);
            self.unify(param, raised, u, &mut HashSet::default());
            return Ok((t, eff));
        }
        // A variable's type is its own; a call, told what it is, is told
        // its regions too (`(cons 1 2)` where a key at `@heap` is wanted).
        let by_itself = match *self.arena.exp_at(a) {
            Exp::Var(s) => self.lookup(s).is_some_and(|t| !matches!(self.arena.get(t), Ty::Poly { .. })),
            _ => false,
        };
        if by_itself {
            let (t, eff) = self.synth(a)?;
            self.unify(param, t, u, &mut HashSet::default());
            return Ok((t, eff));
        }
        // Checked against the upper bounds, where there are some.
        let mut at_most = u.solved.clone();
        for v in &open {
            if let Some(h) = u.bounds[v].upper {
                at_most.insert(*v, D::Type(h));
            }
        }
        let p = self.subst(param, &at_most);
        self.checked_call = None;
        let eff = self.check(a, p)?;
        let t = match self.checked_call.take() {
            Some((e, t)) if e == a => t,
            _ => p,
        };
        self.unify(param, t, u, &mut HashSet::default());
        Ok((t, eff))
    }

    /// Where `param` is a type binder bounded only from below, by a sum:
    /// that sum (`check-synth.fx`'s `k-sum-lower-only`).
    fn sum_lower_only(&self, param: TyId, u: &Unknowns) -> Option<TyId> {
        let Ty::Var(v) = *self.arena.get(self.arena.resolve(param)) else { return None };
        let b = u.bounds.get(&v)?;
        let lower = b.lower.filter(|_| b.upper.is_none() && b.exact.is_none())?;
        matches!(self.arena.get(self.arena.resolve(lower)), Ty::Sum(..)).then_some(lower)
    }

    /// The region variables `t` uses other than as a pair's region, or in an
    /// effect other than `alloc` and `read`: a `ref`'s, an array's, a
    /// bloblet's, a continuation's, one written. Those stay fresh where
    /// nothing solves them (`default_regions`); a continuation's must, to be
    /// masked, and a `ref`'s, for what the compilers know of it (`no-escape`).
    fn not_only_data_regions(&self, t: TyId) -> HashSet<DVar> {
        fn eff(e: &Effect, out: &mut HashSet<DVar>) {
            for a in &e.0 {
                match a {
                    Atom::Alloc(_) | Atom::Read(_) => {}
                    Atom::Write(Region::Var(v)) | Atom::Goto(Region::Var(v)) | Atom::Comefrom(Region::Var(v))
                    | Atom::Await(Region::Var(v)) | Atom::Init(Region::Var(v)) | Atom::Send(Region::Var(v))
                    | Atom::Receive(Region::Var(v)) => {
                        out.insert(*v);
                    }
                    _ => {}
                }
            }
        }
        fn reg(r: Region, out: &mut HashSet<DVar>) {
            if let Region::Var(v) = r {
                out.insert(v);
            }
        }
        fn ds(c: &Checker, args: &[D], seen: &mut crate::ast::TySet, out: &mut HashSet<DVar>) {
            for d in args {
                match d {
                    D::Type(x) | D::Fun(x) => walk(c, *x, seen, out),
                    D::Effect(e) => eff(e, out),
                    D::Region(r) => reg(*r, out),
                    _ => {}
                }
            }
        }
        fn walk(c: &Checker, t: TyId, seen: &mut crate::ast::TySet, out: &mut HashSet<DVar>) {
            let t = c.arena.resolve(t);
            if !seen.insert(t) {
                return;
            }
            match c.arena.get(t).clone() {
                Ty::Subr { effect, params, result, .. } => {
                    eff(&effect, out);
                    params.iter().for_each(|p| walk(c, *p, seen, out));
                    walk(c, result, seen, out)
                }
                Ty::Poly { body, .. } => walk(c, body, seen, out),
                Ty::Ref(a, r) | Ty::MarkKey(a, r) | Ty::Array(a, _, r) | Ty::ICell(a, r) => {
                    reg(r, out);
                    walk(c, a, seen, out)
                }
                Ty::Bloblet { fields, region, .. } => {
                    reg(region, out);
                    fields.iter().for_each(|f| walk(c, *f, seen, out))
                }
                Ty::Product(parts, _) | Ty::Sum(parts, _) => parts.iter().for_each(|(_, t)| walk(c, *t, seen, out)),
                Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().for_each(|t| walk(c, *t, seen, out)),
                Ty::Pair(a, b, _, _) => {
                    walk(c, a, seen, out);
                    walk(c, b, seen, out)
                }
                Ty::PromptTag { answer, payload, effect, region } => {
                    eff(&effect, out);
                    reg(region, out);
                    walk(c, answer, seen, out);
                    walk(c, payload, seen, out)
                }
                Ty::Composable { arg, answer, effect, region, .. } => {
                    eff(&effect, out);
                    reg(region, out);
                    walk(c, arg, seen, out);
                    walk(c, answer, seen, out)
                }
                Ty::Module { descs, vals, .. } => descs.iter().chain(&vals).for_each(|(_, t)| walk(c, *t, seen, out)),
                Ty::Named { args, .. } => ds(c, &args, seen, out),
                Ty::App { fun, args } => {
                    walk(c, fun, seen, out);
                    ds(c, &args, seen, out)
                }
                Ty::Lam { body, .. } => ds(c, std::slice::from_ref(&body), seen, out),
                Ty::NList { elem, .. } => walk(c, elem, seen, out),
                _ => {}
            }
        }
        let mut out = HashSet::default();
        walk(self, t, &mut Default::default(), &mut out);
        out
    }

    fn mentions_unknown_type(&self, t: TyId, u: &Unknowns) -> bool {
        let mut seen = crate::ast::TySet::default();
        self.walk_vars(t, &mut seen, &mut |v| u.is_unknown(v) && !u.solved.contains_key(&v))
    }

    fn walk_vars(&self, t: TyId, seen: &mut crate::ast::TySet, hit: &mut dyn FnMut(DVar) -> bool) -> bool {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return false;
        }
        match self.arena.get(t).clone() {
            Ty::Var(v) => hit(v),
            Ty::Subr { params, result, .. } => {
                params.iter().any(|p| self.walk_vars(*p, seen, hit)) || self.walk_vars(result, seen, hit)
            }
            Ty::Poly { body, .. } => self.walk_vars(body, seen, hit),
            Ty::Ref(a, _) | Ty::MarkKey(a, _) | Ty::Array(a, _, _) | Ty::ICell(a, _) => self.walk_vars(a, seen, hit),
            Ty::Bloblet { fields, .. } => fields.iter().any(|f| self.walk_vars(*f, seen, hit)),
            Ty::Product(parts, _) | Ty::Sum(parts, _) => parts.iter().any(|(_, t)| self.walk_vars(*t, seen, hit)),
            Ty::Union(ms) | Ty::AllOf(ms) => ms.iter().any(|t| self.walk_vars(*t, seen, hit)),
            Ty::Pair(a, b, _, _)
            | Ty::PromptTag { answer: a, payload: b, .. }
            | Ty::Composable { arg: a, answer: b, .. } => self.walk_vars(a, seen, hit) || self.walk_vars(b, seen, hit),
            Ty::Base(_) | Ty::Nat(_) | Ty::Void | Ty::Nil | Ty::False | Ty::Link(_) | Ty::Place(_) | Ty::Select(..) | Ty::ParamSel(..) | Ty::MemberSel(..) => false,
            Ty::Module { descs, vals, .. } => descs.iter().chain(&vals).any(|(_, t)| self.walk_vars(*t, seen, hit)),
            Ty::Named { args, .. } => args.iter().any(|d| matches!(d, D::Type(x) | D::Fun(x) if self.walk_vars(*x, seen, hit))),
            Ty::App { fun, args } => {
                self.walk_vars(fun, seen, hit) || args.iter().any(|d| matches!(d, D::Type(x) | D::Fun(x) if self.walk_vars(*x, seen, hit)))
            }
            Ty::Lam { body, .. } => matches!(body, D::Type(x) | D::Fun(x) if self.walk_vars(x, seen, hit)),
            Ty::NList { elem, .. } => self.walk_vars(elem, seen, hit),
        }
    }

    // ------------------------------------------------------------- matching

    /// Solve binders in `pattern` so that `actual` fits it. Never fails:
    /// whatever cannot be matched is left for the subtype check that follows
    /// to report, in the program's terms.
    fn unify(&mut self, pattern: TyId, actual: TyId, u: &mut Unknowns, trail: &mut HashSet<(TyId, TyId)>) {
        let (p, a) = (self.arena.resolve(pattern), self.arena.resolve(actual));
        if !trail.insert((p, a)) {
            return;
        }
        let (pt, at) = (self.arena.get(p).clone(), self.arena.get(a).clone());
        let (pt, at) = (self.string_as_named(pt.clone(), &at), self.string_as_named(at, &pt));
        if matches!(at, Ty::Void) && !matches!(pt, Ty::Var(v) if u.is_unknown(v) && !u.solved.contains_key(&v)) {
            // The bottom type fits anything, so it says nothing about what
            // fits — unless nothing else will: a binder only a `void` can
            // solve, such as the result of a loop that never returns.
            return;
        }
        match (pt, at) {
            (Ty::Var(v), _) if u.is_unknown(v) => {
                if !matches!(u.solved.get(&v), None | Some(D::Type(_))) {
                    return;
                }
                let mut b = u.bounds.get(&v).cloned().unwrap_or_default();
                let related = |c: &mut Self, x: TyId, y: TyId| c.subtype(x, y) || c.subtype(y, x);
                if self.unify_exact {
                    // Invariant: what it meets there, where two are said
                    // (an argument's element over the expected type's: a
                    // non-`nil` pair where the context says one may be
                    // `nil`).
                    b.exact = Some(match b.exact {
                        Some(prev) if prev == a || !related(self, a, prev) => prev,
                        _ => a,
                    });
                } else if self.unify_upper {
                    // At most both: the smaller.
                    b.upper = Some(match b.upper {
                        Some(prev) if !self.subtype(a, prev) => prev,
                        _ => a,
                    });
                } else {
                    // At least both: the larger.
                    b.lower = Some(match b.lower {
                        Some(prev) if self.subtype(a, prev) || !self.subtype(prev, a) => prev,
                        _ => a,
                    });
                }
                let chosen = b.exact.or(b.lower).or(b.upper).expect("a bound");
                u.solved.insert(v, D::Type(chosen));
                u.bounds.insert(v, b);
            }
            // A union expected: the member whose shapes hold the pattern's
            // (a `cons` where a list or an `int` is wanted, its pair); of
            // several (an `anyof`'s may overlap), the greatest, if one is.
            (ref q, Ty::Union(aa)) if !matches!(q, Ty::Union(_)) => {
                let Some(ps) = self.shape(p).filter(|s| *s != 0) else { return };
                let holding: Vec<TyId> = aa.iter().copied().filter(|y| self.shape(*y).is_some_and(|s| s & ps == ps)).collect();
                if let Some(y) = self.greatest_of(&holding) {
                    self.unify(p, y, u, trail);
                }
            }
            (Ty::Subr { conv: pc, effect: pe, params: pp, result: pr, .. }, at) => {
                let Some((ae, ap, ar)) = at.as_subr() else { return };
                if let Ty::Subr { conv: ac, .. } = at {
                    self.unify_conv(pc, ac, u);
                }
                if pp.len() != ap.len() {
                    return;
                }
                // A parameter is contravariant: what bounds a binder from
                // below there bounds it from above, and the other way.
                self.unify_upper = !self.unify_upper;
                for (x, y) in pp.iter().zip(&ap) {
                    self.unify(*x, *y, u, trail);
                }
                self.unify_upper = !self.unify_upper;
                self.unify(pr, ar, u, trail);
                self.unify_effect(&pe, &ae, u);
            }
            // Mutable, so invariant, as a pair's contents are: what it meets.
            (Ty::Ref(x, r), Ty::Ref(y, s))
            | (Ty::MarkKey(x, r), Ty::MarkKey(y, s))
            | (Ty::ICell(x, r), Ty::ICell(y, s)) => {
                self.unify_region(r, s, u);
                let outer = std::mem::replace(&mut self.unify_exact, true);
                self.unify(x, y, u, trail);
                self.unify_exact = outer;
            }
            (Ty::Place(r), Ty::Place(s)) => self.unify_region(r, s, u),
            (Ty::Pair(x1, x2, r, _), Ty::Pair(y1, y2, s, _)) => {
                self.unify_region(r, s, u);
                let outer = std::mem::replace(&mut self.unify_exact, true);
                self.unify(x1, y1, u, trail);
                self.unify(x2, y2, u, trail);
                self.unify_exact = outer;
            }
            // Members by shape: of those with a member's shape, the
            // greatest, if one is.
            (Ty::Union(pp), at) => {
                let lone = !matches!(at, Ty::Union(_));
                let actual: Vec<TyId> = match at {
                    Ty::Union(aa) => aa,
                    _ => vec![a],
                };
                for x in &pp {
                    let same: Vec<TyId> = actual.iter().copied().filter(|y| self.shape(*y).is_some() && self.shape(*y) == self.shape(*x)).collect();
                    if let Some(y) = self.greatest_of(&same) {
                        self.unify(*x, y, u, trail);
                    }
                }
                // One actual of no member's shapes, but within one's (a pair
                // where a member is a list, `nil` or a pair): that member, as
                // a union actual meets a pattern of its member's shapes above
                // (`TODO.md` §321: a pair of data at `@r` where `(datumof r)`
                // is wanted).
                if lone
                    && let Some(s) = self.shape(a).filter(|s| *s != 0)
                    && !pp.iter().any(|x| self.shape(*x) == Some(s))
                {
                    let holding: Vec<TyId> = pp.iter().copied().filter(|x| self.shape(*x).is_some_and(|t| t & s == s)).collect();
                    if let Some(x) = self.greatest_of(&holding) {
                        self.unify(x, a, u, trail);
                    }
                }
            }
            (Ty::Product(pp, r), Ty::Product(pa, s)) | (Ty::Sum(pp, r), Ty::Sum(pa, s)) => {
                self.unify_region(r, s, u);
                for (l, x) in &pp {
                    if let Some((_, y)) = pa.iter().find(|(m, _)| m == l) {
                        self.unify(*x, *y, u, trail);
                    }
                }
            }
            // The fields the pattern lists, of an actual bloblet of at least
            // as many (a bloblet type lists at least its fields).
            (Ty::Bloblet { fields: fp, region: r, .. }, Ty::Bloblet { fields: fa, region: s, .. }) if fp.len() <= fa.len() => {
                self.unify_region(r, s, u);
                for (x, y) in fp.iter().zip(&fa) {
                    self.unify(*x, *y, u, trail);
                }
            }
            (
                Ty::PromptTag { answer: a1, payload: h1, effect: d1, region: r1 },
                Ty::PromptTag { answer: a2, payload: h2, effect: d2, region: r2 },
            )
            | (
                Ty::Composable { arg: h1, answer: a1, effect: d1, region: r1, .. },
                Ty::Composable { arg: h2, answer: a2, effect: d2, region: r2, .. },
            ) => {
                self.unify_region(r1, r2, u);
                self.unify(a1, a2, u, trail);
                self.unify(h1, h2, u, trail);
                self.unify_effect(&d1, &d2, u);
            }
            (Ty::NList { elem: x, size: m, region: r }, Ty::NList { elem: y, size: n, region: s }) => {
                self.unify_region(r, s, u);
                self.unify(x, y, u, trail);
                self.unify_size(&m, &n, u);
            }
            (Ty::Nat(m), Ty::Nat(n)) => self.unify_size(&m, &n, u),
            (Ty::Array(x, m, r), Ty::Array(y, n, s)) => {
                self.unify_region(r, s, u);
                let outer = std::mem::replace(&mut self.unify_exact, true);
                self.unify(x, y, u, trail);
                self.unify_exact = outer;
                self.unify_size(&m, &n, u);
            }
            // A list at `acyclic` is a `nlist` of some length (`Checker::sub`),
            // so `length` takes one (kayak's, 2026-10-11).
            (Ty::NList { elem: x, size: m, region: r }, Ty::Pair(y, _, s, _)) if matches!(s, Region::Frozen(_, true)) => {
                self.unify_region(r, s, u);
                self.unify(x, y, u, trail);
                self.unify_size(&m, &Size::Finite, u);
            }
            (Ty::Pair(x, t2, r, _), Ty::NList { elem: y, size, region: s }) => {
                self.unify_region(r, s, u);
                self.unify(x, y, u, trail);
                let tail = match size {
                    Size::Finite => a,
                    _ => self.arena.ty(Ty::NList { elem: y, size: self.tail_size(&size), region: s }),
                };
                self.unify(t2, tail, u, trail);
            }
            (Ty::Named { which: g, args: xs }, Ty::Named { which: h, args: ys }) if g == h => self.unify_ds(&xs, &ys, u, trail),
            // A view wanted, a whole buffer given (`TODO.md` §310): the
            // same arguments.
            (Ty::Named { which: g, args: xs }, Ty::Named { which: h, args: ys }) if crate::check::VIEWS.contains(&(h, g)) => {
                self.unify_ds(&xs, &ys, u, trail)
            }
            // A function applied, against another applied to as many: the
            // function, if it is a binder still to be found, is the other's;
            // what each was given, matched. Nothing else is solved for: a
            // function binder applied, against any other type, waits for
            // `proj` or `the` (FX-91's choice, and Jones's).
            (Ty::App { fun: f, args: xs }, Ty::App { fun: g, args: ys }) if xs.len() == ys.len() => {
                if let Ty::Var(v) = self.arena.get(f).clone()
                    && u.is_unknown(v)
                    && !u.solved.contains_key(&v)
                {
                    u.solved.insert(v, D::Fun(g));
                }
                self.unify_ds(&xs, &ys, u, trail);
            }
            // The same against a generative type applied: the function is
            // the generative type's, given what it is given.
            (Ty::App { fun: f, args: xs }, Ty::Named { which, args: ys }) if xs.len() == ys.len() => {
                if let Ty::Var(v) = self.arena.get(f).clone()
                    && u.is_unknown(v)
                    && !u.solved.contains_key(&v)
                    && let Some(g) = self.generative_fun(which, self.arena.dvar_kind(v))
                {
                    u.solved.insert(v, D::Fun(g));
                }
                self.unify_ds(&xs, &ys, u, trail);
            }
            _ => {}
        }
    }

    /// Descriptions matched pairwise, as `unify` matches types.
    fn unify_ds(&mut self, xs: &[D], ys: &[D], u: &mut Unknowns, trail: &mut HashSet<(TyId, TyId)>) {
        for (x, y) in xs.iter().zip(ys) {
            match (x, y) {
                (D::Type(x), D::Type(y)) => self.unify(*x, *y, u, trail),
                (D::Region(r), D::Region(s)) => self.unify_region(*r, *s, u),
                (D::Effect(d), D::Effect(e)) => self.unify_effect(d, e, u),
                (D::Conv(c), D::Conv(d)) => self.unify_conv(*c, *d, u),
                // A size given a generative type: a flat array's length
                // (`TODO.md` §77).
                (D::Size(m), D::Size(n)) => self.unify_size(m, n, u),
                (D::Fun(f), D::Fun(g)) => {
                    if let Ty::Var(v) = self.arena.get(*f).clone()
                        && u.is_unknown(v)
                        && !u.solved.contains_key(&v)
                    {
                        u.solved.insert(v, D::Fun(*g));
                    }
                }
                _ => {}
            }
        }
    }

    /// A convention binder takes the actual's convention, if nothing has
    /// yet; `native` for one of the other state, a binder being of the
    /// program's own (the procedure then converted: `conversion`).
    fn unify_conv(&self, pattern: Conv, actual: Conv, u: &mut Unknowns) {
        if let Conv::Var(v) = pattern
            && u.is_unknown(v)
            && !u.solved.contains_key(&v)
        {
            u.solved.insert(v, D::Conv(if actual == Conv::Held { Conv::Native } else { actual }));
        }
    }

    /// Solve a size binder: a pattern `v + k` against a size `s` gives
    /// `v = s - k` (`finite` stays `finite`).
    fn unify_size(&self, p: &Size, a: &Size, u: &mut Unknowns) {
        let Size::Lin { k, terms } = p else { return };
        let [(v, 1)] = terms[..] else { return };
        if u.is_unknown(v) && !u.solved.contains_key(&v) {
            u.solved.insert(v, D::Size(a.plus(-*k)));
        }
    }

    fn unify_region(&self, p: Region, a: Region, u: &mut Unknowns) {
        if let Region::Var(v) = p
            && u.is_unknown(v)
            && !u.solved.contains_key(&v)
        {
            u.solved.insert(v, D::Region(a));
        }
        // A place frozen into, `(acyclic p)` or `(const p)`: the place is
        // the actual's, where that is a place variable's.
        if let Region::Frozen(Some(v), _) = p
            && u.is_unknown(v)
            && !u.solved.contains_key(&v)
        {
            match a {
                Region::Frozen(Some(q), _) => {
                    u.solved.insert(v, D::Region(Region::Var(q)));
                }
                // Data frozen into the heap, or into a constant's place,
                // which is the heap's (`(place-of @c)`): it does not say
                // which place, so an argument may (`default_regions`).
                Region::Frozen(None, _) => {}
                _ => {}
            }
        }
    }

    /// An effect binder in `pattern` takes all of `actual`: the least it can
    /// be for `actual` to fit, since effects combine by union. Regions named
    /// in the pattern's atoms are matched against the actual's atoms of the
    /// same kind when there is exactly one to match.
    fn unify_effect(&self, pattern: &Effect, actual: &Effect, u: &mut Unknowns) {
        for atom in &pattern.0 {
            match *atom {
                Atom::Var(v) if u.is_unknown(v) => {
                    let prev = match u.solved.get(&v) {
                        Some(D::Effect(e)) => e.clone(),
                        _ => Effect::pure(),
                    };
                    u.solved.insert(v, D::Effect(prev.union(actual)));
                }
                a => {
                    let Some(Region::Var(v)) = a.region() else { continue };
                    if !u.is_unknown(v) || u.solved.contains_key(&v) {
                        continue;
                    }
                    let same_kind: Vec<Region> = actual
                        .0
                        .iter()
                        .filter(|b| std::mem::discriminant(*b) == std::mem::discriminant(&a))
                        .filter_map(|b| b.region())
                        .collect();
                    if let [only] = same_kind[..] {
                        u.solved.insert(v, D::Region(only));
                    }
                }
            }
        }
    }
}

/// The form a program wrote whose call to the standard operation `op` a
/// rule checks (`note_staged`, `note_reified`): what a message names. Said,
/// not made of `op`'s spelling (`TODO.md` §366).
fn form_of(op: &str) -> &'static str {
    match op {
        "%stage" => "stage",
        "§session-check" => "session-check",
        "§reify-effect" => "reify-effect",
        "§reify-region" => "reify-region",
        "§reify-type" => "reify-type",
        _ => unreachable!("not a staging or evidence operation: {op}"),
    }
}
