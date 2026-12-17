//! The middle phase's procedure table (`docs/research/compiler-middle-phase.md`,
//! step 2): before a top-level form is compiled, each lambda it makes, and
//! each `letrec`'s lifting, decided by a walk of its own: what a lambda's
//! closure captures, its own name, and whether a `letrec` is lifted, with
//! the names each member then takes first. The walk keeps the stack
//! compiler's scoping, arm for arm, in environments whose places are only
//! their kinds (a slot, a free value, a sibling not made yet, a loop, a
//! lifted procedure); the decisions are the compiler's own (`captured`,
//! `lift_plan`, `loops_only`). Lambdas only register code compiles (an
//! inlined body, a specialized copy) are not in it: their context is not
//! the tree's (step 3).

use super::{Compiler, Env, Lift, Loc};
use crate::ast::{ArmBind, Exp, ExpId, ModItem};
use fixpt_heap::Value;
use fixpt_read::Sym;
use fixpt_hash::HashMap;

/// A lambda as the walk decided it: its parameters, the name it is bound to
/// in its `letrec` or module, and the names its closure captures, in order.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Planned {
    pub params: Vec<Sym>,
    pub own: Option<Sym>,
    pub fv: Vec<Sym>,
}

/// A form's procedures, by their bodies and their parameters; and each
/// `letrec`'s lifting (as `lifted` keeps it): the names each member takes
/// first, or none if it is not lifted. By expression, as the FX-26
/// compiler's `c-plan-procs` keys them by identity (`k-at`).
#[derive(Default)]
pub(crate) struct Plan {
    pub procs: HashMap<(ExpId, Vec<Sym>), Planned>,
    pub lifts: HashMap<ExpId, Option<Vec<Vec<Sym>>>>,
    /// Each call of a global (step 3): what register code
    /// may do with it.
    pub calls: HashMap<ExpId, Called>,
    /// The bodies its calls inline, each planned as register code compiles
    /// it there (3b), by `inlines`'s index: once for every call of it here,
    /// what it decides depending on the callee and the path to it, not on
    /// the call.
    pub inlined: HashMap<usize, Plan>,
    /// The specialized copies its calls make (3b), by `specials`'s index
    /// and the lambda's body: each planned as register code compiles it,
    /// the lambda's body in it (`lam`).
    pub copies: HashMap<(usize, ExpId), Plan>,
    /// The same keys, in the order the walk met them: the order the copies
    /// are made in (step 4).
    pub copy_order: Vec<(usize, ExpId)>,
    /// In a copy's plan: the lambda's body, as it is inlined where the
    /// parameter is called (`r_spec_lambda`).
    pub lam: Option<Box<Plan>>,
    /// In a copy's plan: what the copy is made for (step 4).
    pub made_at: Option<CopyAt>,
}

/// What a specialized copy is made for, as `r_specialize` would find it:
/// the lambda, the procedure's global, the names the lambda's closure
/// captures, and the globals it sees.
#[derive(Clone, Debug)]
pub(crate) struct CopyAt {
    pub lam: ExpId,
    pub cell: Value,
    pub fv: Vec<Sym>,
    pub genv: Option<usize>,
}

/// A step on the way from a form's plan to where register code is (3b):
/// into an inlined body, `inlines`'s index; into a specialized copy, as
/// `Plan::copies` keys it; into the lambda's body in a copy.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Step {
    Inline(usize),
    Copy(usize, ExpId),
    Lam,
}

/// A call of a global, as planned: the small procedure it may be inlined
/// as (`inlines`'s index), and the procedure it may be specialized as with
/// the lambda argument (`specials`'s index, and the lambda).
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Called {
    pub inline: Option<usize>,
    pub special: Option<(usize, ExpId)>,
}

/// A slot, as the walk's environments say where a name is: only its kind
/// counts.
const SLOT: Loc = Loc::Slot(0);

impl Compiler<'_> {
    /// The plan of top-level form `x`, compiled next, in no environment.
    /// The lifted procedures it would make are counted as the compile will
    /// make them, and forgotten after.
    pub(crate) fn plan_top(&mut self, x: ExpId) -> Plan {
        // A module's members are inlined in its own form only.
        self.inlines.retain(|i| !i.member);
        self.member_calls.clear();
        let mut plan = Plan::default();
        let lifts = self.lifts.len();
        self.plan_exp(x, &Vec::new(), false, &mut plan);
        self.lifts.truncate(lifts);
        plan
    }

    fn plan_exps(&mut self, xs: &[ExpId], e: &Env, plan: &mut Plan) {
        for x in xs {
            self.plan_exp(*x, e, false, plan);
        }
    }

    /// As `exp`: a conversion or a reshaping compiles the value as it is,
    /// not in tail position.
    fn plan_exp(&mut self, x: ExpId, e: &Env, tail: bool, plan: &mut Plan) {
        let tail = tail && self.c.facts.conversion_code(x).is_none() && !self.c.facts.reshaped.contains_key(&x);
        match self.exp_at(x).clone() {
            Exp::Var(_) | Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => {}
            Exp::Lambda { params, body } => {
                let ps: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                self.plan_lambda(&ps, body, e, None, plan);
            }
            Exp::RLambda { region, lambda } => {
                self.plan_exp(region, e, false, plan);
                let Exp::Lambda { params, body } = self.exp_at(lambda).clone() else { return };
                let ps: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                self.plan_lambda(&ps, body, e, None, plan);
            }
            Exp::App { fun, args } if let Some((ps, lbody)) = self.applied_lambda(fun, args.len()) => {
                let bindings: Vec<(Sym, ExpId)> = ps.into_iter().zip(args.iter().copied()).collect();
                self.plan_let(&bindings, lbody, e, tail, plan);
            }
            Exp::App { fun, args } => {
                self.plan_call(x, fun, &args, e, plan);
                self.plan_exps(&args, e, plan);
                // A standard operation's name, or a lifted procedure's, is
                // not compiled as a value.
                let compiled = match self.exp_at(fun) {
                    Exp::Var(n) => !matches!(self.where_is(e, *n), None | Some(Loc::Lifted(_))),
                    _ => true,
                };
                if compiled {
                    self.plan_exp(fun, e, false, plan);
                }
            }
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => {
                self.plan_exp(body, e, tail, plan)
            }
            Exp::LetRegion { form, region, body } => {
                if form.enter().is_none() {
                    return self.plan_exp(body, e, tail, plan);
                }
                let mut inner = e.clone();
                inner.push((self.c.arena.dvar_name(region), SLOT));
                self.plan_exp(body, &inner, false, plan);
            }
            Exp::If { test, then, els } => {
                self.plan_exp(test, e, false, plan);
                self.plan_exp(then, e, tail, plan);
                self.plan_exp(els, e, tail, plan);
            }
            Exp::Let { bindings, body } => self.plan_let(&bindings, body, e, tail, plan),
            Exp::Letrec { bindings, body } => {
                let key = x;
                match self.lift_plan(&bindings, body, e, tail) {
                    Some((lams, added)) => {
                        // Each member's closure counted, as `lift` makes them.
                        let mut ks = Vec::new();
                        for a in &added {
                            self.lifts.push(Lift { closure: Value::FALSE, added: a.clone() });
                            ks.push(self.lifts.len() - 1);
                        }
                        plan.lifts.insert(key, Some(added.clone()));
                        let mut known: Env = e.iter().filter(|(_, l)| matches!(l, Loc::Lifted(_))).copied().collect();
                        known.extend(bindings.iter().zip(&ks).map(|((g, _, _), k)| (*g, Loc::Lifted(*k))));
                        for (i, (name, _, _)) in bindings.iter().enumerate() {
                            let (ps, lbody) = &lams[i];
                            let mut all = added[i].clone();
                            all.extend(ps.iter().copied());
                            let own = self.loops_only(*lbody, *name, ps.len(), true).then_some(*name);
                            self.plan_lambda(&all, *lbody, &known, own, plan);
                        }
                        let mut inner = e.clone();
                        inner.extend(bindings.iter().zip(&ks).map(|((g, _, _), k)| (*g, Loc::Lifted(*k))));
                        self.plan_exp(body, &inner, tail, plan);
                    }
                    None => {
                        plan.lifts.insert(key, None);
                        for (i, (name, _, init)) in bindings.iter().enumerate() {
                            let Some((ps, lbody, region)) = self.lambda_of(*init) else { continue };
                            let mut own = e.clone();
                            for (k, (g, _, _)) in bindings.iter().enumerate() {
                                let loops = k == i && self.loops_only(lbody, *g, ps.len(), true);
                                own.push((*g, if loops { Loc::Loop } else { Loc::Pending(0) }));
                            }
                            if let Some(r) = region {
                                self.plan_exp(r, &own, false, plan);
                            }
                            self.plan_lambda(&ps, lbody, &own, Some(*name), plan);
                        }
                        let mut inner = e.clone();
                        inner.extend(bindings.iter().map(|(g, _, _)| (*g, SLOT)));
                        self.plan_exp(body, &inner, tail, plan);
                    }
                }
            }
            Exp::Module(items) => self.plan_module(&items, e, plan),
            Exp::With { body, .. } if self.included_withs.contains(&x) => self.plan_exp(body, e, tail, plan),
            Exp::With { module: _, body } => {
                let names = self.c.facts.with_vals.get(&x).cloned().unwrap_or_default();
                let mut inner = e.clone();
                inner.extend(names.iter().map(|(n, _)| (*n, SLOT)));
                self.plan_exp(body, &inner, tail, plan);
            }
            Exp::Begin(items) => {
                if let Some((last, rest)) = items.split_last() {
                    self.plan_exps(rest, e, plan);
                    self.plan_exp(*last, e, tail, plan);
                }
            }
            Exp::Prompt { tag, body, handler } => {
                self.plan_exp(tag, e, false, plan);
                self.plan_exp(handler, e, false, plan);
                self.plan_lambda(&[], body, e, None, plan);
            }
            Exp::Bloblet { args, .. } => self.plan_exps(&args, e, plan),
            Exp::Product(fields) => {
                for (_, f) in fields {
                    self.plan_exp(f, e, false, plan);
                }
            }
            Exp::Extract(p, _) => self.plan_exp(p, e, false, plan),
            Exp::Sum(_, v) => self.plan_exp(v, e, false, plan),
            Exp::TagCase { scrutinee, arms, els } => {
                self.plan_exp(scrutinee, e, false, plan);
                for arm in &arms {
                    let mut bound = e.clone();
                    match &arm.bind {
                        ArmBind::Value(x) => bound.push((*x, SLOT)),
                        ArmBind::Fields(xs) => bound.extend(xs.iter().map(|x| (*x, SLOT))),
                    }
                    self.plan_exp(arm.body, &bound, tail, plan);
                }
                if let Some((y, body)) = els {
                    let mut inner = e.clone();
                    inner.push((y, SLOT));
                    self.plan_exp(body, &inner, tail, plan);
                }
            }
        }
    }

    /// A call of a global (step 3), as `r_inlined` and `r_specialized` see
    /// it: the small procedure of its name and arity, if one may be inlined;
    /// the procedure of its name and arity that may be specialized, if the
    /// argument at its parameter is a lambda small enough, taking as many
    /// arguments as it is called with.
    fn plan_call(&mut self, x: ExpId, fun: ExpId, args: &[ExpId], e: &Env, plan: &mut Plan) {
        let Exp::Var(name) = *self.exp_at(fun) else { return };
        // A module's member, called by another (`note_members`).
        if let Some(&k) = self.member_calls.get(&x) {
            let inline = Some(k).filter(|_| !self.plan_inlining.contains(&name));
            plan.calls.insert(x, Called { inline, special: None });
            if let Some(k) = inline
                && !plan.inlined.contains_key(&k)
            {
                let sub = self.plan_inlined(k, name);
                plan.inlined.insert(k, sub);
            }
            return;
        }
        if !matches!(self.where_is(e, name), Some(Loc::Global(_))) {
            return;
        }
        let n = args.len();
        // Not a body being inlined on the way here (`r_inlined`'s guard).
        let inline = self.global_inline(name, n).filter(|_| !self.plan_inlining.contains(&name));
        let special = self.specials.iter().position(|s| s.name == name && s.params.len() == n && self.sees(s.genv_len)).and_then(|k| {
            let lam = args[self.specials[k].param];
            match self.exp_at(lam) {
                Exp::Lambda { params, body } if params.len() == self.specials[k].arity && self.inline_room(*body, super::INLINE_LIMIT) >= 0 => Some((k, lam)),
                _ => None,
            }
        });
        plan.calls.insert(x, Called { inline, special });
        if let Some(k) = inline
            && !plan.inlined.contains_key(&k)
        {
            let sub = self.plan_inlined(k, name);
            plan.inlined.insert(k, sub);
        }
        if let Some((k, lam)) = special
            && let Some(Loc::Global(cell)) = self.where_is(e, name)
        {
            let key = (k, lam);
            if !plan.copies.contains_key(&key) {
                let sub = self.plan_copy(k, lam, cell, e);
                plan.copies.insert(key, sub);
                plan.copy_order.push(key);
            }
        }
    }

    /// The copy of `specials[k]` made for `lam`, in `e`, planned as
    /// `r_specialize` compiles it: the procedure's body, its parameters
    /// local, in the globals it saw; and the lambda's body, its parameters
    /// and what its closure captures local, in the globals it sees here.
    /// Neither makes a closure (`inline_room`), nor so has a lambda to
    /// specialize at.
    fn plan_copy(&mut self, k: usize, lam: ExpId, cell: Value, e: &Env) -> Plan {
        let (body, genv_len) = (self.specials[k].body, self.specials[k].genv_len);
        let env: Env = self.specials[k].params.iter().map(|p| (*p, SLOT)).collect();
        let mut sub = Plan::default();
        let outer = self.genv_limit.replace(genv_len);
        self.plan_exp(body, &env, false, &mut sub);
        self.genv_limit = outer;
        let Exp::Lambda { params, body } = self.exp_at(lam).clone() else { return sub };
        let ps: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
        let fv = self.captured(&ps, body, e);
        let inner: Env = ps.iter().chain(&fv).map(|n| (*n, SLOT)).collect();
        let mut lam_plan = Plan::default();
        self.plan_exp(body, &inner, false, &mut lam_plan);
        sub.lam = Some(Box::new(lam_plan));
        sub.made_at = Some(CopyAt { lam, cell, fv, genv: self.genv_limit });
        sub
    }

    /// The body of `inlines[k]`, `name`'s, planned as `r_inline` compiles it:
    /// its parameters local, in the globals it saw, `name` not inlined in
    /// it again. (An inlined body makes no closure: `inline_room`.)
    fn plan_inlined(&mut self, k: usize, name: Sym) -> Plan {
        let (body, genv_len) = (self.inlines[k].body, self.inlines[k].genv_len);
        let env: Env = self.inlines[k].params.iter().map(|p| (*p, SLOT)).collect();
        let mut sub = Plan::default();
        let outer = self.genv_limit.replace(genv_len);
        self.plan_inlining.push(name);
        self.plan_exp(body, &env, false, &mut sub);
        self.plan_inlining.pop();
        self.genv_limit = outer;
        sub
    }

    /// The plan of where register code is now: the form's, or, inside an
    /// inlined body or a copy, that one's there, along the path to it.
    fn plan_here(&self) -> Option<&Plan> {
        let mut p = self.plan.as_ref()?;
        for step in &self.plan_path {
            p = match step {
                Step::Inline(k) => p.inlined.get(k)?,
                Step::Copy(k, at) => p.copies.get(&(*k, *at))?,
                Step::Lam => p.lam.as_deref()?,
            };
        }
        Some(p)
    }

    /// Call `x` as the plan decided it, where its call sites are the plan's:
    /// in a planned lambda's register code, or an inlined body's or a
    /// copy's in it; a call of no global, none planned, as neither. None
    /// elsewhere, where register code decides.
    pub(crate) fn planned_call(&self, x: ExpId) -> Option<Called> {
        if !self.r_in_plan {
            return None;
        }
        let plan = self.plan_here()?;
        Some(plan.calls.get(&x).copied().unwrap_or(Called { inline: None, special: None }))
    }

    /// In shadow (`FIXPT_PLAN_CHECK`), a call register code decides, where
    /// the plan's are, against the plan.
    pub(crate) fn plan_check_call(&mut self, x: ExpId, got: Called) {
        if !self.r_in_plan {
            return;
        }
        let Some(plan) = self.plan_here() else {
            let msg = format!("call at {:?}: no plan along {:?}", x, self.plan_path);
            self.plan_mismatches.push(msg);
            return;
        };
        let key = x;
        let planned = plan.calls.get(&key).copied().unwrap_or(Called { inline: None, special: None });
        self.plan_checks += 1;
        if planned != got {
            let msg = format!("call at {key:?}: planned {planned:?}, decided {got:?}");
            self.plan_mismatches.push(msg);
        }
    }

    fn plan_let(&mut self, bindings: &[(Sym, ExpId)], body: ExpId, e: &Env, tail: bool, plan: &mut Plan) {
        let mut inner = e.clone();
        for (n, init) in bindings {
            self.plan_exp(*init, e, false, plan);
            inner.push((*n, SLOT));
        }
        self.plan_exp(body, &inner, tail, plan);
    }

    /// Module `items`'s members that another member's calls may inline,
    /// unguarded (`TODO.md` §326), in `e`, the module's environment: each a
    /// lambda as written, small (`inline_room`), not calling itself, not
    /// staying cellular, and naming no name `e` or the module binds (a
    /// global or a standard operation, only), so its body means the same
    /// wherever it is put. A member is never redefined, so a call of it is
    /// of that lambda (`docs/fx26.md`, "Modules"). And a member imported
    /// from a loaded file's module (`imported_inlines`), behind the guard
    /// of the global holding that module. Each call of one by its name,
    /// free in an item, as `inlines`'s member, in `member_calls`.
    fn note_members(&mut self, items: &[ModItem], e: &Env, pre: &[Sym]) {
        let genv_len = self.genv.len();
        let mut found: Vec<(Sym, usize, usize)> = Vec::new();
        for (name, params, body) in self.member_inlines(items, e, pre) {
            found.push((name, params.len(), self.inlines.len()));
            self.inlines.push(super::Inline { name, params, body, genv_len, member: true, guard: None });
        }
        for (name, params, body, genv_len, cell) in self.imported_inlines(items, e, pre) {
            found.push((name, params.len(), self.inlines.len()));
            self.inlines.push(super::Inline { name, params, body, genv_len, member: true, guard: Some(cell) });
        }
        if found.is_empty() {
            return;
        }
        for item in items {
            let inits: Vec<ExpId> = match item {
                ModItem::Desc { .. } => Vec::new(),
                ModItem::Abs { up_fn, down_fn, .. } => vec![*up_fn, *down_fn],
                ModItem::Val { init, .. } => vec![*init],
                ModItem::Rec(group) => group.iter().map(|(_, _, x)| *x).collect(),
            };
            for x in inits {
                self.member_calls_in(x, &mut Vec::new(), &found);
            }
        }
    }

    /// Module `items`'s members imported from a loaded file's module
    /// (`TODO.md` §326, stage 2), in `e`, the module's environment, `pre`
    /// its included names: each a member `(with m f)`, `m` a global
    /// holding a module whose member `f` is kept to be inlined (`modules`),
    /// or an item of `items` that is such a global. A program may define
    /// that global again, so a call inlines `f` behind its guard, the
    /// global's cell. Its name here, `f`'s parameters and body, the globals
    /// as they saw them, and the cell.
    pub(super) fn imported_inlines(&self, items: &[ModItem], e: &Env, pre: &[Sym]) -> Vec<(Sym, Vec<Sym>, ExpId, usize, Value)> {
        let peel = |mut x: ExpId| {
            while let Exp::The { exp, .. } = self.exp_at(x) {
                x = *exp;
            }
            x
        };
        // `m`, an item's name, the global its value is, if it is one; else
        // `m` itself, a name from outside (not one `items` binds, nor an
        // included one, `pre`).
        let places = crate::check::Checker::module_places(items);
        let inside = |m: Sym| places.iter().any(|(n, _)| *n == m) || pre.contains(&m);
        let global_of = |m: Sym| {
            if !inside(m) {
                return Some(m);
            }
            items.iter().find_map(|i| match i {
                ModItem::Val { name, init, .. } if *name == m => match *self.exp_at(peel(*init)) {
                    Exp::Var(g) if !inside(g) => Some(g),
                    _ => None,
                },
                _ => None,
            })
        };
        let mut found = Vec::new();
        for item in items {
            let ModItem::Val { name, init, .. } = item else { continue };
            let Exp::With { module, body } = *self.exp_at(peel(*init)) else { continue };
            let Exp::Var(f) = *self.exp_at(body) else { continue };
            let Some(g) = global_of(module) else { continue };
            let Some(Loc::Global(cell)) = self.where_is(e, g) else { continue };
            let Some((_, genv_len, ms)) = self.modules.iter().find(|(n, _, _)| *n == g) else { continue };
            let Some((_, params, body)) = ms.iter().find(|(n, _, _)| *n == f) else { continue };
            found.push((*name, params.clone(), *body, *genv_len, cell));
        }
        found
    }

    /// Module `items`'s members a call may inline wherever it is, in `e`,
    /// the module's environment, `pre` its included names: each a lambda
    /// as written, small (`inline_room`), not calling itself, not staying
    /// cellular, and naming no name `e` or the module binds (a global or a
    /// standard operation, only), so its body means the same wherever it
    /// is put. Its name, parameters and body.
    pub(super) fn member_inlines(&self, items: &[ModItem], e: &Env, pre: &[Sym]) -> Vec<(Sym, Vec<Sym>, ExpId)> {
        let mut all = e.clone();
        all.extend(crate::check::Checker::module_places(items).into_iter().map(|(n, _)| (n, SLOT)));
        all.extend(pre.iter().map(|n| (*n, SLOT)));
        let stays = self.c.interner.get("stay-cellular");
        let mut found = Vec::new();
        for item in items {
            let ModItem::Val { name, init, .. } = item else { continue };
            let Some((params, body, None)) = self.lambda_of(*init) else { continue };
            let mut free = Vec::new();
            self.free(body, &params.iter().rev().copied().collect::<Vec<_>>(), &mut free);
            if self.inline_room(body, super::INLINE_LIMIT) < 0
                || free.contains(name)
                || stays.is_some_and(|s| free.contains(&s))
                || free.iter().any(|n| !matches!(super::find(&all, *n), None | Some(Loc::Global(_))))
            {
                continue;
            }
            found.push((*name, params, body));
        }
        found
    }

    /// The calls in `x` of a member of `found` (its name, arity, and place
    /// in `inlines`) by its name, not bound again in `bound` or on the way:
    /// noted in `member_calls`. The binders as `free` has them.
    fn member_calls_in(&mut self, x: ExpId, bound: &mut Vec<Sym>, found: &[(Sym, usize, usize)]) {
        let scoped = |c: &mut Self, ns: &[Sym], xs: &[ExpId], bound: &mut Vec<Sym>| {
            let n = bound.len();
            bound.extend_from_slice(ns);
            for y in xs {
                c.member_calls_in(*y, bound, found);
            }
            bound.truncate(n);
        };
        match self.exp_at(x).clone() {
            Exp::App { fun, args } => {
                if let Exp::Var(f) = *self.exp_at(fun)
                    && !bound.contains(&f)
                    && let Some((_, _, k)) = found.iter().find(|(n, a, _)| *n == f && *a == args.len())
                {
                    self.member_calls.insert(x, *k);
                }
                scoped(self, &[], &args, bound);
                self.member_calls_in(fun, bound, found);
            }
            Exp::Module(items) => {
                let names: Vec<Sym> = crate::check::Checker::module_places(&items).into_iter().map(|(n, _)| n).collect();
                let inits: Vec<ExpId> = items
                    .iter()
                    .flat_map(|item| match item {
                        ModItem::Desc { .. } => Vec::new(),
                        ModItem::Abs { up_fn, down_fn, .. } => vec![*up_fn, *down_fn],
                        ModItem::Val { init, .. } => vec![*init],
                        ModItem::Rec(group) => group.iter().map(|(_, _, x)| *x).collect(),
                    })
                    .collect();
                scoped(self, &names, &inits, bound);
            }
            Exp::With { module, .. } if self.c.is_named_module(module) => {}
            Exp::With { module, body } if self.included_withs.contains(&x) && !bound.contains(&module) => self.member_calls_in(body, bound, found),
            Exp::With { body, .. } => {
                let names: Vec<Sym> = self.c.facts.with_vals.get(&x).into_iter().flatten().map(|(n, _)| *n).collect();
                scoped(self, &names, &[body], bound);
            }
            Exp::Lambda { params, body } => {
                let ps: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                scoped(self, &ps, &[body], bound);
            }
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => {
                self.member_calls_in(body, bound, found)
            }
            Exp::LetRegion { region, body, .. } => {
                let r = self.c.arena.dvar_name(region);
                scoped(self, &[r], &[body], bound);
            }
            Exp::RLambda { region, lambda } => scoped(self, &[], &[lambda, region], bound),
            Exp::If { test, then, els } => scoped(self, &[], &[test, then, els], bound),
            Exp::Letrec { bindings, body } => {
                let ns: Vec<Sym> = bindings.iter().map(|(n, _, _)| *n).collect();
                let mut xs: Vec<ExpId> = bindings.iter().map(|(_, _, i)| *i).collect();
                xs.push(body);
                scoped(self, &ns, &xs, bound);
            }
            Exp::Let { bindings, body } => {
                let inits: Vec<ExpId> = bindings.iter().map(|(_, i)| *i).collect();
                scoped(self, &[], &inits, bound);
                let ns: Vec<Sym> = bindings.iter().map(|(n, _)| *n).collect();
                scoped(self, &ns, &[body], bound);
            }
            Exp::Begin(items) => scoped(self, &[], &items, bound),
            Exp::Prompt { tag, body, handler } => scoped(self, &[], &[tag, body, handler], bound),
            Exp::Bloblet { args, .. } => scoped(self, &[], &args, bound),
            Exp::Product(fields) => scoped(self, &[], &fields.iter().map(|(_, x)| *x).collect::<Vec<_>>(), bound),
            Exp::Extract(y, _) | Exp::Sum(_, y) => self.member_calls_in(y, bound, found),
            Exp::TagCase { scrutinee, arms, els } => {
                self.member_calls_in(scrutinee, bound, found);
                for arm in &arms {
                    scoped(self, &arm.names(), &[arm.body], bound);
                }
                if let Some((y, body)) = els {
                    scoped(self, &[y], &[body], bound);
                }
            }
            Exp::Var(_) | Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => {}
        }
    }

    /// As `exp`'s module: each item made in order, a lambda naming an item
    /// not made yet capturing it as a `letrec`'s sibling is. Its members
    /// another's calls inline noted first (`note_members`).
    fn plan_module(&mut self, items: &[ModItem], e: &Env, plan: &mut Plan) {
        let lambdas = self.c.module_lambdas(items);
        let is_lambda = |n: Sym, i: usize| lambdas.iter().any(|(m, _, _, at)| *m == n && *at == i);
        let mut slots: Vec<(Sym, usize)> = Vec::new();
        for item in items {
            match item {
                ModItem::Desc { .. } => {}
                ModItem::Abs { up, down, .. } => slots.extend([(*up, 0), (*down, 0)]),
                ModItem::Val { name, .. } => slots.push((*name, 0)),
                ModItem::Rec(group) => slots.extend(group.iter().map(|(n, _, _)| (*n, 0))),
            }
        }
        let pre = self.note_included(items);
        self.note_members(items, e, &pre.iter().map(|(n, _)| *n).collect::<Vec<_>>());
        if !pre.is_empty() {
            slots.splice(1..1, pre.iter().map(|(n, _)| (*n, 0)));
        }
        let (mut inner, mut made) = (e.clone(), 0);
        for (i, item) in items.iter().enumerate() {
            let made_here: Vec<(Sym, ExpId)> = match item {
                ModItem::Desc { .. } => Vec::new(),
                ModItem::Abs { up, down, up_fn, down_fn, .. } => vec![(*up, *up_fn), (*down, *down_fn)],
                ModItem::Val { name, init, .. } => vec![(*name, *init)],
                ModItem::Rec(group) => group.iter().map(|(n, _, x)| (*n, *x)).collect(),
            };
            for (n, x) in made_here {
                let later: Vec<(Sym, usize)> = slots[made..].to_vec();
                if is_lambda(n, i) && self.names_any(x, &later) {
                    if let Some((ps, lbody, region)) = self.lambda_of(x) {
                        let mut own = inner.clone();
                        for (m, _) in &later {
                            let loops = *m == n && self.loops_only(lbody, n, ps.len(), true);
                            own.push((*m, if loops { Loc::Loop } else { Loc::Pending(0) }));
                        }
                        if let Some(r) = region {
                            self.plan_exp(r, &own, false, plan);
                        }
                        self.plan_lambda(&ps, lbody, &own, Some(n), plan);
                    }
                } else {
                    self.plan_exp(x, &inner, false, plan);
                }
                inner.push((n, SLOT));
                made += 1;
            }
            if i == 0 {
                inner.extend(pre.iter().map(|(n, _)| (*n, SLOT)));
                made += pre.len();
            }
        }
    }

    /// As `lambda_word_in`: what its closure captures in `e`, then its body,
    /// in the environment its word has, in tail position.
    fn plan_lambda(&mut self, params: &[Sym], body: ExpId, e: &Env, own: Option<Sym>, plan: &mut Plan) {
        let fv = self.captured(params, body, e);
        plan.procs.insert((body, params.to_vec()), Planned { params: params.to_vec(), own, fv: fv.clone() });
        let own = own.filter(|f| !params.contains(f));
        // Lifted procedures are known everywhere inside: they are constants.
        let mut inner: Env = e.iter().filter(|(_, l)| matches!(l, Loc::Lifted(_))).copied().collect();
        if let Some(f) = own.filter(|f| !fv.contains(f)) {
            inner.push((f, Loc::Loop));
        }
        inner.extend(params.iter().map(|p| (*p, SLOT)));
        inner.extend(fv.iter().enumerate().map(|(i, n)| (*n, Loc::Free(i))));
        self.plan_exp(body, &inner, true, plan);
    }

    /// What the lambda of `body` captures, as the plan says, in the stack
    /// code's own walk; none in register code's, or a lambda not planned.
    pub(crate) fn planned_fv(&self, params: &[Sym], body: ExpId) -> Option<Vec<Sym>> {
        if self.twin_depth > 0 || self.spec.is_some() {
            return None;
        }
        self.plan.as_ref()?.procs.get(&(body, params.to_vec())).map(|p| p.fv.clone())
    }

    /// Whether the `letrec` `x` is lifted, as the plan says (the names each
    /// member takes first, if so), in the stack code's own walk; none (not
    /// planned) in register code's.
    pub(crate) fn planned_lift(&self, x: ExpId) -> Option<Option<Vec<Vec<Sym>>>> {
        if self.twin_depth > 0 || self.spec.is_some() {
            return None;
        }
        self.plan.as_ref()?.lifts.get(&x).cloned()
    }

    /// A lifted `letrec`'s members' parameters and bodies (each is a plain
    /// lambda: `lift_plan` said so).
    pub(crate) fn lift_lambdas(&self, bindings: &[(Sym, crate::ast::TyId, ExpId)]) -> Vec<(Vec<Sym>, ExpId)> {
        bindings
            .iter()
            .filter_map(|(_, _, init)| self.lambda_of(*init).map(|(ps, body, _)| (ps, body)))
            .collect()
    }

    /// In shadow (`FIXPT_PLAN_CHECK`), a lambda the stack code compiles, as
    /// it decided it, against the plan: a difference noted.
    pub(crate) fn plan_check_lambda(&mut self, params: &[Sym], body: ExpId, own: Option<Sym>, fv: &[Sym]) {
        if self.twin_depth > 0 || self.spec.is_some() {
            return;
        }
        let Some(plan) = &self.plan else { return };
        self.plan_checks += 1;
        let key = (body, params.to_vec());
        let got = Planned { params: params.to_vec(), own, fv: fv.to_vec() };
        match plan.procs.get(&key) {
            Some(p) if *p == got => {}
            planned => {
                let msg = format!("lambda at {key:?}: planned {planned:?}, compiled {got:?}");
                self.plan_mismatches.push(msg);
            }
        }
    }

    /// The same for a `letrec`'s lifting.
    pub(crate) fn plan_check_lift(&mut self, x: ExpId, added: Option<&Vec<Vec<Sym>>>) {
        if self.twin_depth > 0 || self.spec.is_some() {
            return;
        }
        let Some(plan) = &self.plan else { return };
        self.plan_checks += 1;
        let key = x;
        let planned = plan.lifts.get(&key);
        if planned.map(|p| p.as_ref()) != Some(added) {
            let msg = format!("letrec at {key:?}: planned {planned:?}, compiled {added:?}");
            self.plan_mismatches.push(msg);
        }
    }
}
