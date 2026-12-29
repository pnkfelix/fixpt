//! Well-founded recursion: which recursive groups need not say `spin`.
//!
//! Size-change termination (Lee, Jones and Ben-Amram, POPL 2001): each call
//! from one member of a group to another is a graph saying how the callee's
//! arguments relate to the caller's parameters — a part of one (strictly
//! smaller), the same (no larger), or unknown. The graphs are closed under
//! composition, and the group ends if every graph from a member to itself
//! that equals its own composition has a parameter strictly smaller.
//!
//! Three measures, each well-founded:
//! - **parts**: a component of a sum or product, the `car` or `cdr` of a
//!   pair at an `acyclic` region (a datum's, through its union).
//!   Each was made before what holds it, and none can be changed, so no
//!   cycle runs through them;
//! - **down**: an integer less by a literal, where a test has bounded the
//!   parameter below by a literal or a variable fixed for the whole
//!   recursion;
//! - **up**: the same, greater by a literal and bounded above.
//!
//! A member named anywhere but as the operator of a call escapes: something
//! else may call it, with anything, so the group does not pass.

use std::collections::BTreeMap;
use fixpt_hash::HashSet;

use crate::ast::{ArmBind, Exp, ExpId, Region, Ty, TyId};
use fixpt_read::Sym;
use crate::check::Checker;

/// What is known of a value, relative to a parameter of the member whose
/// body is walked.
#[derive(Clone, Copy, Debug)]
enum Tracked {
    /// The parameter, or (`strict`) a part of it; of type `ty`.
    /// The type is `None` where it is not known: a `tagcase` or `extract`
    /// still proves a sum or a product, but a `car` or `cdr` needs to know
    /// the list is finite. Past a generative type's conversion, the type
    /// the conversion gives (`conversion_result`).
    Part { param: usize, strict: bool, ty: Option<TyId> },
    /// The integer parameter plus `offset`.
    Int { param: usize, offset: i64 },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Measure {
    Part,
    Down,
    Up,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Bound {
    Lower,
    Upper,
}

/// A size-change graph: (caller slot, callee slot) to whether it is strict.
type Graph = BTreeMap<((usize, Measure), (usize, Measure)), bool>;

/// A graph's closure may grow; beyond this many, the group does not pass.
const MOST_GRAPHS: usize = 4000;

struct Walk<'a> {
    c: &'a Checker,
    members: Vec<Sym>,
    /// What is walked: each binding at a type, its own or, for an `allof`,
    /// each member's; for each, the binding. Calls are from these, to a
    /// binding (`calls`' second index).
    nodes: Vec<(usize, TyId)>,
    /// Whether an `if` branch or a `tagcase` arm the parameters' types
    /// rule out is passed over, as checking against an `allof`'s member
    /// does (`logical-types.md` §8.5, rule 2).
    skip_dead: bool,
    /// The node whose body is walked.
    current: usize,
    /// Names bound on the way down, and what is known of each.
    scope: Vec<(Sym, Vec<Tracked>)>,
    /// Bounds the tests on the way down have put on parameters.
    guards: Vec<(usize, Bound)>,
    /// The current member's parameters that are `nat`s: bounded below by
    /// 0 without a test, since every argument passed for one is checked a
    /// natural.
    naturals: Vec<usize>,
    calls: Vec<(usize, usize, Graph)>,
    /// For each call, whether it counts an integer down, or up, with no
    /// test bounding it that way.
    unbounded: Vec<Option<&'static str>>,
    /// For each call, what each argument is: a parameter of the caller,
    /// passed unchanged, or not.
    passed: Vec<(usize, usize, Vec<Option<usize>>)>,
    /// (member, parameter): passed unchanged by every call in the group,
    /// so the same for the whole recursion, and a bound as a literal is.
    invariant: HashSet<(usize, usize)>,
    /// A member named other than as a call's operator: (where, which).
    escapes: Option<(usize, usize)>,
    /// For each call, each argument's type, where it is known.
    arg_tys: Vec<Vec<Option<TyId>>>,
}

/// What a walk of a group found, owned: its calls, why each may not
/// shrink, and each one's arguments' types; or the member that escapes.
struct Found {
    calls: Vec<(usize, usize, Graph)>,
    unbounded: Vec<Option<&'static str>>,
    arg_tys: Vec<Vec<Option<TyId>>>,
    escapes: Option<(usize, usize)>,
}

impl Checker {
    /// Whether every run of the group `bindings` (names, declared types and
    /// lambdas) ends, so that calls within it need not say `spin`; if not,
    /// why not, in words for an error.
    pub(crate) fn termination(&mut self, bindings: &[(Sym, TyId, ExpId)]) -> Result<(), String> {
        // With an `allof`, at each member's types (`termination_by_member`),
        // each binding's kept for its calls (`member_spins`): the group ends
        // if it does from every member.
        if bindings.iter().any(|(_, t, _)| matches!(self.arena.get(self.arena.resolve(*t)), Ty::AllOf(_))) {
            let by = self.termination_by_member(bindings);
            for ((n, t, _), rs) in bindings.iter().zip(&by) {
                self.member_spins.insert((*n, *t), rs.iter().map(|r| r.is_err()).collect());
            }
            return by.into_iter().flatten().find_map(|r| r.err()).map_or(Ok(()), Err);
        }
        let name = |i: usize| self.interner.name(bindings[i].0).to_string();
        let nodes: Vec<(usize, TyId)> = bindings.iter().enumerate().map(|(i, (_, t, _))| (i, *t)).collect();
        let Some(w) = self.size_change_walk(bindings, &nodes, false) else {
            return Err("it is not a lambda".into());
        };
        if let Some((at, m)) = w.escapes {
            return Err(escape_why(&name(m), &name(at)));
        }
        verdict(&w.calls, &w.unbounded, &name)
    }

    /// For each binding of the group, for each member of its `allof` (one,
    /// its type, for a binding of no `allof`): whether every run from a call
    /// of it at that member ends, and if not, why not. An `allof`'s body is
    /// walked once at each member's types, passing over what they rule out,
    /// as checking it against that member does; each call goes to every
    /// member its arguments' types fit, where they are known (to each where
    /// they are not). A member ends if every loop of calls reachable from
    /// it shrinks something (`logical-types.md` §8.5).
    pub(crate) fn termination_by_member(&mut self, bindings: &[(Sym, TyId, ExpId)]) -> Vec<Vec<Result<(), String>>> {
        let mut nodes: Vec<(usize, TyId)> = Vec::new();
        for (i, (_, t, _)) in bindings.iter().enumerate() {
            match self.arena.get(self.arena.resolve(*t)).clone() {
                Ty::AllOf(ms) => nodes.extend(ms.iter().map(|m| (i, *m))),
                _ => nodes.push((i, *t)),
            }
        }
        let names: Vec<String> = bindings.iter().map(|(n, _, _)| self.interner.name(*n).to_string()).collect();
        let every = |r: Result<(), String>| -> Vec<Vec<Result<(), String>>> {
            bindings.iter().enumerate().map(|(i, _)| nodes.iter().filter(|(b, _)| *b == i).map(|_| r.clone()).collect()).collect()
        };
        let Some(w) = self.size_change_walk(bindings, &nodes, true) else {
            return every(Err("it is not a lambda".into()));
        };
        if let Some((at, m)) = w.escapes {
            return every(Err(escape_why(&names[m], &names[nodes[at].0])));
        }
        // Each call, to each member it fits.
        let mut edges: Vec<(usize, usize, Graph)> = Vec::new();
        let mut why: Vec<Option<&'static str>> = Vec::new();
        for (((from, to, g), tys), u) in w.calls.iter().zip(&w.arg_tys).zip(&w.unbounded) {
            for (n, (b, mt)) in nodes.iter().enumerate() {
                if b != to {
                    continue;
                }
                let params = self.param_types(*mt);
                if tys.len() == params.len() && tys.iter().zip(&params).all(|(a, p)| a.is_none_or(|a| self.subtype(a, *p))) {
                    edges.push((*from, n, g.clone()));
                    why.push(*u);
                }
            }
        }
        let name = |n: usize| names[nodes[n].0].clone();
        let mut out = every(Ok(()));
        let mut seen = vec![0; bindings.len()];
        for n in 0..nodes.len() {
            // The calls reachable from `n`.
            let mut reach = vec![n];
            let mut i = 0;
            while i < reach.len() {
                for (f, t, _) in &edges {
                    if *f == reach[i] && !reach.contains(t) {
                        reach.push(*t);
                    }
                }
                i += 1;
            }
            let (calls, unbounded): (Vec<_>, Vec<_>) =
                edges.iter().zip(&why).filter(|((f, _, _), _)| reach.contains(f)).map(|(e, u)| (e.clone(), *u)).unzip();
            let b = nodes[n].0;
            out[b][seen[b]] = verdict(&calls, &unbounded, &name);
            seen[b] += 1;
        }
        out
    }

    /// The walk of the group, with the calls it found; `None` if a member
    /// is not a lambda.
    fn size_change_walk(&self, bindings: &[(Sym, TyId, ExpId)], nodes: &[(usize, TyId)], skip_dead: bool) -> Option<Found> {
        let mut w = Walk {
            c: self,
            members: bindings.iter().map(|(n, _, _)| *n).collect(),
            nodes: nodes.to_vec(),
            skip_dead,
            current: 0,
            scope: Vec::new(),
            guards: Vec::new(),
            naturals: Vec::new(),
            calls: Vec::new(),
            unbounded: Vec::new(),
            passed: Vec::new(),
            invariant: HashSet::default(),
            escapes: None,
            arg_tys: Vec::new(),
        };
        let mut arity = Vec::new();
        for (b, _) in nodes {
            let Some((params, _)) = self.lambda_of(bindings[*b].2) else { return None };
            arity.push(params.len());
        }
        // Twice: first to learn which parameters every call passes on
        // unchanged, then with them as bounds.
        if !w.walk_members(bindings) {
            return w.escapes.is_some().then(|| w.found());
        }
        let mut inv: HashSet<(usize, usize)> =
            arity.iter().enumerate().flat_map(|(i, n)| (0..*n).map(move |j| (i, j))).collect();
        loop {
            let before = inv.len();
            for (from, to, args) in &w.passed {
                // To each node of the binding called, as any may be.
                for (n, _) in nodes.iter().enumerate().filter(|(_, (b, _))| b == to) {
                    for j in 0..arity[n] {
                        let kept = args.get(j).copied().flatten().is_some_and(|p| inv.contains(&(*from, p)));
                        if !kept {
                            inv.remove(&(n, j));
                        }
                    }
                }
            }
            if inv.len() == before {
                break;
            }
        }
        if !inv.is_empty() {
            w.invariant = inv;
            w.calls.clear();
            w.unbounded.clear();
            w.passed.clear();
            w.arg_tys.clear();
            if !w.walk_members(bindings) {
                return w.escapes.is_some().then(|| w.found());
            }
        }
        Some(w.found())
    }

    /// A binding's lambda, under `plambda`, `the` and `rlambda`: its
    /// parameters and body.
    fn lambda_of(&self, mut e: ExpId) -> Option<(Vec<Sym>, ExpId)> {
        loop {
            match self.arena.exp_at(e) {
                Exp::PLambda { body, .. } | Exp::The { exp: body, .. } => e = *body,
                Exp::RLambda { lambda, .. } => e = *lambda,
                Exp::Lambda { params, body } => return Some((params.iter().map(|(p, _)| *p).collect(), *body)),
                _ => return None,
            }
        }
    }

    /// The parameter types of a declared type, under its binders.
    fn param_types(&self, mut t: TyId) -> Vec<TyId> {
        loop {
            t = self.arena.resolve(t);
            match self.arena.get(t) {
                Ty::Poly { body, .. } => t = *body,
                Ty::Subr { params, .. } => return params.clone(),
                _ => return Vec::new(),
            }
        }
    }
}

impl Walk<'_> {
    fn found(self) -> Found {
        Found { calls: self.calls, unbounded: self.unbounded, arg_tys: self.arg_tys, escapes: self.escapes }
    }

    /// Of `test`, a standard shape predicate of a value whose type is known
    /// (`check::SHAPES`), or its `not`: whether its `then` branch
    /// (`Some(true)`) or its `else` (`Some(false)`) cannot run, the type
    /// having no value that passes it, or none that fails it.
    fn dead_side(&self, test: ExpId) -> Option<bool> {
        let Exp::App { fun, args } = self.c.arena.exp_at(test) else { return None };
        let [x] = args[..] else { return None };
        let op = self.std_op(*fun)?;
        if op == "not" {
            return self.dead_side(x).map(|d| !d);
        }
        let bit = 1u32 << crate::check::SHAPES.iter().position(|(_, p)| *p == op)?;
        for k in self.tracked(x) {
            let Tracked::Part { ty: Some(t), .. } = k else { continue };
            match self.c.shape(t) {
                Some(s) if s != 0 && s & bit == 0 => return Some(true),
                Some(s) if s != 0 && s & !bit == 0 => return Some(false),
                _ => {}
            }
        }
        None
    }

    /// Whether a `tagcase` arm for `tag` cannot run: what is taken apart is
    /// known a sum without it.
    fn dead_arm(&self, whole: &[Tracked], tag: Sym) -> bool {
        let arena = &self.c.arena;
        whole.iter().any(|k| {
            matches!(k, Tracked::Part { ty: Some(t), .. }
                if matches!(arena.get(arena.resolve(*t)), Ty::Sum(vs, _) if !vs.iter().any(|(l, _)| *l == tag)))
        })
    }

    /// Walk every member's body; `false` if one is not a lambda or a member
    /// escapes.
    fn walk_members(&mut self, bindings: &[(Sym, TyId, ExpId)]) -> bool {
        let c = self.c;
        for (i, (b, ty)) in self.nodes.clone().into_iter().enumerate() {
            let Some((params, body)) = c.lambda_of(bindings[b].2) else { return false };
            let tys = c.param_types(ty);
            self.current = i;
            self.scope.clear();
            self.naturals.clear();
            for (j, p) in params.iter().enumerate() {
                let Some(t) = tys.get(j).copied() else { return false };
                let mut known = vec![Tracked::Part { param: j, strict: false, ty: Some(t) }];
                let natural = matches!(c.arena.get(c.arena.resolve(t)), Ty::Nat(_));
                if natural {
                    self.naturals.push(j);
                }
                if natural || c.arena.resolve(t) == c.arena.resolve(c.int) {
                    known.push(Tracked::Int { param: j, offset: 0 });
                }
                self.scope.push((*p, known));
            }
            self.walk(body);
            if self.escapes.is_some() {
                return false;
            }
        }
        true
    }

    fn bound(&self, s: Sym) -> Option<&Vec<Tracked>> {
        self.scope.iter().rev().find(|(n, _)| *n == s).map(|(_, k)| k)
    }

    /// The member `s` names here, unless something on the way down hid it.
    fn member(&self, s: Sym) -> Option<usize> {
        if self.bound(s).is_some() {
            return None;
        }
        self.members.iter().position(|m| *m == s)
    }

    /// Whether `e` names a generative type's `up-` or `down-` conversion.
    fn conversion(&self, e: ExpId) -> bool {
        match self.c.arena.exp_at(strip(self.c, e)) {
            Exp::Var(s) => {
                self.bound(*s).is_none()
                    && self.member(*s).is_none()
                    && self.c.lookup(*s).is_some_and(|t| self.c.conversions.contains(&(*s, t)))
            }
            _ => false,
        }
    }

    /// The type conversion `e` gives, under its binders if a generative
    /// type of parameters has it (what is known of it is its regions, which
    /// no binder changes).
    fn conversion_result(&self, e: ExpId) -> Option<TyId> {
        let Exp::Var(s) = self.c.arena.exp_at(strip(self.c, e)) else { return None };
        let mut t = self.c.lookup(*s)?;
        while let Ty::Poly { body, .. } = self.c.arena.get(self.c.arena.resolve(t)) {
            t = *body;
        }
        self.c.arena.get(self.c.arena.resolve(t)).as_subr().map(|(_, _, r)| r)
    }

    /// Whether `e` names the standard binding `name`.
    fn is_op(&self, e: ExpId, name: &str) -> bool {
        match self.c.arena.exp_at(strip(self.c, e)) {
            Exp::Var(s) => self.c.interner.name(*s) == name && self.bound(*s).is_none() && self.c.is_standard(*s),
            Exp::With { module, .. } if self.c.is_named_module(*module) => {
                self.c.standard_ref(strip(self.c, e)).is_some_and(|s| self.c.interner.name(s) == name)
            }
            _ => false,
        }
    }

    fn std_op(&self, e: ExpId) -> Option<&str> {
        match self.c.arena.exp_at(strip(self.c, e)) {
            Exp::Var(s) if self.bound(*s).is_none() && self.members.iter().all(|m| m != s) && self.c.is_standard(*s) => {
                Some(self.c.interner.name(*s))
            }
            Exp::With { module, .. } if self.c.is_named_module(*module) => {
                self.c.standard_ref(strip(self.c, e)).map(|s| self.c.interner.name(s))
            }
            _ => None,
        }
    }

    /// The member `e` names, if it names one: a variable, or the top
    /// level's, `(with #%toplevel f)`, whatever binds `f` where it is named.
    fn member_named(&self, e: ExpId) -> Option<usize> {
        match self.c.arena.exp_at(e) {
            Exp::Var(s) => self.member(*s),
            Exp::With { module, body } if self.c.is_toplevel_module(*module) => match self.c.arena.exp_at(*body) {
                Exp::Var(s) => self.members.iter().position(|m| m == s),
                _ => None,
            },
            _ => None,
        }
    }

    fn walk(&mut self, e: ExpId) {
        if let Some(m) = self.member_named(e)
            && !matches!(self.c.arena.exp_at(e), Exp::Var(_))
        {
            self.escapes.get_or_insert((self.current, m));
            return;
        }
        match self.c.arena.exp_at(e).clone() {
            Exp::Var(s) => {
                if let Some(m) = self.member(s) {
                    self.escapes.get_or_insert((self.current, m));
                }
            }
            Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => {}
            Exp::App { fun, args } => {
                let callee = self.member_named(strip(self.c, fun));
                match callee {
                    Some(to) => self.call(to, &args),
                    None => self.walk(fun),
                }
                for a in args {
                    self.walk(a);
                }
            }
            Exp::Lambda { params, body } => {
                let depth = self.scope.len();
                self.scope.extend(params.iter().map(|(p, _)| (*p, Vec::new())));
                self.walk(body);
                self.scope.truncate(depth);
            }
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => self.walk(body),
            Exp::LetRegion { body, .. } => self.walk(body),
            Exp::RLambda { region, lambda } => {
                self.walk(region);
                self.walk(lambda);
            }
            Exp::If { test, then, els } => {
                self.walk(test);
                let dead = if self.skip_dead { self.dead_side(test) } else { None };
                let depth = self.guards.len();
                if dead != Some(true) {
                    let facts = self.facts(test, true);
                    self.guards.extend(facts);
                    self.walk(then);
                    self.guards.truncate(depth);
                }
                if dead != Some(false) {
                    let facts = self.facts(test, false);
                    self.guards.extend(facts);
                    self.walk(els);
                    self.guards.truncate(depth);
                }
            }
            // A module's values made, all its names in scope (a `letrec*`'s),
            // and a `with`'s module named, each as any expression or
            // variable is.
            Exp::Module(items) => {
                let depth = self.scope.len();
                for item in &items {
                    match item {
                        crate::ast::ModItem::Abs { up, down, .. } => self.scope.extend([(*up, Vec::new()), (*down, Vec::new())]),
                        crate::ast::ModItem::Desc { .. } => {}
                        crate::ast::ModItem::Val { name, .. } => self.scope.push((*name, Vec::new())),
                        crate::ast::ModItem::Rec(group) => self.scope.extend(group.iter().map(|(n, _, _)| (*n, Vec::new()))),
                    }
                }
                for item in items {
                    match item {
                        crate::ast::ModItem::Val { init, .. } => self.walk(init),
                        crate::ast::ModItem::Rec(group) => {
                            for (_, _, init) in &group {
                                self.walk(*init);
                            }
                        }
                        _ => {}
                    }
                }
                self.scope.truncate(depth);
            }
            Exp::With { module, body } => {
                if let Some(m) = self.member(module) {
                    self.escapes.get_or_insert((self.current, m));
                }
                let names: Vec<Sym> = self.c.facts.with_vals.get(&e).into_iter().flatten().map(|(n, _)| *n).collect();
                let depth = self.scope.len();
                self.scope.extend(names.into_iter().map(|n| (n, Vec::new())));
                self.walk(body);
                self.scope.truncate(depth);
            }
            Exp::Letrec { bindings, body } => {
                let depth = self.scope.len();
                self.scope.extend(bindings.iter().map(|(n, _, _)| (*n, Vec::new())));
                for (_, _, init) in &bindings {
                    self.walk(*init);
                }
                self.walk(body);
                self.scope.truncate(depth);
            }
            Exp::Let { bindings, body } => {
                let mut bound = Vec::new();
                for (n, init) in &bindings {
                    self.walk(*init);
                    bound.push((*n, self.tracked(*init)));
                }
                let depth = self.scope.len();
                self.scope.extend(bound);
                self.walk(body);
                self.scope.truncate(depth);
            }
            Exp::Begin(items) | Exp::Bloblet { args: items, .. } => {
                for i in items {
                    self.walk(i);
                }
            }
            Exp::Prompt { tag, body, handler } => {
                for x in [tag, body, handler] {
                    self.walk(x);
                }
            }
            Exp::Product(fields) => {
                for (_, x) in fields {
                    self.walk(x);
                }
            }
            Exp::Extract(x, _) | Exp::Sum(_, x) => self.walk(x),
            Exp::TagCase { scrutinee, arms, els } => {
                self.walk(scrutinee);
                let whole = self.tracked(scrutinee);
                for arm in &arms {
                    if self.skip_dead && self.dead_arm(&whole, arm.tag) {
                        continue;
                    }
                    let depth = self.scope.len();
                    match &arm.bind {
                        ArmBind::Value(x) => {
                            let known = self.variant(&whole, arm.tag, None);
                            self.scope.push((*x, known));
                        }
                        ArmBind::Fields(xs) => {
                            for (i, x) in xs.iter().enumerate() {
                                let known = self.variant(&whole, arm.tag, Some(i));
                                self.scope.push((*x, known));
                            }
                        }
                    }
                    self.walk(arm.body);
                    self.scope.truncate(depth);
                }
                if let Some((y, body)) = els {
                    // The same value, its type narrowed.
                    let known = whole.iter().filter(|k| matches!(k, Tracked::Part { .. })).copied().collect();
                    self.scope.push((y, known));
                    self.walk(body);
                    self.scope.pop();
                }
            }
        }
    }

    /// What an arm of a `tagcase` on `whole` binds: the value of variant
    /// `tag`, or its field `field`.
    fn variant(&self, whole: &[Tracked], tag: Sym, field: Option<usize>) -> Vec<Tracked> {
        let arena = &self.c.arena;
        whole
            .iter()
            .filter_map(|k| {
                let Tracked::Part { param, ty, .. } = *k else { return None };
                // A `tagcase` proves a sum, and so a part, whether or not
                // the type is known here.
                let t = ty.and_then(|ty| {
                    let ty = self.c.datatype_rep(ty).unwrap_or(ty);
                    let Ty::Sum(vs, _) = arena.get(arena.resolve(ty)) else { return None };
                    let mut t = vs.iter().find(|(l, _)| *l == tag)?.1;
                    if let Some(i) = field {
                        let Ty::Product(fs, _) = arena.get(arena.resolve(t)) else { return None };
                        t = fs.get(i)?.1;
                    }
                    Some(t)
                });
                Some(Tracked::Part { param, strict: true, ty: t })
            })
            .collect()
    }

    /// What is known of `e`'s value.
    fn tracked(&self, e: ExpId) -> Vec<Tracked> {
        let arena = &self.c.arena;
        match arena.exp_at(e).clone() {
            Exp::Var(s) => self.bound(s).cloned().unwrap_or_default(),
            Exp::The { exp, .. } | Exp::Convention { exp, .. } => self.tracked(exp),
            // Either branch's value: what both say, the weaker of the two.
            Exp::If { then, els, .. } => {
                let (a, b) = (self.tracked(then), self.tracked(els));
                a.iter()
                    .filter_map(|x| {
                        b.iter().find_map(|y| match (*x, *y) {
                            (
                                Tracked::Part { param: p, strict: s, ty: t },
                                Tracked::Part { param: q, strict: r, ty: u },
                            ) if p == q => {
                                let same = matches!((t, u), (Some(t), Some(u)) if arena.resolve(t) == arena.resolve(u));
                                Some(Tracked::Part { param: p, strict: s && r, ty: if same { t } else { None } })
                            }
                            (Tracked::Int { param: p, offset: o }, Tracked::Int { param: q, offset: n }) if p == q && o == n => {
                                Some(*x)
                            }
                            _ => None,
                        })
                    })
                    .collect()
            }
            Exp::Extract(x, l) => self
                .tracked(x)
                .into_iter()
                .filter_map(|k| {
                    let Tracked::Part { param, ty, .. } = k else { return None };
                    // An `extract` proves a product, known here or not.
                    let t = ty.and_then(|ty| {
                        let Ty::Product(fs, _) = arena.get(arena.resolve(ty)) else { return None };
                        Some(fs.iter().find(|(f, _)| *f == l)?.1)
                    });
                    Some(Tracked::Part { param, strict: true, ty: t })
                })
                .collect(),
            // A generative type's conversion is the identity, its value of
            // the type it gives: an unseal's, the representation, whose
            // pairs at `acyclic` a `car` or `cdr` takes apart (a tree of
            // `(pairof tree tree acyclic)`: The Effectful Fixer's, 2026-12-17).
            Exp::App { fun, args } if args.len() == 1 && self.conversion(fun) => {
                let ty = self.conversion_result(fun);
                self.tracked(args[0])
                    .into_iter()
                    .map(|k| match k {
                        Tracked::Part { param, strict, .. } => Tracked::Part { param, strict, ty },
                        k => k,
                    })
                    .collect()
            }
            Exp::App { fun, args } => match (self.std_op(fun), &args[..]) {
                (Some(op @ ("car" | "cdr")), [x]) => self
                    .tracked(*x)
                    .into_iter()
                    .filter_map(|k| {
                        let Tracked::Part { param, ty: Some(ty), .. } = k else { return None };
                        // Of a union, its one pair member: any value `car`
                        // or `cdr` returns from is that.
                        let ty = match arena.get(arena.resolve(ty)) {
                            Ty::Union(ms) => {
                                let pairs: Vec<TyId> = ms.iter().copied().filter(|m| matches!(arena.get(arena.resolve(*m)), Ty::Pair(..))).collect();
                                let [p] = pairs[..] else { return None };
                                p
                            }
                            _ => ty,
                        };
                        match arena.get(arena.resolve(ty)) {
                            Ty::Pair(a, b, Region::Frozen(_, true), _) => {
                                Some(Tracked::Part { param, strict: true, ty: Some(if op == "car" { *a } else { *b }) })
                            }
                            // A `nlist`'s tail is a `nlist` too: the same type
                            // serves to know it is finite.
                            Ty::NList { elem, .. } => Some(Tracked::Part { param, strict: true, ty: Some(if op == "car" { *elem } else { ty }) }),
                            _ => None,
                        }
                    })
                    .collect(),
                (Some(op @ ("+" | "-")), [a, b]) => {
                    let sign = if op == "+" { 1 } else { -1 };
                    let shift = |x: ExpId, k: i64| -> Vec<Tracked> {
                        self.tracked(x)
                            .into_iter()
                            .filter_map(|t| match t {
                                Tracked::Int { param, offset } => {
                                    offset.checked_add(k).map(|offset| Tracked::Int { param, offset })
                                }
                                Tracked::Part { .. } => None,
                            })
                            .collect()
                    };
                    match (literal(self.c, *a), literal(self.c, *b)) {
                        (_, Some(k)) => k.checked_mul(sign).map(|k| shift(*a, k)).unwrap_or_default(),
                        (Some(k), None) if op == "+" => shift(*b, k),
                        _ => Vec::new(),
                    }
                }
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// Whether `e` is the `car` or `cdr` of a parameter's part at a region
    /// that is not `finite`.
    fn written_part(&self, e: ExpId) -> bool {
        let arena = &self.c.arena;
        let Exp::App { fun, args } = arena.exp_at(e).clone() else { return false };
        matches!(self.std_op(fun), Some("car" | "cdr"))
            && args.len() == 1
            && self.tracked(args[0]).iter().any(|k| {
                matches!(k, Tracked::Part { ty: Some(ty), .. }
                    if matches!(arena.get(arena.resolve(*ty)), Ty::Pair(_, _, r, _) if !matches!(r, Region::Frozen(_, true))))
            })
    }

    /// Whether `e` is the same at every call of the group: a literal, a
    /// variable bound outside it, a parameter passed on unchanged, or the
    /// length of a string or an array (which never changes), or the sum or
    /// difference of such.
    fn fixed(&self, e: ExpId) -> bool {
        match self.c.arena.exp_at(e).clone() {
            Exp::Int(_) => true,
            // The standard or the top level's name, as an unbound variable is.
            Exp::With { module, .. } if self.c.is_named_module(module) => self.member_named(e).is_none(),
            Exp::Var(s) => match self.bound(s) {
                None => self.member(s).is_none(),
                Some(known) => known.iter().any(|k| {
                    matches!(k, Tracked::Part { param, strict: false, .. } if self.invariant.contains(&(self.current, *param)))
                }),
            },
            Exp::The { exp, .. } | Exp::Convention { exp, .. } => self.fixed(exp),
            Exp::App { fun, args } => {
                matches!((self.std_op(fun), args.len()), (Some("string-length" | "array-length"), 1) | (Some("+" | "-"), 2))
                    && args.iter().all(|a| self.fixed(*a))
            }
            _ => false,
        }
    }

    /// The bounds on parameters that `test` having the value `holds` shows.
    fn facts(&self, test: ExpId, holds: bool) -> Vec<(usize, Bound)> {
        let arena = &self.c.arena;
        match arena.exp_at(test).clone() {
            Exp::App { fun, args } if args.len() == 1 && self.is_op(fun, "not") => self.facts(args[0], !holds),
            Exp::App { fun, args } if args.len() == 2 => {
                let Some(op) = self.std_op(fun) else { return Vec::new() };
                // The bound `op`, holding or not, puts on its left operand.
                let left = match (op, holds) {
                    ("<" | "<=", true) | (">" | ">=", false) => vec![Bound::Upper],
                    ("<" | "<=", false) | (">" | ">=", true) => vec![Bound::Lower],
                    ("=", true) => vec![Bound::Lower, Bound::Upper],
                    _ => return Vec::new(),
                };
                let flip = |b: &Bound| if *b == Bound::Lower { Bound::Upper } else { Bound::Lower };
                let mut out = Vec::new();
                for (x, other, bounds) in
                    [(args[0], args[1], left.clone()), (args[1], args[0], left.iter().map(flip).collect())]
                {
                    if !self.fixed(other) {
                        continue;
                    }
                    for k in self.tracked(x) {
                        if let Tracked::Int { param, .. } = k {
                            out.extend(bounds.iter().map(|b| (param, *b)));
                        }
                    }
                }
                out
            }
            // `(and a b)` and `(or a b)`, as they are parsed.
            Exp::If { test: a, then: b, els } if holds && matches!(arena.exp_at(els), Exp::Bool(false)) => {
                let mut out = self.facts(a, true);
                out.extend(self.facts(b, true));
                out
            }
            Exp::If { test: a, then, els: b } if !holds && matches!(arena.exp_at(then), Exp::Bool(true)) => {
                let mut out = self.facts(a, false);
                out.extend(self.facts(b, false));
                out
            }
            _ => Vec::new(),
        }
    }

    /// A call of member `to` with `args`, from the member walked.
    fn call(&mut self, to: usize, args: &[ExpId]) {
        let unchanged = args
            .iter()
            .map(|a| {
                self.tracked(*a).iter().find_map(|k| match k {
                    Tracked::Part { param, strict: false, .. } => Some(*param),
                    _ => None,
                })
            })
            .collect();
        self.passed.push((self.current, to, unchanged));
        let tys = args
            .iter()
            .map(|a| {
                self.tracked(*a).iter().find_map(|k| match k {
                    Tracked::Part { ty, .. } => *ty,
                    Tracked::Int { .. } => None,
                })
            })
            .collect();
        self.arg_tys.push(tys);
        let mut g = Graph::new();
        let mut unbounded = None;
        let mut add = |from: (usize, Measure), to: (usize, Measure), strict: bool| {
            let e = g.entry((from, to)).or_insert(strict);
            *e |= strict;
        };
        for a in args {
            if self.written_part(*a) {
                unbounded.get_or_insert("a part of a list that may be written is no smaller: it may be cyclic");
            }
        }
        for (q, a) in args.iter().enumerate() {
            for k in self.tracked(*a) {
                match k {
                    Tracked::Part { param, strict, .. } => add((param, Measure::Part), (q, Measure::Part), strict),
                    Tracked::Int { param, offset } => {
                        let has = |b| self.guards.contains(&(param, b)) || (b == Bound::Lower && self.naturals.contains(&param));
                        if offset < 0 && !has(Bound::Lower) {
                            unbounded.get_or_insert("it counts down, but nothing fixed bounds the count below");
                        }
                        if offset > 0 && !has(Bound::Upper) {
                            unbounded.get_or_insert("it counts up, but nothing fixed bounds the count above");
                        }
                        if offset < 0 && has(Bound::Lower) {
                            add((param, Measure::Down), (q, Measure::Down), true);
                        } else if offset <= 0 {
                            add((param, Measure::Down), (q, Measure::Down), false);
                        }
                        if offset > 0 && has(Bound::Upper) {
                            add((param, Measure::Up), (q, Measure::Up), true);
                        } else if offset >= 0 {
                            add((param, Measure::Up), (q, Measure::Up), false);
                        }
                    }
                }
            }
        }
        self.calls.push((self.current, to, g));
        self.unbounded.push(unbounded);
    }
}

/// `e` under projections and ascriptions.
fn strip(c: &Checker, mut e: ExpId) -> ExpId {
    while let Exp::Proj { body, .. } | Exp::The { exp: body, .. } = c.arena.exp_at(e) {
        e = *body;
    }
    e
}

fn literal(c: &Checker, e: ExpId) -> Option<i64> {
    match c.arena.exp_at(e) {
        Exp::Int(k) => Some(*k),
        _ => None,
    }
}

fn compose(a: &Graph, b: &Graph) -> Graph {
    let mut out = Graph::new();
    for ((x, y), s1) in a {
        for ((y2, z), s2) in b {
            if y == y2 {
                let e = out.entry((*x, *z)).or_insert(false);
                *e |= *s1 || *s2;
            }
        }
    }
    out
}

enum Ends {
    Yes,
    No,
    TooMany,
}

/// The size-change criterion over the group's calls.
fn size_change_ends(calls: &[(usize, usize, Graph)]) -> Ends {
    let mut all: HashSet<(usize, usize, Graph)> = calls.iter().cloned().collect();
    let mut todo: Vec<(usize, usize, Graph)> = all.iter().cloned().collect();
    while let Some((f, g, a)) = todo.pop() {
        for (g2, h, b) in calls {
            if *g2 != g {
                continue;
            }
            let c = (f, *h, compose(&a, b));
            if !all.contains(&c) {
                if all.len() >= MOST_GRAPHS {
                    return Ends::TooMany;
                }
                all.insert(c.clone());
                todo.push(c);
            }
        }
    }
    let ends = all
        .iter()
        .filter(|(f, g, a)| f == g && compose(a, a) == *a)
        .all(|(_, _, a)| a.iter().any(|((x, y), strict)| x == y && *strict));
    if ends { Ends::Yes } else { Ends::No }
}

/// Why a group whose member `m` is named in `at` other than as a call's
/// operator may not end.
fn escape_why(m: &str, at: &str) -> String {
    format!("`{m}` is named in `{at}` other than as a call's operator: whoever is given it may call it again, with anything")
}

/// Whether the group's `calls` end, each with why it may not shrink; if
/// not, why not, `name` naming a call's ends.
fn verdict(calls: &[(usize, usize, Graph)], unbounded: &[Option<&'static str>], name: &dyn Fn(usize) -> String) -> Result<(), String> {
    match size_change_ends(calls) {
        Ends::Yes => Ok(()),
        Ends::TooMany => Err("the calls combine in too many ways to follow".into()),
        Ends::No => {
            let mut flat: Vec<String> = Vec::new();
            for ((from, to, g), unbounded) in calls.iter().zip(unbounded) {
                let mut s = format!("the call of `{}` in `{}`", name(*to), name(*from));
                if let Some(u) = unbounded {
                    s.push_str(&format!(" ({u})"));
                }
                // A call passing its caller's parameters on unchanged
                // is harmless; one passing nothing related to them, or
                // with a count unbounded or a part that may be cyclic,
                // is the one to look at.
                if (g.is_empty() || unbounded.is_some()) && !g.values().any(|strict| *strict) && !flat.contains(&s) {
                    flat.push(s);
                }
            }
            Err(if flat.is_empty() {
                "no argument keeps shrinking around every loop of calls".into()
            } else {
                format!("nothing smaller, or related, is passed by {}", flat.join(", "))
            })
        }
    }
}
