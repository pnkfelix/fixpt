//! Cost predictions in check mode, lowered (`docs/research/cost-predictions.md`
//! §4; `TODO.md` §366, step 4). Without `--check-cost-predictions`
//! (`CostPredictions::check`), nothing here is reached and lowering emits
//! what it emits for the program with its predictions deleted.
//!
//! In check mode:
//!
//! * A loop, a group of recursive bindings that call each other, one with
//!   a prediction (§2.3), is lowered twice: each member's iteration, which
//!   takes the activation's counter first, and each member's entry, which
//!   makes the counter (`%cp-activate`), calls its iteration, and settles
//!   the count when it returns (`%cp-done`). A call by name of a member from
//!   inside the group's bodies is an iteration: one more on the counter
//!   (`%cp-tick!`), then the member's iteration. A call from anywhere else
//!   is an activation, through the entry.
//! * A procedure whose parameters' types state predictions makes, at entry
//!   (a loop's, at its activation), a record of each level (`%cp-level`):
//!   its bound, its size where that is O(1), and the caller, read from the
//!   continuation mark its call was made under.
//! * A call of such a procedure, or a loop's activation, by a name whose
//!   binding states one, is made under a mark naming the callee: the
//!   caller's place, and the records of the caller's own parameters it
//!   passes on, by position. A loop activated on a parameter counts that
//!   parameter's level by its iterations.
//! * A bound is lowered as a thunk of the records whose sizes it names
//!   (`%cp-size`), evaluated when they are known.
//!
//! Not yet (step 4, rest): a level followed into another of the program's
//! procedures (walk summaries, §4.3), inner levels counted, the walking
//! operations' counting twins, and a loop's bound in terms of another
//! member's sizes when it is entered by that member.

use fixpt_read::{Span, Sym};

use crate::ast::{Exp, ExpId};
use crate::lower::Lowerer;
use crate::predict::{Prediction, PredictionSite};
use crate::sx::Sx;

/// Check mode's state while lowering.
#[derive(Default)]
pub(crate) struct CpState {
    /// Check mode's `k`, if on.
    pub on: Option<u32>,
    /// The global whose definition is being lowered.
    pub enclosing: Option<Sym>,
    /// Names made so far, to make the next fresh.
    fresh: usize,
    /// The loops whose iterations are being lowered, innermost last.
    groups: Vec<Group>,
    /// The level records in scope, innermost last.
    records: Vec<Rec>,
    /// Procedures bound locally whose bindings state a prediction: name,
    /// value's place, and how many locals were bound when it was.
    procs: Vec<(Sym, Span, usize)>,
    /// Lowering a bound: its sizes' names are records'.
    in_bound: bool,
    /// The records a bound being lowered names.
    used: Vec<Sx>,
}

impl CpState {
    pub(crate) fn new(on: Option<u32>) -> CpState {
        CpState { on, ..Default::default() }
    }
}

struct Group {
    /// Each member, and its iteration's Scheme name.
    members: Vec<(Sym, Sx)>,
    counter: Sx,
    /// How many locals were bound when the group's bodies began.
    depth: usize,
}

struct Rec {
    /// The level's name, `#:of-size`, if it has one.
    name: Option<Sym>,
    /// The parameter it is a level of.
    param: Sym,
    var: Sx,
    /// Whether it is the parameter's outer level, the one its value is.
    outer: bool,
    /// How many locals were bound when it was made.
    depth: usize,
}

impl Lowerer<'_> {
    fn preds(&self) -> &[Prediction] {
        &self.c.predictions.all
    }

    fn fresh(&mut self, what: &str) -> Sx {
        self.cp.fresh += 1;
        Sx::sym(format!("%cp.{what}{}", self.cp.fresh))
    }

    fn place(&self, span: Span) -> String {
        self.c.predictions.place(span)
    }

    fn id(&self, span: Span, more: &str) -> Sx {
        Sx::quote(Sx::sym(format!("%cp:{}:{}{more}", span.file.0, span.start)))
    }

    fn name_of(&self, s: Sym) -> &str {
        self.c.interner.name(s)
    }

    /// Whether `s`, a local bound when `depth` were, is bound again since.
    fn rebound(&self, s: Sym, depth: usize) -> bool {
        self.locals.get(depth..).is_some_and(|l| l.contains(&s))
    }

    /// The loop prediction of the binding whose value is at `value`.
    fn loop_prediction(&self, value: Span) -> Option<Prediction> {
        let b = self.c.predictions.bindings.iter().rev().find(|b| b.value == value)?;
        self.preds().iter().rev().find(|p| matches!(&p.site, PredictionSite::Binding { form, .. } if *form == b.form)).cloned()
    }

    /// The parameter predictions of the procedure whose value is at
    /// `value`, by parameter and level, outer levels first.
    fn param_predictions(&self, value: Span) -> Vec<Prediction> {
        let ty = self.c.predictions.bindings.iter().rev().find(|b| b.value == value).map(|b| b.ty);
        let mut out: Vec<Prediction> = self
            .preds()
            .iter()
            .filter(|p| match &p.site {
                PredictionSite::Param { subr, .. } => Some(*subr) == ty,
                PredictionSite::LambdaParam { lambda, .. } => *lambda == value,
                _ => false,
            })
            .cloned()
            .collect();
        let key = |p: &Prediction| match &p.site {
            PredictionSite::Param { index, path, .. } | PredictionSite::LambdaParam { index, path, .. } => (*index, path.len()),
            _ => (0, 0),
        };
        out.sort_by_key(key);
        // A form read again records its predictions again.
        out.dedup_by(|a, b| key(a) == key(b));
        out
    }

    fn written(&self, p: &Prediction) -> String {
        match &p.at_most {
            Some(e) => self.c.syn_ref(|c| e.get().written(&c.interner)),
            None => String::new(),
        }
    }

    /// `p`'s bound as a thunk of the records it names, and their list; `#f`
    /// and none if it bounds nothing. A constant bound is given as its
    /// `(p . threshold)` itself, worked out here once, since `k` is known.
    fn bound(&mut self, p: &Prediction) -> (Sx, Sx) {
        let Some(e) = p.exp.filter(|_| p.at_most.is_some()) else {
            return (Sx::Bool(false), Sx::quote(Sx::List(Vec::new())));
        };
        if let (Exp::Int(n), Some(k)) = (self.c.arena.exp_at(e), self.cp.on) {
            let bits = 64 - (*n).max(0).leading_zeros() + k;
            if bits < 127 {
                let pair = Sx::Dotted(vec![Sx::int(*n)], Box::new(Sx::int(1i128 << bits)));
                return (Sx::quote(pair), Sx::quote(Sx::List(Vec::new())));
            }
        }
        let locals = std::mem::take(&mut self.locals);
        self.cp.in_bound = true;
        self.cp.used.clear();
        let x = self.go(e);
        self.cp.in_bound = false;
        self.locals = locals;
        let mut used = std::mem::take(&mut self.cp.used);
        used.dedup();
        (Sx::call("lambda", [Sx::List(Vec::new()), x]), Sx::call("list", used))
    }

    /// In a bound, a size's name: its record's size.
    pub(crate) fn cp_size(&mut self, s: Sym) -> Option<Sx> {
        if !self.cp.in_bound {
            return None;
        }
        let var = self.cp.records.iter().rev().find(|r| r.name == Some(s))?.var.clone();
        self.cp.used.push(var.clone());
        Some(Sx::call("%cp-size", [var]))
    }

    /// Check mode's lowering of `e`, where it differs.
    pub(crate) fn cp_go(&mut self, e: ExpId) -> Option<Sx> {
        self.cp.on?;
        if self.cp.in_bound {
            return None;
        }
        match self.c.arena.exp_at(e).clone() {
            Exp::Lambda { params, body } => self.cp_lambda(e, &params, body),
            Exp::App { fun, args } => match self.walk_prediction(e) {
                Some(p) => Some(self.cp_walk(e, fun, &args, &p)),
                None => self.cp_app(e, fun, &args),
            },
            Exp::Letrec { bindings, body } => {
                let members: Vec<(Sym, ExpId)> = bindings.iter().map(|(n, _, init)| (*n, *init)).collect();
                if !members.iter().any(|(_, init)| self.states_one(*init)) {
                    return None;
                }
                let depth = self.locals.len();
                let procs = self.cp.procs.len();
                self.locals.extend(members.iter().map(|(n, _)| *n));
                self.note_procs(&members);
                let inits = self.cp_inits(&members);
                let b = self.go(body);
                self.locals.truncate(depth);
                self.cp.procs.truncate(procs);
                let bs = members.iter().zip(inits).map(|((n, _), i)| Sx::List(vec![self.local(*n), i])).collect::<Vec<_>>();
                Some(Sx::call("letrec*", [Sx::List(bs), b]))
            }
            _ => None,
        }
    }

    /// The prediction on call `e` of a walking operation, if it states one.
    fn walk_prediction(&self, e: ExpId) -> Option<Prediction> {
        let at = self.c.arena.span_of(e);
        self.preds().iter().rev().find(|p| matches!(&p.site, PredictionSite::Call { call, .. } if *call == at)).cloned()
    }

    /// Call `e` of a walking operation, stating `p`: its arguments, each
    /// once, measured before the call, whose cost is their length. The
    /// operation walks them anyway, so measuring adds work of the same
    /// order; it may walk less (`list-tail`), never more.
    fn cp_walk(&mut self, e: ExpId, fun: ExpId, args: &[ExpId], p: &Prediction) -> Sx {
        let op = match &p.site {
            PredictionSite::Call { op, .. } => self.name_of(*op).to_owned(),
            _ => unreachable!("a walking call's prediction"),
        };
        let what = match self.cp.enclosing {
            Some(enc) => format!("call of `{op}` in `{}`", self.name_of(enc)),
            None => format!("call of `{op}`"),
        };
        let blame = match self.cp.enclosing {
            Some(enc) => format!("`{}`: the call walks past the bound it states", self.name_of(enc)),
            None => "the call walks past the bound it states".to_owned(),
        };
        let span = self.c.arena.span_of(e);
        let info = Sx::quote(Sx::List(vec![Sx::Str(self.place(p.span)), Sx::Str(what), Sx::Str(self.written(p)), Sx::Str(blame), Sx::sym(format!("%cp:{}:{}", span.file.0, span.start))]));
        let (thunk, names) = self.bound(p);
        let k = self.cp.on.unwrap_or(1);
        let vars: Vec<Sx> = args.iter().map(|_| self.fresh("a")).collect();
        let binds: Vec<Sx> = vars.iter().zip(args).map(|(v, a)| Sx::List(vec![v.clone(), self.go(*a)])).collect();
        let mut call = vec![self.go(fun)];
        call.extend(vars.iter().cloned());
        let measure = Sx::call("%cp-walk", [info, thunk, names, Sx::int(k as i64), Sx::call("list", vars)]);
        Sx::call("let*", [Sx::List(binds), measure, Sx::List(call)])
    }

    /// Whether the binding whose value is `init` states a prediction.
    fn states_one(&self, init: ExpId) -> bool {
        let at = self.c.arena.span_of(init);
        matches!(self.c.arena.exp_at(init), Exp::Lambda { .. }) && (self.loop_prediction(at).is_some() || !self.param_predictions(at).is_empty())
    }

    fn note_procs(&mut self, members: &[(Sym, ExpId)]) {
        for (n, init) in members {
            if self.states_one(*init) {
                let depth = self.locals.len();
                self.cp.procs.push((*n, self.c.arena.span_of(*init), depth));
            }
        }
    }

    /// A procedure's parameters' records made, in scope after; the
    /// `let*` bindings making them, and each outer level's, by position.
    fn make_records(&mut self, value: Span, params: &[Sym]) -> (Vec<Sx>, Vec<(usize, Sx)>) {
        let k = self.cp.on.unwrap_or(1);
        let mut binds = Vec::new();
        let mut outer = Vec::new();
        let owner = self.c.predictions.bindings.iter().rev().find(|b| b.value == value).map(|b| format!("`{}`", self.name_of(b.name))).unwrap_or_else(|| "a `lambda`".into());
        for p in self.param_predictions(value) {
            let (PredictionSite::Param { index, path, .. } | PredictionSite::LambdaParam { index, path, .. }) = &p.site else { continue };
            let Some(&param) = params.get(*index) else { continue };
            let (thunk, names) = self.bound(&p);
            let level = if path.is_empty() { String::new() } else { format!(", level {}", path.len() + 1) };
            let what = format!("parameter `{}` of {owner}{level}", self.name_of(param));
            let info = Sx::quote(Sx::List(vec![Sx::Str(self.place(p.span)), Sx::Str(what), Sx::Str(self.written(&p)), Sx::Str(String::new()), Sx::sym(format!("%cp:{}:{}", p.span.file.0, p.span.start))]));
            let var = self.fresh("r");
            // An inner level is not counted yet: no value to measure.
            let v = if path.is_empty() { self.local(param) } else { Sx::Bool(false) };
            let make = Sx::call("%cp-level", [info, thunk, names, Sx::int(k as i64), self.id(value, ""), v]);
            binds.push(Sx::List(vec![var.clone(), make]));
            if path.is_empty() {
                outer.push((*index, var.clone()));
            }
            let depth = self.locals.len();
            self.cp.records.push(Rec { name: p.of_size, param, var, outer: path.is_empty(), depth });
        }
        (binds, outer)
    }

    /// A `lambda` whose parameters state predictions: its records made at
    /// entry.
    fn cp_lambda(&mut self, e: ExpId, params: &[(Sym, Option<crate::ast::TyId>)], body: ExpId) -> Option<Sx> {
        let value = self.c.arena.span_of(e);
        if self.param_predictions(value).is_empty() {
            return None;
        }
        let names: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
        let depth = self.locals.len();
        let records = self.cp.records.len();
        self.locals.extend_from_slice(&names);
        let (binds, _) = self.make_records(value, &names);
        let b = self.go(body);
        self.locals.truncate(depth);
        self.cp.records.truncate(records);
        let ps: Vec<Sx> = names.iter().map(|n| self.local(*n)).collect();
        Some(Sx::call("lambda", [Sx::List(ps), Sx::call("let*", [Sx::List(binds), b])]))
    }

    /// The members of a group of recursive bindings, lowered, each loop
    /// among them that states a prediction counted (`lower_cost` above).
    /// Their names are in scope.
    pub(crate) fn cp_inits(&mut self, members: &[(Sym, ExpId)]) -> Vec<Sx> {
        let n = members.len();
        let names: Vec<Sym> = members.iter().map(|(m, _)| *m).collect();
        // Who calls whom, by name, among them.
        let mut edges = vec![Vec::new(); n];
        for (i, (_, init)) in members.iter().enumerate() {
            for x in crate::ids::subtrees(self.c, &[*init]) {
                if let Exp::App { fun, .. } = self.c.arena.exp_at(x)
                    && let Exp::Var(s) = self.c.arena.exp_at(*fun)
                    && let Some(j) = names.iter().position(|m| m == s)
                {
                    edges[i].push(j);
                }
            }
        }
        let mut out: Vec<Option<Sx>> = vec![None; n];
        for group in crate::predict_lint::strongly_connected(&edges) {
            let looping = group.len() > 1 || edges[group[0]].contains(&group[0]);
            let lambdas = group.iter().all(|&g| matches!(self.c.arena.exp_at(members[g].1), Exp::Lambda { .. }));
            let pred = group.iter().find_map(|&g| self.loop_prediction(self.c.arena.span_of(members[g].1)).map(|p| (g, p)));
            if let (true, true, Some((by, p))) = (looping, lambdas, pred) {
                let mut sorted = group.clone();
                sorted.sort();
                for (g, code) in self.lower_loop(members, &sorted, by, &p) {
                    out[g] = Some(code);
                }
            }
        }
        members.iter().zip(out).map(|((_, init), code)| code.unwrap_or_else(|| self.go(*init))).collect()
    }

    /// Loop `group` of `members`, predicted by `p` on member `by`: each
    /// member's entry.
    fn lower_loop(&mut self, members: &[(Sym, ExpId)], group: &[usize], by: usize, p: &Prediction) -> Vec<(usize, Sx)> {
        let k = self.cp.on.unwrap_or(1);
        let counter = self.fresh("c");
        let tag = self.cp.fresh;
        let lambda = |l: &Self, g: usize| match l.c.arena.exp_at(members[g].1).clone() {
            Exp::Lambda { params, body } => (params.iter().map(|(n, _)| *n).collect::<Vec<Sym>>(), body),
            _ => unreachable!("a loop's members are lambdas"),
        };
        let iters: Vec<(Sym, Sx)> = group.iter().map(|&g| (members[g].0, Sx::sym(format!("fx%cp{tag}.{}", self.name_of(members[g].0))))).collect();
        // The iterations, the group's calls of its own counted.
        self.cp.groups.push(Group { members: iters.clone(), counter: counter.clone(), depth: self.locals.len() });
        let mut defs = Vec::new();
        for (i, &g) in group.iter().enumerate() {
            let (params, body) = lambda(self, g);
            let mut ps = vec![counter.clone()];
            ps.extend(params.iter().map(|n| self.local(*n)));
            let b = self.body(&params, body);
            // Each parameter as the iteration begins, kept if a record
            // listens: a walk that ends at `nil` was of the whole level.
            let lasts = Sx::sym("%cp.lasts");
            let mut store = vec![Sx::sym("begin")];
            store.extend(ps[1..].iter().enumerate().map(|(j, p)| prim("vector-set!", [lasts.clone(), Sx::int(j as i64), p.clone()])));
            let kept = Sx::call("if", [lasts.clone(), Sx::List(store), Sx::Bool(false)]);
            let listened = prim("vector-ref", [counter.clone(), Sx::int(8)]);
            let b = Sx::call("begin", [Sx::call("let", [Sx::List(vec![Sx::List(vec![lasts, listened])]), kept]), b]);
            defs.push(Sx::List(vec![iters[i].1.clone(), Sx::call("lambda", [Sx::List(ps), b])]));
        }
        self.cp.groups.pop();
        // What a report on it says.
        let name = self.name_of(members[by].0).to_owned();
        let form = self.c.predictions.bindings.iter().rev().find(|b| b.value == self.c.arena.span_of(members[by].1)).map(|b| b.form).unwrap_or(p.span);
        let (what, blamed) = match self.cp.enclosing.map(|s| self.name_of(s).to_owned()) {
            Some(enc) if enc != name => (format!("loop `{name}` in `{enc}`"), enc),
            _ => (format!("loop `{name}`"), name.clone()),
        };
        let sized = !p.scope.is_empty() && self.written(p).chars().any(|c| c.is_alphabetic());
        let blame = format!("`{blamed}`: the loop runs past the bound it states{}", if sized { " in terms of its inputs" } else { "" });
        let info = Sx::quote(Sx::List(vec![Sx::Str(self.place(form)), Sx::Str(what), Sx::Str(self.written(p)), Sx::Str(blame), Sx::sym(format!("%cp:{}:{}", form.file.0, form.start))]));
        let own_names: Vec<Sym> = self.param_predictions(self.c.arena.span_of(members[by].1)).iter().filter_map(|q| q.of_size).collect();
        // Each member's entry.
        let mut out = Vec::new();
        for (i, &g) in group.iter().enumerate() {
            let value = self.c.arena.span_of(members[g].1);
            let (params, _) = lambda(self, g);
            let depth = self.locals.len();
            let records = self.cp.records.len();
            self.locals.extend_from_slice(&params);
            let (binds, outer) = self.make_records(value, &params);
            // The bound, where its names are in scope here.
            let names_own = p.exp.is_some_and(|e| crate::ids::subtrees(self.c, &[e]).iter().any(|x| matches!(self.c.arena.exp_at(*x), Exp::Var(s) if own_names.contains(s))));
            let (thunk, names) = if g == by || !names_own { self.bound(p) } else { (Sx::Bool(false), Sx::quote(Sx::List(Vec::new()))) };
            self.locals.truncate(depth);
            self.cp.records.truncate(records);
            let ps: Vec<Sx> = params.iter().map(|n| self.local(*n)).collect();
            let own = Sx::call("list", outer.into_iter().map(|(j, r)| Sx::call("cons", [Sx::int(j as i64), r])).collect::<Vec<_>>());
            let activate = Sx::call("%cp-activate", [info.clone(), thunk, names, Sx::int(k as i64), self.id(value, ""), own, Sx::call("list", ps.clone())]);
            let mut call = vec![iters[i].1.clone(), counter.clone()];
            call.extend(ps.iter().cloned());
            let run = Sx::call("let", [Sx::List(vec![Sx::List(vec![counter.clone(), activate])]), Sx::call("%cp-done", [counter.clone(), Sx::List(call)])]);
            let entry = Sx::call("lambda", [Sx::List(ps), Sx::call("let*", [Sx::List(binds), run])]);
            out.push((g, Sx::call("letrec*", [Sx::List(defs.clone()), entry])));
        }
        out
    }

    /// A call, where check mode changes it: an iteration of a loop being
    /// lowered, or a call of a procedure that states a prediction, made
    /// under a mark naming it.
    fn cp_app(&mut self, e: ExpId, fun: ExpId, args: &[ExpId]) -> Option<Sx> {
        let Exp::Var(s) = self.c.arena.exp_at(fun).clone() else { return None };
        // An iteration.
        let found = self.cp.groups.iter().rev().find_map(|g| {
            let iter = g.members.iter().find(|(m, _)| *m == s)?.1.clone();
            (!self.rebound(s, g.depth)).then(|| (iter, g.counter.clone()))
        });
        if let Some((iter, counter)) = found {
            let mut call = vec![iter, counter.clone()];
            call.extend(args.iter().map(|a| self.go(*a)));
            return Some(Sx::call("begin", [tick(&counter), Sx::List(call)]));
        }
        // A call of a procedure that states a prediction.
        let value = match self.cp.procs.iter().rev().find(|(n, _, _)| *n == s) {
            Some((_, v, depth)) if !self.rebound(s, *depth) => *v,
            Some(_) => return None,
            None if self.locals.contains(&s) => return None,
            None => self.c.predictions.bindings.iter().rev().find(|b| b.global && b.name == s && (self.loop_prediction(b.value).is_some() || !self.param_predictions(b.value).is_empty()))?.value,
        };
        let records: Vec<Sx> = args
            .iter()
            .enumerate()
            .filter_map(|(j, a)| {
                let Exp::Var(v) = self.c.arena.exp_at(*a) else { return None };
                let r = self.cp.records.iter().rev().find(|r| r.param == *v && r.outer)?;
                (!self.rebound(*v, r.depth)).then(|| Sx::call("cons", [Sx::int(j as i64), r.var.clone()]))
            })
            .collect();
        let caller = match self.cp.enclosing {
            Some(enc) => format!("`{}`, at {}", self.name_of(enc), self.place(self.c.arena.span_of(e))),
            None => format!("at {}", self.place(self.c.arena.span_of(e))),
        };
        let mut call = vec![self.go(fun)];
        call.extend(args.iter().map(|a| self.go(*a)));
        // With no records, a constant: nothing to allocate per call.
        let mark = if records.is_empty() {
            let Sx::List(id) = self.id(value, "") else { unreachable!("an id is quoted") };
            Sx::quote(Sx::Vector(vec![id[1].clone(), Sx::Str(caller), Sx::List(Vec::new())]))
        } else {
            Sx::call("vector", [self.id(value, ""), Sx::Str(caller), Sx::call("list", records)])
        };
        Some(Sx::call("with-continuation-mark", [Sx::sym("%cp-key"), mark, Sx::List(call)]))
    }
}

/// One more iteration on `counter`: an add, and a compare with the next
/// count of interest, past which `%cp-tick!` looks (`runtime.scm`).
fn tick(counter: &Sx) -> Sx {
    let count = || prim("vector-ref", [counter.clone(), Sx::int(4)]);
    let set = prim("vector-set!", [counter.clone(), Sx::int(4), prim("+", [count(), Sx::int(1)])]);
    let check = Sx::call("if", [prim("eqv?", [count(), prim("vector-ref", [counter.clone(), Sx::int(7)])]), Sx::call("%cp-tick!", [counter.clone()]), Sx::Bool(false)]);
    Sx::call("begin", [set, check])
}

/// A call of standard Scheme primitive `op`, claimed `integrable` as
/// `Lowerer::annotate` claims the program's own: the runtime defines none of
/// these names again, so the call may skip the global.
fn prim<const N: usize>(op: &str, args: [Sx; N]) -> Sx {
    let note = Sx::List(vec![Sx::sym("%fx-note"), Sx::call("integrable", [Sx::sym(op)]), Sx::call("basis", [Sx::sym("checked")])]);
    Sx::call("begin", [Sx::quote(note), Sx::call(op, args)])
}
