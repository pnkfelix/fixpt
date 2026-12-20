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
//! * A level is followed into the program's other procedures (§4.3, Q6):
//!   each procedure's *walk summary*, the positions of the parameters
//!   whose outer level it walks, is worked out as it is lowered: a loop's,
//!   the positions every iteration takes apart; any other procedure's,
//!   those it applies a walking operation to or passes at a position its
//!   callee walks. A procedure that walks one reads, at entry, the records
//!   its caller's mark hands it (`%cp-handed`), and passes them on as it
//!   passes the parameter; a loop counts against them, unpredicted or not,
//!   and a walking operation measures for them (`%cp-feed`). The design
//!   note's hidden argument is the mark: it names its callee, so each
//!   procedure has one way of being called in check mode.
//! * A tail of a parameter, `(cdr l)` and so on, carries the parameter's
//!   records with the pairs before it (`%cp-tail`): a walk of the tail that
//!   counts `n` counts `n + d` of the level, since `cdr` of `nil` fails.
//! * A loop's first iteration, the one entered with a count of 0 (each
//!   later one is entered after a tick), has the entry's parameters, so
//!   the entry's records are theirs there (`First`): a loop that does not
//!   step a list can still measure it, by handing it to a walk then.
//!
//!   At a position every iteration passes unchanged they are the entry's
//!   in every iteration, and records its caller handed it hold there too.
//! * A loop's parameter prediction holds at its iterations' calls: an
//!   iteration makes its own records where the entry's do not cover its
//!   values (`remade`), blaming the loop.
//!
//! By fuel (`--cost-prediction-fuel N`, `CpState::fuel`), none of the
//! above but the loops: each predicted loop's entry runs it under
//! `%cpf-run`, which samples the machine's steps around it and charges the
//! loop its own, against `N` per iteration of its bound; a bound's sizes
//! are its parameters measured as it starts (`fuel_size`).
//!
//! Not yet: inner levels counted; a stepped position's later iterations
//! passing a level on; and a loop's bound in terms of another member's sizes when it is
//! entered by that member.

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
    /// Procedures bound locally whose bindings state a prediction, or that
    /// walk a parameter (their summary): name, value's place, and how many
    /// locals were bound when it was.
    procs: Vec<(Sym, Span, usize)>,
    /// The parameters whose levels the procedure being lowered was handed
    /// records for, by its caller's mark.
    hands: Vec<Hand>,
    /// Lowering a bound: its sizes' names are records'.
    in_bound: bool,
    /// The records a bound being lowered names.
    used: Vec<Sx>,
    /// The sizes in scope of the bound being lowered (`Prediction::scope`).
    sizes: Vec<Sym>,
    /// The first iterations being lowered, innermost last: their parameters
    /// are, while the flag is true, the values the loop was entered with.
    firsts: Vec<First>,
    /// Check mode by fuel (`CostPredictions::fuel`): the steps allowed a
    /// predicted loop per unit of its bound.
    fuel: Option<u64>,
    /// By fuel, lowering a bound: whether it names a size not measurable
    /// where the loop starts, so that its comparison is undecided.
    unknown: bool,
    /// By fuel, lowering a bound: the locals bound where the loop starts.
    bound_locals: Vec<Sym>,
}

/// An iteration of a loop, lowered within an entry, whose parameters at
/// some positions are the entry's: at a position every iteration passes
/// unchanged, always; at any other, in the first iteration, flagged by
/// `flag` (the count is 0 only there, each later one entered after a
/// tick), and then only in the entry member's own. There the entry's
/// records are theirs.
struct First {
    flag: Sx,
    /// Where in `locals` the iteration's parameters are bound.
    at: usize,
    params: Vec<Sym>,
    /// By position, the entry's records there, and whether only in the
    /// first iteration.
    recs: Vec<(usize, Src, bool)>,
}

/// How a loop's iterations pass its positions on (`loop_positions`).
struct Shape {
    stepped: Vec<usize>,
    unchanged: Vec<usize>,
}

/// Where an entry's records at a position are.
#[derive(Clone)]
enum Src {
    /// One the entry made, its parameter's outer level.
    Own(Sx),
    /// Those the caller handed it, in `%cp-handed`'s list.
    Handed(Sx),
}

impl CpState {
    pub(crate) fn new(on: Option<u32>, fuel: Option<u64>) -> CpState {
        CpState { on, fuel: fuel.filter(|_| on.is_some()), ..Default::default() }
    }
}

struct Group {
    /// Each member, and its iteration's Scheme name.
    members: Vec<(Sym, Sx)>,
    /// The activation's counter; none by fuel, which counts nothing.
    counter: Option<Sx>,
    /// How many locals were bound when the group's bodies began.
    depth: usize,
}

/// A parameter at `pos` whose records, handed by the caller, are in `var`
/// (`%cp-handed`'s list, by position).
struct Hand {
    param: Sym,
    pos: usize,
    var: Sx,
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
    /// Its prediction's place.
    span: Span,
    /// Its kind, if it has one (`LevelKind`): `%cp-measure`'s.
    kind: Option<&'static str>,
}

/// Records made in a loop's iteration (`make_records`): the caller to
/// blame, the loop member itself; and, in the entry member's iteration,
/// the first-iteration flag and the entry's records, by prediction, which
/// the first iteration reuses, its values being the entry's.
struct InIteration {
    caller: String,
    first: Option<(Sx, Vec<(Span, Sx)>)>,
}

/// Operations that take a list apart: an iteration's argument made by one
/// steps the walk (`summarize`), by one pair, so a walk that reaches `nil`
/// was of as many pairs as iterations (`%cp-done`). FX-26 has no `cddr`.
const TAKING_APART: &[&str] = &["cdr"];

/// How check mode measures a walking operation: what it walks, and how.
enum Plan {
    /// Each argument at these positions, whole, a value of this kind
    /// (`%cp-measure`): measured before the call, at the cost of the walk.
    Whole(&'static str, Vec<usize>),
    /// From the argument at the first position to the one at the second:
    /// `substring`'s `start` and `end`.
    Span(usize, usize),
    /// Two lists compared, as far as they are equal: counted after the
    /// call by a walk as far (`%cp-equal-steps`).
    Compare,
}

impl Plan {
    /// Whether it counts the list at position `i`: what a walk summary
    /// looks for.
    fn counts_list(&self, i: usize) -> bool {
        match self {
            Plan::Whole(kind, at) => *kind == "list" && at.contains(&i),
            Plan::Span(..) => false,
            Plan::Compare => i < 2,
        }
    }
}

/// `op`'s plan, called with `n` arguments: `append` walks all but its last;
/// `equal?` stops at the first difference.
fn walk_plan(op: &str, n: usize) -> Plan {
    match op {
        "append" => Plan::Whole("list", (0..n.saturating_sub(1).max(1).min(n)).collect()),
        "reverse" | "list-length" | "length" | "list->array" | "list->string" => Plan::Whole("list", vec![0]),
        "array->list" => Plan::Whole("array", vec![0]),
        "string-append" => Plan::Whole("string", (0..n).collect()),
        "string-copy" | "string->list" => Plan::Whole("string", vec![0]),
        "substring" if n == 3 => Plan::Span(1, 2),
        "substring" => Plan::Whole("string", Vec::new()),
        "equal?" => Plan::Compare,
        "mapping-for-each" => Plan::Whole("mapping", vec![0]),
        _ => Plan::Whole("list", (0..n).collect()),
    }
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

    /// The walk summary of the procedure whose value is at `value`.
    fn walks_of(&self, value: Span) -> Vec<usize> {
        self.c.predictions.walks.lock().expect("summaries").get(&value).cloned().unwrap_or_default()
    }

    fn set_walks(&self, value: Span, walks: Vec<usize>) {
        self.c.predictions.walks.lock().expect("summaries").insert(value, walks);
    }

    /// Whether anything within `root` binds `name` again: a parameter, a
    /// `let` or `letrec` binding, an arm's names; a module or a `with`
    /// may bind any.
    fn rebinds(&self, root: ExpId, name: Sym) -> bool {
        crate::ids::subtrees(self.c, &[root]).into_iter().any(|x| match self.c.arena.exp_at(x) {
            Exp::Lambda { params, .. } => params.iter().any(|(n, _)| *n == name),
            Exp::Letrec { bindings, .. } => bindings.iter().any(|(n, _, _)| *n == name),
            Exp::Let { bindings, .. } => bindings.iter().any(|(n, _)| *n == name),
            Exp::TagCase { arms, els, .. } => arms.iter().any(|a| a.names().contains(&name)) || els.as_ref().is_some_and(|(n, _)| *n == name),
            Exp::Module(_) | Exp::With { .. } => true,
            _ => false,
        })
    }

    /// The standard operation application `e` applies, if any.
    fn operation(&self, e: ExpId) -> Option<&str> {
        self.c.facts.standard_operator.get(&e).map(|s| self.name_of(*s))
    }

    /// The procedure a call by name `s` reaches, where check mode may
    /// mark it: a local one that states a prediction or walks a
    /// parameter, or such a global; its value's place.
    fn callee(&self, s: Sym) -> Option<Span> {
        match self.cp.procs.iter().rev().find(|(n, _, _)| *n == s) {
            Some((_, v, depth)) if !self.rebound(s, *depth) => Some(*v),
            Some(_) => None,
            None if self.locals.contains(&s) => None,
            None => self
                .c
                .predictions
                .global_values
                .lock()
                .expect("globals")
                .get(&s)
                .copied()
                .filter(|v| self.loop_prediction(*v).is_some() || !self.param_predictions(*v).is_empty() || !self.walks_of(*v).is_empty()),
        }
    }

    /// Who calls whom by name among `members`, and their strongly connected
    /// groups, callees first.
    fn groups_of(&self, members: &[(Sym, ExpId)]) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
        let names: Vec<Sym> = members.iter().map(|(m, _)| *m).collect();
        let mut edges = vec![Vec::new(); members.len()];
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
        let groups = crate::predict_lint::strongly_connected(&edges);
        (edges, groups)
    }

    fn lambda_of(&self, init: ExpId) -> Option<(Vec<Sym>, ExpId)> {
        match self.c.arena.exp_at(init) {
            Exp::Lambda { params, body } => Some((params.iter().map(|(n, _)| *n).collect(), *body)),
            _ => None,
        }
    }

    /// The walk summaries of `members`, a group of bindings whose names are
    /// in scope, worked out and kept (`walks_of`). A loop walks the
    /// positions every iteration takes apart: each call of a member from
    /// the group's bodies passes there `cdr` (or the like) of the caller's
    /// parameter at the same position, so the count of iterations is at
    /// most the level's length. Any other procedure walks a parameter it
    /// gives a walking operation, or passes at a position its callee
    /// walks, to a fixed point among the members.
    fn summarize(&mut self, members: &[(Sym, ExpId)]) {
        // By fuel, nothing is followed into callees.
        if self.cp.fuel.is_some() {
            return;
        }
        // The groups bound within them first, innermost first: a member may
        // walk a level by one.
        let roots: Vec<ExpId> = members.iter().map(|(_, e)| *e).collect();
        let mut inner: Vec<ExpId> = crate::ids::subtrees(self.c, &roots).into_iter().filter(|x| matches!(self.c.arena.exp_at(*x), Exp::Letrec { .. })).collect();
        inner.sort_by_key(|x| {
            let s = self.c.arena.span_of(*x);
            (s.end - s.start, s.start)
        });
        for x in inner {
            let Exp::Letrec { bindings, .. } = self.c.arena.exp_at(x) else { continue };
            let group: Vec<(Sym, ExpId)> = bindings.iter().map(|(n, _, init)| (*n, *init)).collect();
            self.summarize_group(&group);
        }
        self.summarize_group(members);
    }

    fn summarize_group(&mut self, members: &[(Sym, ExpId)]) {
        let (edges, groups) = self.groups_of(members);
        let names: Vec<Sym> = members.iter().map(|(m, _)| *m).collect();
        let mut looping = vec![false; members.len()];
        for group in &groups {
            let lambdas: Option<Vec<(Vec<Sym>, ExpId)>> = group.iter().map(|&g| self.lambda_of(members[g].1)).collect();
            let Some(lambdas) = lambdas else { continue };
            if !(group.len() > 1 || edges[group[0]].contains(&group[0])) {
                continue;
            }
            group.iter().for_each(|&g| looping[g] = true);
            // The positions it counts, and those a body hands to a walker,
            // which an iteration measures for the entry's records where its
            // value is the entry's (`First`).
            let mut walks = self.loop_positions(members, group, |c| TAKING_APART.contains(&c));
            let skip: Vec<Sym> = group.iter().map(|&g| names[g]).collect();
            let arity = lambdas.iter().map(|(ps, _)| ps.len()).min().unwrap_or(0);
            for j in 0..arity {
                if !walks.contains(&j) && lambdas.iter().any(|(ps, b)| !self.rebinds(*b, ps[j]) && self.passes_to_walker(*b, ps[j], &names, members, &skip)) {
                    walks.push(j);
                }
            }
            walks.sort();
            for &g in group {
                self.set_walks(self.c.arena.span_of(members[g].1), walks.clone());
            }
        }
        // The others, to a fixed point: a member's callees among them first.
        let others: Vec<usize> = (0..members.len()).filter(|&i| !looping[i] && self.lambda_of(members[i].1).is_some()).collect();
        others.iter().for_each(|&i| self.set_walks(self.c.arena.span_of(members[i].1), Vec::new()));
        loop {
            let mut changed = false;
            for &i in &others {
                let (params, body) = self.lambda_of(members[i].1).expect("a lambda");
                let value = self.c.arena.span_of(members[i].1);
                let mut walks = self.walks_of(value);
                for (j, p) in params.iter().enumerate() {
                    if walks.contains(&j) || self.rebinds(body, *p) {
                        continue;
                    }
                    if self.passes_to_walker(body, *p, &names, members, &[]) {
                        walks.push(j);
                    }
                }
                walks.sort();
                if walks != self.walks_of(value) {
                    self.set_walks(value, walks);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// The positions of loop `group` of `members` at which every call of a
    /// member from the group's bodies passes the caller's parameter there,
    /// taken apart by an operation `by` accepts (`TAKING_APART`: the
    /// positions it steps), or, if `by` accepts `""`, itself (those it
    /// passes unchanged); a position a body binds again is neither.
    fn loop_positions(&self, members: &[(Sym, ExpId)], group: &[usize], by: impl Fn(&str) -> bool) -> Vec<usize> {
        let lambdas: Vec<(Vec<Sym>, ExpId)> = group.iter().filter_map(|&g| self.lambda_of(members[g].1)).collect();
        let arity = lambdas.iter().map(|(ps, _)| ps.len()).min().unwrap_or(0);
        let mut at: Vec<usize> = (0..arity).collect();
        for (params, body) in &lambdas {
            at.retain(|&j| !self.rebinds(*body, params[j]));
            for x in crate::ids::subtrees(self.c, &[*body]) {
                let Exp::App { fun, args } = self.c.arena.exp_at(x) else { continue };
                let Exp::Var(s) = self.c.arena.exp_at(*fun) else { continue };
                if !group.iter().any(|&g| members[g].0 == *s) {
                    continue;
                }
                at.retain(|&j| {
                    args.get(j).is_some_and(|a| match self.c.arena.exp_at(*a) {
                        Exp::Var(v) => by("") && *v == params[j],
                        Exp::App { args: inner, .. } => {
                            self.operation(*a).is_some_and(|op| !op.is_empty() && by(op)) && inner.first().is_some_and(|i| matches!(self.c.arena.exp_at(*i), Exp::Var(v) if *v == params[j]))
                        }
                        _ => false,
                    })
                });
            }
        }
        at
    }

    /// Whether `body` gives `p` to a walking operation, or passes it at a
    /// position its callee walks: a member among `names`, or a procedure
    /// in scope not bound again within `body`; a call of one of `skip`, an
    /// iteration of the loop `body` is in, measures nothing.
    fn passes_to_walker(&self, body: ExpId, p: Sym, names: &[Sym], members: &[(Sym, ExpId)], skip: &[Sym]) -> bool {
        crate::ids::subtrees(self.c, &[body]).into_iter().any(|x| {
            let Exp::App { fun, args } = self.c.arena.exp_at(x) else { return false };
            let at: Vec<usize> = args.iter().enumerate().filter(|(_, a)| self.tail_of(**a).is_some_and(|(v, _)| v == p)).map(|(i, _)| i).collect();
            if at.is_empty() {
                return false;
            }
            if self.operation(x).is_some_and(|op| crate::predict::WALKING_OPERATIONS.contains(&op) && at.iter().any(|i| walk_plan(op, args.len()).counts_list(*i))) {
                return true;
            }
            let Exp::Var(f) = self.c.arena.exp_at(*fun) else { return false };
            if skip.contains(f) {
                return false;
            }
            let value = match names.iter().position(|n| n == f) {
                Some(m) => Some(self.c.arena.span_of(members[m].1)),
                None => match self.bound_within(body, *f) {
                    Some(v) => Some(v),
                    None if self.rebinds(body, *f) => None,
                    None => self.callee(*f),
                },
            };
            value.is_some_and(|v| self.walks_of(v).iter().any(|w| at.contains(w)))
        })
    }

    /// The value's place of the one binding of `f` within `body`, if that
    /// is a `letrec`'s and `f` is bound there only.
    fn bound_within(&self, body: ExpId, f: Sym) -> Option<Span> {
        let mut found = None;
        for x in crate::ids::subtrees(self.c, &[body]) {
            if let Exp::Letrec { bindings, .. } = self.c.arena.exp_at(x)
                && let Some((_, _, init)) = bindings.iter().find(|(n, _, _)| *n == f)
            {
                if found.is_some() {
                    return None;
                }
                found = Some(self.c.arena.span_of(*init));
            }
        }
        let v = found?;
        let others = crate::ids::subtrees(self.c, &[body]).into_iter().any(|x| match self.c.arena.exp_at(x) {
            Exp::Lambda { params, .. } => params.iter().any(|(n, _)| *n == f),
            Exp::Let { bindings, .. } => bindings.iter().any(|(n, _)| *n == f),
            Exp::TagCase { arms, els, .. } => arms.iter().any(|a| a.names().contains(&f)) || els.as_ref().is_some_and(|(n, _)| *n == f),
            Exp::Module(_) | Exp::With { .. } => true,
            _ => false,
        });
        (!others).then_some(v)
    }

    /// The records an argument `v` at position `i` of a call carries: its
    /// own level's, and those it was handed, as a list of `(i d . record)`,
    /// `d` how many pairs of the level come before the value (0 here).
    fn arg_records(&self, v: Sym, i: usize) -> Option<Sx> {
        let entry = |r: &Sx| Sx::call("cons", [Sx::int(i as i64), Sx::call("cons", [Sx::int(0), r.clone()])]);
        let mut own = Vec::new();
        for r in self.cp.records.iter().rev().filter(|r| r.param == v && r.outer) {
            if !self.rebound(v, r.depth) {
                own.push(entry(&r.var));
            }
        }
        // The entry's, in its loop's first iteration.
        let mut firsts = Vec::new();
        for f in self.cp.firsts.iter() {
            let Some(j) = f.params.iter().position(|p| *p == v) else { continue };
            if self.rebound(v, f.at + f.params.len()) {
                continue;
            }
            for (_, src, flagged) in f.recs.iter().filter(|(q, _, _)| *q == j) {
                let rs = match src {
                    Src::Own(r) => Sx::call("list", [entry(r)]),
                    Src::Handed(h) => Sx::call("%cp-pass", [h.clone(), Sx::int(j as i64), Sx::int(i as i64)]),
                };
                firsts.push(if *flagged { Sx::call("if", [f.flag.clone(), rs, Sx::quote(Sx::List(Vec::new()))]) } else { rs });
            }
        }
        let mut handed: Vec<Sx> = self
            .cp
            .hands
            .iter()
            .filter(|h| h.param == v && !self.rebound(v, h.depth))
            .map(|h| Sx::call("%cp-pass", [h.var.clone(), Sx::int(h.pos as i64), Sx::int(i as i64)]))
            .collect();
        handed.extend(firsts);
        match (own.is_empty(), handed.is_empty()) {
            (true, true) => None,
            (_, true) => Some(Sx::call("list", own)),
            _ => {
                let mut parts = vec![Sx::call("list", own)];
                parts.extend(handed);
                Some(Sx::call("append", parts))
            }
        }
    }

    /// The records argument `a` at position `i` carries: a parameter's, or a
    /// tail of one (`tail_of`), whose records are `d` pairs further on.
    fn tail_records(&self, a: ExpId, i: usize) -> Option<Sx> {
        let (v, d) = self.tail_of(a)?;
        let rs = self.arg_records(v, i)?;
        Some(if d == 0 { rs } else { Sx::call("%cp-tail", [rs, Sx::int(d as i64)]) })
    }

    /// `a` as a tail of a variable: the variable and how many pairs come
    /// before. Each step is a pair, as `cdr` of `nil` fails: a walk of the
    /// tail that counts `n` counts `n + d` of the variable's level.
    fn tail_of(&self, a: ExpId) -> Option<(Sym, usize)> {
        match self.c.arena.exp_at(a) {
            Exp::Var(v) => Some((*v, 0)),
            Exp::App { args, .. } if args.len() == 1 && TAKING_APART.contains(&self.operation(a)?) => {
                let (v, d) = self.tail_of(args[0])?;
                Some((v, d + 1))
            }
            _ => None,
        }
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
        self.cp.bound_locals = locals.clone();
        self.cp.in_bound = true;
        self.cp.unknown = false;
        self.cp.used.clear();
        self.cp.sizes = p.scope.clone();
        let x = self.go(e);
        self.cp.in_bound = false;
        self.locals = locals;
        let mut used = std::mem::take(&mut self.cp.used);
        used.dedup();
        if self.cp.fuel.is_some() && self.cp.unknown {
            return (Sx::Bool(false), Sx::quote(Sx::List(Vec::new())));
        }
        (Sx::call("lambda", [Sx::List(Vec::new()), x]), Sx::call("list", used))
    }

    /// In a bound, a size's name: its record's size. A size the checker
    /// scoped but no record of which is made where the bound is lowered (one
    /// of another member of the loop the bound is in) is the record that is
    /// never known, `%cp-never`: the comparison stays undecided, said as such
    /// in the summary, rather than made on a size that is not the level's.
    pub(crate) fn cp_size(&mut self, s: Sym) -> Option<Sx> {
        if !self.cp.in_bound || self.locals.contains(&s) {
            return None;
        }
        if self.cp.fuel.is_some() {
            return self.fuel_size(s);
        }
        let var = match self.cp.records.iter().rev().find(|r| r.name == Some(s)) {
            Some(r) => r.var.clone(),
            None if self.cp.sizes.contains(&s) => Sx::sym("%cp-never"),
            None => return None,
        };
        self.cp.used.push(var.clone());
        Some(Sx::call("%cp-size", [var]))
    }

    /// By fuel, in a bound, a size's name: its parameter measured where
    /// the loop starts (`%cp-measure`), if that parameter is in scope there
    /// and its level has a kind; else the bound is undecided.
    fn fuel_size(&mut self, s: Sym) -> Option<Sx> {
        let found = self.cp.records.iter().rev().find(|r| r.name == Some(s));
        match found {
            Some(r) if r.outer && r.kind.is_some() && !self.cp.bound_locals.get(r.depth..).is_some_and(|l| l.contains(&r.param)) => {
                let kind = Sx::quote(Sx::sym(r.kind.expect("a kind")));
                Some(Sx::call("%cp-measure", [self.local(r.param), kind]))
            }
            Some(_) => {
                self.cp.unknown = true;
                Some(Sx::int(0))
            }
            None if self.cp.sizes.contains(&s) => {
                self.cp.unknown = true;
                Some(Sx::int(0))
            }
            None => None,
        }
    }

    /// By fuel, a procedure's parameters' levels noted, in scope after, for
    /// bounds to measure: no record is made.
    fn note_levels(&mut self, value: Span, params: &[Sym]) {
        for p in self.param_predictions(value) {
            let (PredictionSite::Param { index, path, .. } | PredictionSite::LambdaParam { index, path, .. }) = &p.site else { continue };
            let Some(&param) = params.get(*index) else { continue };
            let depth = self.locals.len();
            self.cp.records.push(Rec { name: p.of_size, param, var: Sx::Bool(false), outer: path.is_empty(), depth, span: p.span, kind: level_kind(&p) });
        }
    }

    /// Check mode's lowering of `e` by fuel, where it differs: a `lambda`
    /// whose parameters state predictions notes their levels; a loop that
    /// states one samples the machine's steps as it starts and ends.
    fn cp_go_fuel(&mut self, e: ExpId) -> Option<Sx> {
        match self.c.arena.exp_at(e).clone() {
            Exp::Lambda { params, body } => {
                let value = self.c.arena.span_of(e);
                if self.param_predictions(value).is_empty() {
                    return None;
                }
                let names: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                let depth = self.locals.len();
                let records = self.cp.records.len();
                self.locals.extend_from_slice(&names);
                self.note_levels(value, &names);
                let b = self.go(body);
                self.locals.truncate(depth);
                self.cp.records.truncate(records);
                let ps: Vec<Sx> = names.iter().map(|n| self.local(*n)).collect();
                Some(Sx::call("lambda", [Sx::List(ps), b]))
            }
            Exp::App { fun, args } => self.cp_app(e, fun, &args),
            Exp::Letrec { bindings, body } => {
                let members: Vec<(Sym, ExpId)> = bindings.iter().map(|(n, _, init)| (*n, *init)).collect();
                if !members.iter().any(|(_, init)| self.states_one(*init)) {
                    return None;
                }
                let depth = self.locals.len();
                self.locals.extend(members.iter().map(|(n, _)| *n));
                let inits = self.cp_inits(&members);
                let b = self.go(body);
                self.locals.truncate(depth);
                let bs = members.iter().zip(inits).map(|((n, _), i)| Sx::List(vec![self.local(*n), i])).collect::<Vec<_>>();
                Some(Sx::call("letrec*", [Sx::List(bs), b]))
            }
            _ => None,
        }
    }

    /// Check mode's lowering of `e`, where it differs.
    pub(crate) fn cp_go(&mut self, e: ExpId) -> Option<Sx> {
        self.cp.on?;
        if self.cp.in_bound {
            return None;
        }
        if self.cp.fuel.is_some() {
            return self.cp_go_fuel(e);
        }
        match self.c.arena.exp_at(e).clone() {
            Exp::Lambda { params, body } => self.cp_lambda(e, &params, body),
            Exp::App { fun, args } => match self.walk_prediction(e) {
                Some(p) => Some(self.cp_walk(e, fun, &args, &p)),
                None => self.cp_feed(e, fun, &args).or_else(|| self.cp_app(e, fun, &args)),
            },
            Exp::Letrec { bindings, body } => {
                let members: Vec<(Sym, ExpId)> = bindings.iter().map(|(n, _, init)| (*n, *init)).collect();
                let depth = self.locals.len();
                self.locals.extend(members.iter().map(|(n, _)| *n));
                self.summarize(&members);
                if !members.iter().any(|(_, init)| self.states_one(*init) || !self.walks_of(self.c.arena.span_of(*init)).is_empty()) {
                    self.locals.truncate(depth);
                    return None;
                }
                let procs = self.cp.procs.len();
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

    /// Call `e` of a walking operation stating `p`: what it walks measured,
    /// against its bound and for the records its arguments carry.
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
        let check = move |cost: Sx| Sx::call("%cp-walk", [info.clone(), thunk.clone(), names.clone(), Sx::int(k as i64), cost, Sx::Bool(true)]);
        self.walked(e, fun, args, &op, Some(&check))
    }

    /// A walking call stating no prediction, whose argument carries
    /// records: measured for them, then made.
    fn cp_feed(&mut self, e: ExpId, fun: ExpId, args: &[ExpId]) -> Option<Sx> {
        let op = self.operation(e).filter(|op| crate::predict::WALKING_OPERATIONS.contains(op))?.to_owned();
        let carries = args.iter().any(|a| self.tail_records(*a, 0).is_some());
        carries.then(|| self.walked(e, fun, args, &op, None))
    }

    /// Call `e` of walking operation `op`, made with what it walks of its
    /// arguments measured (`walk_plan`): its cost given to `check`, if it
    /// states a prediction, and each argument that carries records fed
    /// to them (`%cp-feed`), by the count and whether it was the whole.
    fn walked(&mut self, e: ExpId, fun: ExpId, args: &[ExpId], op: &str, check: Option<&dyn Fn(Sx) -> Sx>) -> Sx {
        let vars: Vec<Sx> = args.iter().map(|_| self.fresh("a")).collect();
        let binds: Vec<Sx> = vars.iter().zip(args).map(|(v, a)| Sx::List(vec![v.clone(), self.go(*a)])).collect();
        let mut call = vec![self.go(fun)];
        call.extend(vars.iter().cloned());
        let call = Sx::List(call);
        let by = match self.cp.enclosing {
            Some(enc) => format!("call of `{op}` in `{}`, at {}", self.name_of(enc), self.place(self.c.arena.span_of(e))),
            None => format!("call of `{op}`, at {}", self.place(self.c.arena.span_of(e))),
        };
        // The records each argument carries, if it is a parameter.
        let records: Vec<Option<Sx>> = args.iter().map(|a| self.tail_records(*a, 0)).collect();
        let feed = |i: usize, n: Sx, whole: Sx| records[i].clone().map(|rs| Sx::call("%cp-feed", [rs, Sx::Str(by.clone()), n, whole]));
        let mut seq = Vec::new();
        match walk_plan(op, args.len()) {
            Plan::Whole(kind, walked) => {
                let measure = |i: usize| Sx::call("%cp-measure", [vars[i].clone(), Sx::quote(Sx::sym(kind))]);
                if let Some(check) = check {
                    let most = walked.iter().map(|&i| measure(i)).collect::<Vec<_>>();
                    seq.push(check(match most.len() {
                        0 => Sx::int(0),
                        1 => most[0].clone(),
                        // Each walked argument is walked whole, one after another.
                        _ => Sx::call("+", most),
                    }));
                }
                seq.extend(walked.iter().filter_map(|&i| feed(i, measure(i), Sx::Bool(true))));
                seq.push(call);
            }
            Plan::Span(start, end) => {
                if let Some(check) = check {
                    seq.push(check(Sx::call("-", [vars[end].clone(), vars[start].clone()])));
                }
                seq.push(call);
            }
            Plan::Compare => {
                // The call first; then how far it compared, a walk as far.
                let r = self.fresh("r");
                let st = self.fresh("st");
                let at = |j: i64| Sx::call("vector-ref", [st.clone(), Sx::int(j)]);
                let mut after = Vec::new();
                if let Some(check) = check {
                    after.push(check(at(0)));
                }
                after.extend((0..2).filter_map(|i| feed(i, at(0), at(1 + i as i64))));
                after.push(r.clone());
                let steps = Sx::call("%cp-equal-steps", [vars[0].clone(), vars[1].clone()]);
                seq.push(Sx::call("let*", [Sx::List(vec![Sx::List(vec![r, call]), Sx::List(vec![st, steps])]), Sx::List(std::iter::once(Sx::sym("begin")).chain(after).collect())]));
            }
        }
        Sx::call("let*", [Sx::List(binds), Sx::List(std::iter::once(Sx::sym("begin")).chain(seq).collect())])
    }

    /// Whether the binding whose value is `init` states a prediction.
    fn states_one(&self, init: ExpId) -> bool {
        let at = self.c.arena.span_of(init);
        matches!(self.c.arena.exp_at(init), Exp::Lambda { .. }) && (self.loop_prediction(at).is_some() || !self.param_predictions(at).is_empty())
    }

    fn note_procs(&mut self, members: &[(Sym, ExpId)]) {
        for (n, init) in members {
            if self.states_one(*init) || !self.walks_of(self.c.arena.span_of(*init)).is_empty() {
                let depth = self.locals.len();
                self.cp.procs.push((*n, self.c.arena.span_of(*init), depth));
            }
        }
    }

    /// A procedure's parameters' records made, in scope after; the
    /// `let*` bindings making them, and each outer level's, by position.
    /// With `only`, those of the parameters at these positions; with `iter`,
    /// in a loop's iteration.
    fn make_records(&mut self, value: Span, params: &[Sym], only: Option<&[usize]>, iter: Option<&InIteration>) -> (Vec<Sx>, Vec<(usize, Sx)>) {
        let k = self.cp.on.unwrap_or(1);
        let mut binds = Vec::new();
        let mut outer = Vec::new();
        let owner = self.c.predictions.bindings.iter().rev().find(|b| b.value == value).map(|b| format!("`{}`", self.name_of(b.name))).unwrap_or_else(|| "a `lambda`".into());
        for p in self.param_predictions(value) {
            let (PredictionSite::Param { index, path, .. } | PredictionSite::LambdaParam { index, path, .. }) = &p.site else { continue };
            let Some(&param) = params.get(*index) else { continue };
            if only.is_some_and(|o| !o.contains(index)) {
                continue;
            }
            let (thunk, names) = self.bound(&p);
            let level = if path.is_empty() { String::new() } else { format!(", level {}", path.len() + 1) };
            let what = format!("parameter `{}` of {owner}{level}", self.name_of(param));
            let info = Sx::quote(Sx::List(vec![Sx::Str(self.place(p.span)), Sx::Str(what), Sx::Str(self.written(&p)), Sx::Str(String::new()), Sx::sym(format!("%cp:{}:{}", p.span.file.0, p.span.start))]));
            let var = self.fresh("r");
            // An inner level is not counted yet: no value to measure.
            let v = if path.is_empty() { self.local(param) } else { Sx::Bool(false) };
            let kind = match level_kind(&p) {
                Some(k) => Sx::quote(Sx::sym(k)),
                None => Sx::Bool(false),
            };
            let make = match iter {
                None => Sx::call("%cp-level", [info, thunk, names, Sx::int(k as i64), self.id(value, ""), v, kind]),
                Some(it) => {
                    let made = Sx::call("%cp-level-by", [Sx::Str(it.caller.clone()), info, thunk, names, Sx::int(k as i64), v, kind]);
                    match it.first.as_ref().and_then(|(flag, es)| es.iter().find(|(sp, _)| *sp == p.span).map(|(_, r)| (flag, r))) {
                        Some((flag, r)) => Sx::call("if", [flag.clone(), r.clone(), made]),
                        None => made,
                    }
                }
            };
            binds.push(Sx::List(vec![var.clone(), make]));
            if path.is_empty() {
                outer.push((*index, var.clone()));
            }
            let depth = self.locals.len();
            self.cp.records.push(Rec { name: p.of_size, param, var, outer: path.is_empty(), depth, span: p.span, kind: level_kind(&p) });
        }
        (binds, outer)
    }

    /// A `lambda` whose parameters state predictions: its records made at
    /// entry.
    fn cp_lambda(&mut self, e: ExpId, params: &[(Sym, Option<crate::ast::TyId>)], body: ExpId) -> Option<Sx> {
        let value = self.c.arena.span_of(e);
        let walks = self.walks_of(value);
        if self.param_predictions(value).is_empty() && walks.is_empty() {
            return None;
        }
        let names: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
        let depth = self.locals.len();
        let records = self.cp.records.len();
        let hands = self.cp.hands.len();
        self.locals.extend_from_slice(&names);
        let mut binds = Vec::new();
        if !walks.is_empty() {
            let h = self.fresh("h");
            let positions = Sx::quote(Sx::List(walks.iter().map(|w| Sx::int(*w as i64)).collect()));
            binds.push(Sx::List(vec![h.clone(), Sx::call("%cp-handed", [self.id(value, ""), positions])]));
            for &pos in &walks {
                self.cp.hands.push(Hand { param: names[pos], pos, var: h.clone(), depth: self.locals.len() });
            }
        }
        binds.extend(self.make_records(value, &names, None, None).0);
        let b = self.go(body);
        self.locals.truncate(depth);
        self.cp.records.truncate(records);
        self.cp.hands.truncate(hands);
        let ps: Vec<Sx> = names.iter().map(|n| self.local(*n)).collect();
        Some(Sx::call("lambda", [Sx::List(ps), Sx::call("let*", [Sx::List(binds), b])]))
    }

    /// The members of a group of recursive bindings, lowered, each loop
    /// among them that states a prediction counted (`lower_cost` above).
    /// Their names are in scope.
    pub(crate) fn cp_inits(&mut self, members: &[(Sym, ExpId)]) -> Vec<Sx> {
        let n = members.len();
        self.summarize(members);
        let (edges, groups) = self.groups_of(members);
        let mut out: Vec<Option<Sx>> = vec![None; n];
        for group in groups {
            let looping = group.len() > 1 || edges[group[0]].contains(&group[0]);
            let lambdas = group.iter().all(|&g| matches!(self.c.arena.exp_at(members[g].1), Exp::Lambda { .. }));
            let pred = group.iter().find_map(|&g| self.loop_prediction(self.c.arena.span_of(members[g].1)).map(|p| (g, p)));
            // A loop is counted if it states a prediction or walks a level
            // that may carry records.
            let walks = !self.walks_of(self.c.arena.span_of(members[group[0]].1)).is_empty();
            if looping && lambdas && (pred.is_some() || walks) {
                let mut sorted = group.clone();
                sorted.sort();
                let (by, p) = match pred {
                    Some((by, p)) => (by, Some(p)),
                    None => (sorted[0], None),
                };
                for (g, code) in self.lower_loop(members, &sorted, by, p.as_ref()) {
                    out[g] = Some(code);
                }
            }
        }
        members.iter().zip(out).map(|((_, init), code)| code.unwrap_or_else(|| self.go(*init))).collect()
    }

    /// Loop `group` of `members`, predicted by `p` on member `by`, or
    /// stating none and counted for the records it walks: each member's
    /// entry.
    fn lower_loop(&mut self, members: &[(Sym, ExpId)], group: &[usize], by: usize, p: Option<&Prediction>) -> Vec<(usize, Sx)> {
        let k = self.cp.on.unwrap_or(1);
        let counter = self.fresh("c");
        let tag = self.cp.fresh;
        let iters: Vec<(Sym, Sx)> = group.iter().map(|&g| (members[g].0, Sx::sym(format!("fx%cp{tag}.{}", self.name_of(members[g].0))))).collect();
        // What a report on it says.
        let name = self.name_of(members[by].0).to_owned();
        let by_value = self.c.arena.span_of(members[by].1);
        let form = self.c.predictions.bindings.iter().rev().find(|b| b.value == by_value).map(|b| b.form).or(p.map(|p| p.span)).unwrap_or(by_value);
        let (what, blamed) = match self.cp.enclosing.map(|s| self.name_of(s).to_owned()) {
            Some(enc) if enc != name => (format!("loop `{name}` in `{enc}`"), enc),
            _ => (format!("loop `{name}`"), name.clone()),
        };
        let written = p.map(|p| self.written(p)).unwrap_or_default();
        let sized = p.is_some_and(|p| !p.scope.is_empty()) && written.chars().any(|c| c.is_alphabetic());
        let blame = format!("`{blamed}`: the loop runs past the bound it states{}", if sized { " in terms of its inputs" } else { "" });
        let info = Sx::quote(Sx::List(vec![Sx::Str(self.place(form)), Sx::Str(what), Sx::Str(written), Sx::Str(blame), Sx::sym(format!("%cp:{}:{}", form.file.0, form.start))]));
        let own_names: Vec<Sym> = self.param_predictions(by_value).iter().filter_map(|q| q.of_size).collect();
        if let Some(fuel) = self.cp.fuel {
            return self.lower_loop_fuel(members, group, by, p, (info, own_names, iters, fuel));
        }
        // The positions it counts: its counter counts records there. Those
        // it measures besides, by handing on a parameter that is the
        // entry's, are handed to the entry (`%cp-handed`) and read there.
        let stepped = self.loop_positions(members, group, |c| TAKING_APART.contains(&c));
        let unchanged = self.loop_positions(members, group, |c| c.is_empty());
        let measured: Vec<usize> = self.walks_of(by_value).into_iter().filter(|w| !stepped.contains(w)).collect();
        let positions = Sx::quote(Sx::List(stepped.iter().map(|w| Sx::int(*w as i64)).collect()));
        // Each member's entry.
        let mut out = Vec::new();
        for (i, &g) in group.iter().enumerate() {
            let value = self.c.arena.span_of(members[g].1);
            let (params, _) = self.loop_member(members, g);
            let depth = self.locals.len();
            let records = self.cp.records.len();
            self.locals.extend_from_slice(&params);
            let (mut binds, outer) = self.make_records(value, &params, None, None);
            let mut recs: Vec<(usize, Src, bool)> = outer.iter().map(|(j, r)| (*j, Src::Own(r.clone()), !unchanged.contains(j))).collect();
            if !measured.is_empty() {
                let h = self.fresh("h");
                let at = Sx::quote(Sx::List(measured.iter().map(|w| Sx::int(*w as i64)).collect()));
                binds.insert(0, Sx::List(vec![h.clone(), Sx::call("%cp-handed", [self.id(value, ""), at])]));
                recs.extend(measured.iter().map(|j| (*j, Src::Handed(h.clone()), !unchanged.contains(j))));
            }
            // The bound, where its names are in scope here.
            let names_own = p.and_then(|p| p.exp).is_some_and(|e| crate::ids::subtrees(self.c, &[e]).iter().any(|x| matches!(self.c.arena.exp_at(*x), Exp::Var(s) if own_names.contains(s))));
            let (thunk, names) = match p {
                Some(p) if g == by || !names_own => self.bound(p),
                _ => (Sx::Bool(false), Sx::quote(Sx::List(Vec::new()))),
            };
            // The iterations, the group's calls of its own counted, lowered
            // with this entry's records in scope: a bound within that names
            // one of their sizes reads this activation's. Within the entry,
            // after its records, if they read one; else made once, outside.
            self.cp.groups.push(Group { members: iters.clone(), counter: Some(counter.clone()), depth: self.locals.len() });
            let spans: Vec<(Span, Sx)> = self.cp.records[records..].iter().map(|r| (r.span, r.var.clone())).collect();
            let shape = Shape { stepped: stepped.clone(), unchanged: unchanged.clone() };
            let defs = self.iterations(members, group, &iters, &counter, (g, recs, spans), &shape);
            self.cp.groups.pop();
            let mut vars: Vec<Sx> = self.cp.records[records..].iter().map(|r| r.var.clone()).collect();
            vars.extend(binds.iter().filter_map(|b| match b {
                Sx::List(xs) => xs.first().cloned(),
                _ => None,
            }));
            let within = defs.iter().any(|d| vars.iter().any(|v| mentions(d, v)));
            self.locals.truncate(depth);
            self.cp.records.truncate(records);
            let ps: Vec<Sx> = params.iter().map(|n| self.local(*n)).collect();
            let own = Sx::call("list", outer.into_iter().filter(|(j, _)| stepped.contains(j)).map(|(j, r)| Sx::call("cons", [Sx::int(j as i64), Sx::call("cons", [Sx::int(0), r])])).collect::<Vec<_>>());
            let activate = Sx::call("%cp-activate", [info.clone(), thunk, names, Sx::int(k as i64), self.id(value, ""), own, positions.clone(), Sx::call("list", ps.clone())]);
            let mut call = vec![iters[i].1.clone(), counter.clone()];
            call.extend(ps.iter().cloned());
            let run = Sx::call("let", [Sx::List(vec![Sx::List(vec![counter.clone(), activate])]), Sx::call("%cp-done", [counter.clone(), Sx::List(call)])]);
            let code = if within {
                let run = Sx::call("letrec*", [Sx::List(defs), run]);
                Sx::call("lambda", [Sx::List(ps), Sx::call("let*", [Sx::List(binds), run])])
            } else {
                let entry = Sx::call("lambda", [Sx::List(ps), Sx::call("let*", [Sx::List(binds), run])]);
                Sx::call("letrec*", [Sx::List(defs), entry])
            };
            out.push((g, code));
        }
        out
    }

    /// Loop `group` of `members`, predicted by `p` on member `by`, by fuel:
    /// each member's entry samples the machine's steps around the loop's
    /// run (`%cpf-run`), its iterations plain calls.
    fn lower_loop_fuel(&mut self, members: &[(Sym, ExpId)], group: &[usize], by: usize, p: Option<&Prediction>, how: (Sx, Vec<Sym>, Vec<(Sym, Sx)>, u64)) -> Vec<(usize, Sx)> {
        let (info, own_names, iters, fuel) = how;
        let k = self.cp.on.unwrap_or(1);
        let names_own = p.and_then(|p| p.exp).is_some_and(|e| crate::ids::subtrees(self.c, &[e]).iter().any(|x| matches!(self.c.arena.exp_at(*x), Exp::Var(s) if own_names.contains(s))));
        let mut out = Vec::new();
        for (i, &g) in group.iter().enumerate() {
            let value = self.c.arena.span_of(members[g].1);
            let (params, _) = self.loop_member(members, g);
            let depth = self.locals.len();
            let records = self.cp.records.len();
            self.locals.extend_from_slice(&params);
            self.note_levels(value, &params);
            let thunk = match p {
                Some(p) if g == by || !names_own => self.bound(p).0,
                _ => Sx::Bool(false),
            };
            self.cp.groups.push(Group { members: iters.clone(), counter: None, depth: self.locals.len() });
            let mut defs = Vec::new();
            for (j, &h) in group.iter().enumerate() {
                let (ps, body) = self.loop_member(members, h);
                let b = self.body(&ps, body);
                let ps: Vec<Sx> = ps.iter().map(|n| self.local(*n)).collect();
                defs.push(Sx::List(vec![iters[j].1.clone(), Sx::call("lambda", [Sx::List(ps), b])]));
            }
            self.cp.groups.pop();
            self.locals.truncate(depth);
            self.cp.records.truncate(records);
            let ps: Vec<Sx> = params.iter().map(|n| self.local(*n)).collect();
            let mut call = vec![iters[i].1.clone()];
            call.extend(ps.iter().cloned());
            let run = Sx::call("lambda", [Sx::List(Vec::new()), Sx::List(call)]);
            let sampled = Sx::call("%cpf-run", [info.clone(), thunk, Sx::int(fuel as i128), Sx::int(k as i64), run]);
            let entry = Sx::call("lambda", [Sx::List(ps), sampled]);
            out.push((g, Sx::call("letrec*", [Sx::List(defs), entry])));
        }
        out
    }

    /// Member `g` of a loop: its parameters and body.
    fn loop_member(&self, members: &[(Sym, ExpId)], g: usize) -> (Vec<Sym>, ExpId) {
        match self.c.arena.exp_at(members[g].1).clone() {
            Exp::Lambda { params, body } => (params.iter().map(|(n, _)| *n).collect(), body),
            _ => unreachable!("a loop's members are lambdas"),
        }
    }

    /// The iterations of loop `group` of `members`, named `iters`, each
    /// taking the activation's counter first; within the entry of member
    /// `entry.0`, whose records by position are `entry.1` (`First`), and
    /// by prediction `entry.2`. A parameter's predictions are checked at
    /// each iteration's call too, where the entry's check does not cover
    /// it (`remade`).
    fn iterations(&mut self, members: &[(Sym, ExpId)], group: &[usize], iters: &[(Sym, Sx)], counter: &Sx, entry: (usize, Vec<(usize, Src, bool)>, Vec<(Span, Sx)>), shape: &Shape) -> Vec<Sx> {
        let mut defs = Vec::new();
        for (i, &g) in group.iter().enumerate() {
            let (params, body) = self.loop_member(members, g);
            let value = self.c.arena.span_of(members[g].1);
            let mut ps = vec![counter.clone()];
            ps.extend(params.iter().map(|n| self.local(*n)));
            let remade = self.remade(value, shape);
            // The entry member's own iteration may be the first; any other is
            // entered after a tick. A position whose records are made again
            // here has them from this iteration's own.
            let recs: Vec<(usize, Src, bool)> = entry
                .1
                .iter()
                .filter(|(j, src, flagged)| (g == entry.0 || !flagged) && !(matches!(src, Src::Own(_)) && remade.contains(j)))
                .cloned()
                .collect();
            let first = (!recs.is_empty() || (g == entry.0 && !remade.is_empty())).then(|| self.fresh("first"));
            let at = self.locals.len();
            if let Some(flag) = first.as_ref().filter(|_| !recs.is_empty()) {
                self.cp.firsts.push(First { flag: flag.clone(), at, params: params.clone(), recs: recs.clone() });
            }
            self.locals.extend_from_slice(&params);
            let records = self.cp.records.len();
            let made = if remade.is_empty() {
                Vec::new()
            } else {
                let it = InIteration {
                    caller: format!("`{}` itself, by the call of an iteration of its loop", self.name_of(members[g].0)),
                    first: first.clone().filter(|_| g == entry.0).map(|f| (f, entry.2.clone())),
                };
                self.make_records(value, &params, Some(&remade), Some(&it)).0
            };
            let mut b = self.go(body);
            if !made.is_empty() {
                b = Sx::call("let*", [Sx::List(made), b]);
            }
            self.cp.records.truncate(records);
            self.locals.truncate(at);
            if let Some(flag) = first {
                if !recs.is_empty() {
                    self.cp.firsts.pop();
                }
                if mentions(&b, &flag) {
                    let count = prim("vector-ref", [counter.clone(), Sx::int(4)]);
                    b = Sx::call("let", [Sx::List(vec![Sx::List(vec![flag, Sx::call("eqv?", [count, Sx::int(0)])])]), b]);
                }
            }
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
        defs
    }

    /// The positions of the loop member whose value is at `value` whose
    /// predictions are checked again at each iteration: a parameter's
    /// prediction holds at every call, and the entry's check covers an
    /// iteration's only where its value is the entry's (`shape.unchanged`),
    /// or a tail of it (`shape.stepped`, never longer) against a bound that
    /// names no size changing between iterations. Closed under naming: a
    /// size a remade bound names is remade, so it is this iteration's.
    fn remade(&self, value: Span, shape: &Shape) -> Vec<usize> {
        let preds = self.param_predictions(value);
        let index = |q: &Prediction| match &q.site {
            PredictionSite::Param { index, .. } | PredictionSite::LambdaParam { index, .. } => Some(*index),
            _ => None,
        };
        let named = |q: &Prediction| -> Vec<usize> {
            let Some(e) = q.exp else { return Vec::new() };
            crate::ids::subtrees(self.c, &[e])
                .into_iter()
                .filter_map(|x| match self.c.arena.exp_at(x) {
                    Exp::Var(s) => preds.iter().find(|o| o.of_size == Some(*s)).and_then(index),
                    _ => None,
                })
                .collect()
        };
        let changing = |j: usize| !shape.unchanged.contains(&j);
        let mut out: Vec<usize> = Vec::new();
        for q in &preds {
            let Some(i) = index(q) else { continue };
            if changing(i) && (!shape.stepped.contains(&i) || named(q).into_iter().any(changing)) && !out.contains(&i) {
                out.push(i);
            }
        }
        loop {
            let more: Vec<usize> = preds.iter().filter(|q| index(q).is_some_and(|i| out.contains(&i))).flat_map(named).filter(|j| changing(*j) && !out.contains(j)).collect();
            if more.is_empty() {
                break;
            }
            for j in more {
                if !out.contains(&j) {
                    out.push(j);
                }
            }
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
        match found {
            Some((iter, Some(counter))) => {
                let mut call = vec![iter, counter.clone()];
                call.extend(args.iter().map(|a| self.go(*a)));
                return Some(Sx::call("begin", [tick(&counter), Sx::List(call)]));
            }
            Some((iter, None)) => {
                let mut call = vec![iter];
                call.extend(args.iter().map(|a| self.go(*a)));
                return Some(Sx::List(call));
            }
            None if self.cp.fuel.is_some() => return None,
            None => {}
        }
        // A call of a procedure that states a prediction or walks a level:
        // the records of what it is passed where it walks.
        let value = self.callee(s)?;
        let walks = self.walks_of(value);
        let records: Vec<Sx> = args
            .iter()
            .enumerate()
            .filter(|(j, _)| walks.contains(j))
            .filter_map(|(j, a)| self.tail_records(*a, j))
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
            let list = if records.len() == 1 { records.into_iter().next().expect("one") } else { Sx::call("append", records) };
            Sx::call("vector", [self.id(value, ""), Sx::Str(caller), list])
        };
        Some(Sx::call("with-continuation-mark", [Sx::sym("%cp-key"), mark, Sx::List(call)]))
    }
}

/// A level's kind as `%cp-measure` names it.
fn level_kind(p: &Prediction) -> Option<&'static str> {
    p.kind.map(|k| match k {
        crate::predict::LevelKind::List => "list",
        crate::predict::LevelKind::Array => "array",
        crate::predict::LevelKind::String => "string",
        crate::predict::LevelKind::Mapping => "mapping",
    })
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

/// Whether `x` holds `v`, a name made in lowering, anywhere.
fn mentions(x: &Sx, v: &Sx) -> bool {
    match x {
        Sx::List(xs) | Sx::Vector(xs) => xs.iter().any(|y| mentions(y, v)),
        Sx::Dotted(xs, d) => xs.iter().any(|y| mentions(y, v)) || mentions(d, v),
        _ => x == v,
    }
}
