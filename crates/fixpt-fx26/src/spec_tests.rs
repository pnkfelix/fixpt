//! Specifications tested by running them (`docs/research/specs-and-counterexamples.md`,
//! S1): a program's procedures called on inputs drawn from their parameters'
//! types, every specification checked as it runs, so that a false one is
//! shown false by an input, with no prover.
//!
//! The program is run with each specified `lambda`'s body checking its own
//! specification (`instrumented`): its `requires` where it starts, its
//! `ensures` of what it gives; one that does not hold fails, naming whose
//! it is. Then each procedure that does nothing another run could see (no
//! I/O or transfer of control in its effect, nor a write but to a region of
//! a `ref` it is given) and takes only parameters whose values are drawn
//! here (`int`, `nat`, `bool`, lists of those, a new `ref` to one) is
//! called on drawn inputs:
//!
//! - an input its own `requires` does not hold of, or that an `assume` it
//!   makes does not take, is passed over;
//! - a run in which a specification does not hold (its own `ensures`, or a
//!   callee's `requires` or `ensures`), or an `assert` does not, is a
//!   counterexample;
//! - a run that fails otherwise (`car` of `nil`) is said, as a failure.
//!
//! A *harness* is then just a procedure, of `unit` result say, that
//! `assert`s what it tests; its parameters are what the note's `any`
//! would have given it. Inputs are drawn the same way each time: small and
//! edge values first, then pseudo-random ones from a fixed seed. A run that
//! does not end within the session's step limit says nothing (correctness
//! here is partial).

use crate::tempest::Kept;
use crate::ast::{Atom, Named, Spec, SpecCell, Ty, TyId};
use crate::logic::{Expr, Formula};
use crate::session::Fx26Session;
use crate::heap_syn::{Syn, V};
use fixpt_read::FileId;

/// What testing one procedure found.
#[derive(Debug)]
pub struct Tested {
    /// The procedure's name; or, of an expression of the program's own,
    /// the expression (`expression`).
    pub name: String,
    pub expression: bool,
    /// The inputs run, those passed over (a `requires` or `assume` that
    /// did not hold of them), and those that did not end in time.
    pub runs: usize,
    pub passed_over: usize,
    pub unfinished: usize,
    /// The first input it was shown false of, and how.
    pub counterexample: Option<String>,
    /// The first run that failed otherwise (`car` of `nil`, say), of an
    /// input it took.
    pub failure: Option<String>,
    /// Whether some of what it says reads ghost state, so is `fixpt
    /// verify`'s alone; and if its `requires` does, it is not run, as its
    /// inputs cannot be told.
    pub ghost: bool,
}

/// A parameter's values, as they are written: an integer, a natural, a
/// natural of a known size (its one value), a `bool`, a list of one of
/// those at a type to give the list.
#[derive(Clone)]
enum Draw {
    Int,
    Nat,
    Exactly(i64),
    Bool,
    List(Box<Draw>, String),
    /// A generative type's, by its conversion from its representation's.
    /// (At top level nothing hides the conversion, so any such value is one
    /// a program can make.)
    Sealed(String, Box<Draw>),
    /// A generative datatype's, by one of its constructors, each with its
    /// members' draws.
    Made(Vec<(String, Vec<Draw>)>),
    /// A new `ref` holding one of those, at the type to give it; or, where
    /// an earlier parameter is of that type, that parameter's (`inputs`).
    Ref(Box<Draw>, String),
}

/// How many generative types deep a value is drawn: one that stands for
/// lists of itself is not. And how many datatypes deep: a tree is drawn of
/// that height at most.
const SEALS: usize = 8;
const DATATYPES: usize = 3;

impl Draw {
    /// What is sealed, and the conversions that seal it, the outer first.
    fn unsealed(&self) -> (Vec<&str>, &Draw) {
        let (mut seals, mut d) = (Vec::new(), self);
        while let Draw::Sealed(n, inner) = d {
            seals.push(n.as_str());
            d = inner;
        }
        (seals, d)
    }
}

/// The edge values an integer is drawn from first.
const EDGES: [i64; 13] = [0, 1, -1, 2, -2, 3, -3, 5, -5, 10, -10, 100, -100];

/// Run program `text` in `session`, its specifications checked as it runs
/// (`instrumented`), then test each of its procedures that can be, `runs`
/// inputs each. An error if the program does not check, or fails.
///
/// Its `(tempest …)`s' code runs, here alone; its `(ghost …)`s' does not, so
/// what a specification says of ghost state is not tested.
pub fn test_program(session: &mut Fx26Session, text: &str, runs: usize) -> Result<Vec<Tested>, String> {
    (session.checker.kept, session.checker.marked_open) = (Kept::Tempest, true);
    let out = tested(session, text, runs);
    (session.checker.kept, session.checker.marked_open) = (Kept::None, false);
    out
}

/// [`test_program`], `tempest` code running.
fn tested(session: &mut Fx26Session, text: &str, runs: usize) -> Result<Vec<Tested>, String> {
    let (checked, defined, redefines) = instrumented(session, text)?;
    // Its definitions, then each expression of its own, apart: one in which
    // a specification does not hold is a counterexample, the program's.
    // (Of a name defined again, an expression sees the definition before
    // it, so there each is run where it stands, the definitions between two
    // as one.)
    let forms = definitions_of(session, &checked)?;
    let mut steps: Vec<(bool, String)> = Vec::new();
    for (f, defines) in &forms {
        let piece = crate::chars::slice(&checked, *f);
        match steps.last_mut() {
            Some((true, defs)) if *defines => *defs += &format!("{piece}\n"),
            _ => steps.push((*defines, format!("{piece}\n"))),
        }
    }
    if !redefines {
        let (defs, exps): (Vec<_>, Vec<_>) = steps.into_iter().partition(|(defines, _)| *defines);
        steps = vec![(true, defs.into_iter().map(|(_, d)| d).collect())];
        steps.extend(exps);
    }
    let mut out = Vec::new();
    for (defines, e) in steps {
        if defines {
            if let Err(e) = session.run_program(&e).map_err(|e| e.message)? {
                return Err(format!("the program's definitions fail: {e}"));
            }
            continue;
        }
        let e = e.trim_end().to_string();
        let mut t = Tested { name: e.clone(), expression: true, runs: 1, passed_over: 0, unfinished: 0, counterexample: None, failure: None, ghost: false };
        match run(session, &e)? {
            Ran::Asserted => t.counterexample = Some("an `assert` does not hold".into()),
            Ran::Failed(m) if m.contains("does not hold") => t.counterexample = Some(m.rsplit_once(": ").map_or(m.as_str(), |(_, w)| w).to_string()),
            Ran::Failed(m) => t.failure = Some(format!("fails: {m}")),
            Ran::PassedOver => t.passed_over = 1,
            Ran::Unfinished => t.unfinished = 1,
            Ran::Value(_) => continue,
        }
        out.push(t);
    }
    for (name, params) in defined {
        let Some(n) = session.checker.interner.get(&name) else { continue };
        let Some(t) = session.checker.global_type(n) else { continue };
        let (ghost, untold) = says_of_ghosts(session, t);
        if let Some((draws, spec)) = testable(session, t) {
            let mut t = test_one(session, &name, &params, &draws, spec.as_ref(), if untold { 0 } else { runs })?;
            t.ghost = ghost;
            out.push(t);
        }
    }
    Ok(out)
}

/// The prefix of a specified procedure's copy that does not check its
/// specification: what a counterexample's result is shown by.
const PLAIN: &str = "%plain-";

/// Program `text` with each specified `lambda` defined at top level
/// checking its specification as it runs: its body `(begin (if REQUIRES
/// #u (error …)) (let ((%r (begin BODY …))) (begin (if ENSURES #u (error
/// …)) %r)))`; and, after it, a copy of the definition as written, named
/// `%plain-NAME`. With the names the program defines, in order, each with
/// its `lambda`'s parameters' names, if it is one; and whether it defines
/// any twice.
fn instrumented(session: &mut Fx26Session, text: &str) -> Result<(String, Vec<(String, Vec<String>)>, bool), String> {
    let kept = session.checker.kept;
    session.fresh(|mut c| instrumented_by(&mut c, text, kept))
}

/// [`instrumented`], checked by `c`, `kept` of what a build leaves out being
/// run.
fn instrumented_by(c: &mut crate::check::Checker, text: &str, kept: Kept) -> Result<(String, Vec<(String, Vec<String>)>, bool), String> {
    let forms = c.read_in(FileId(0), text).map_err(|e| e.message)?;
    let done = c.declare_ahead(&forms).map_err(|e| e.message)?;
    for (f, done) in forms.iter().zip(done) {
        if !done {
            c.top_all(f).map_err(|e| e.message)?;
        }
    }
    let mut names: Vec<(String, Vec<String>)> = Vec::new();
    let mut redefines = false;
    // Each body replaced, by where it is; each copy, after its form.
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    // Where the last `define-generative` or datatypes are: so are the
    // conversions and constructors made of them, whose bodies are not in the
    // text.
    let mut made: Option<fixpt_read::Span> = None;
    c.syn_ref(|c| for f in &forms {
        let f = f.get();
        let V::List { items, .. } = f.view() else { continue };
        let Some(head) = items.first().and_then(|h| h.sym()) else { continue };
        let head = c.interner.name(head).to_string();
        if head == "define-generative" {
            let end = crate::chars::byte_at(text, f.span().end as usize);
            made = Some(f.span());
            edits.extend(seal_checked(c, text, &items).map(|checked| (end, end, checked)));
            continue;
        }
        if head == crate::datatypes::GROUP {
            made = Some(f.span());
            continue;
        }
        let within = made.filter(|m| m.start <= f.span().start && f.span().end <= m.end);
        // A datatype's witness, made after them.
        if let ("tempest", Some(m), [_, e]) = (head.as_str(), within, &items[..]) {
            let end = crate::chars::byte_at(text, m.end as usize);
            if let Some(given) = e.list().as_deref().and_then(|l| l.last().copied()) {
                // Of what is put at one place, the first is last.
                edits.insert(0, (end, end, format!("\n(tempest {})", crate::chars::slice(text, given.span()))));
            }
            continue;
        }
        let (Some(n), true) = (items.get(1).and_then(|n| n.sym()), matches!(head.as_str(), "define" | "define*")) else { continue };
        let name = c.interner.name(n).to_string();
        let k = match names.iter().position(|(m, _)| *m == name) {
            Some(k) => {
                redefines = true;
                k
            }
            None => {
                names.push((name.clone(), Vec::new()));
                names.len() - 1
            }
        };
        let Some(lambda) = items.last() else { continue };
        let V::List { items: parts, .. } = lambda.view() else { continue };
        let ([lam, params, body @ ..], false) = (&parts[..], parts.len() < 3) else { continue };
        if lam.sym().map(|l| c.interner.name(l)) != Some("lambda") {
            continue;
        }
        let ps: Vec<String> = match params.view() {
            V::Nil => Vec::new(),
            V::List { items, tail: None } => items
                .iter()
                .map(|p| match p.view() {
                    V::Symbol(x) => Some(c.interner.name(x).to_string()),
                    V::List { items, .. } => items.first().and_then(|x| x.sym()).map(|x| c.interner.name(x).to_string()),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
                .unwrap_or_default(),
            _ => continue,
        };
        names[k].1 = ps.clone();
        if let Some(m) = within {
            let end = crate::chars::byte_at(text, m.end as usize);
            edits.extend(maker_checked(c, n).map(|checked| (end, end, checked)));
            continue;
        }
        let Some(spec) = c.global_type(n).and_then(|t| run_spec(c, t, kept)) else { continue };
        if ps.len() != spec.params.len() {
            continue;
        }
        // Spans are in characters (`crate::chars`); the edits, bytes of `text`.
        let b = |c: u32| crate::chars::byte_at(text, c as usize);
        let (first, last) = (b(body[0].span().start), b(body[body.len() - 1].span().end));
        let checks = |which: &str, f: &Formula<Named>| format!("(if {} #u (error \"the {which} of {name} does not hold\"))", source(c, f, &ps));
        // The body's value at the result's type, as the type had it there.
        let result = match c.arena.get(c.arena.resolve(c.global_type(n).expect("typed"))) {
            crate::ast::Ty::Subr { result, .. } => c.show_ty(*result),
            _ => continue,
        };
        // What each cell it reads held on entry, bound around all of it.
        let mut held: Vec<String> = Vec::new();
        for (cell, old) in crate::specs::gets(&spec.requires).into_iter().chain(crate::specs::gets(&spec.ensures)) {
            let bound = format!("({} (get {}))", old_name(c, cell, &ps), cell_name(c, cell, &ps));
            if old && !held.contains(&bound) {
                held.push(bound);
            }
        }
        let (open, close) = if held.is_empty() { (String::new(), "") } else { (format!("(let ({}) ", held.join(" ")), ")") };
        let wrapped = format!(
            "{open}(begin {} (let ((%r (the {result} (begin {})))) (begin {} %r))){close}",
            checks("requires", &spec.requires),
            &text[first..last],
            checks("ensures", &spec.ensures)
        );
        edits.push((first, last, wrapped));
        // The logic functions the specification calls, bound around the
        // `lambda`, so that checking it reads no global the procedure's
        // effect does not say; the procedure itself a local `letrec`'s
        // inside, so that it still calls itself (a `define` of no `lambda`
        // binds its name only once made).
        let mut called = Vec::new();
        calls_in(&spec.requires, &mut called);
        calls_in(&spec.ensures, &mut called);
        if let (false, &[_, _, ty, _]) = (called.is_empty(), &items[..]) {
            let bound: String = called.iter().map(|g| format!("({0} {0})", c.interner.name(*g))).collect::<Vec<_>>().join(" ");
            let (ty, lambda) = (ty.span(), lambda.span());
            let ty = crate::chars::slice(text, ty);
            edits.push((b(lambda.start), b(lambda.start), format!("(let ({bound}) (letrec (({name} {ty} ")));
            edits.push((b(lambda.end), b(lambda.end), format!(")) {name}))")));
        }
        let end = b(f.span().end);
        let plain = format!("\n({head} {PLAIN}{name}{}", &text[b(items[1].span().end)..end]);
        edits.push((end, end, plain));
    });
    edits.sort_by_key(|(a, b, _)| std::cmp::Reverse((*a, *b)));
    let mut out = text.to_string();
    for (a, b, r) in edits {
        out.replace_range(a..b, &r);
    }
    Ok((out, names, redefines))
}

/// After a `define-generative` `items` with an invariant, its seal again,
/// checking that it holds of what it is given; and what it says one holds
/// of, given to it.
fn seal_checked(c: &crate::Checker, text: &str, items: &[Syn]) -> Option<String> {
    let after = |word: &str| {
        let i = items.iter().position(|s| matches!(s.view(), V::Keyword(k) if c.interner.name(k) == word))?;
        items.get(i + 1)
    };
    let (seal, witness) = (after("seal")?.sym()?, after("witness")?);
    let t = c.global_type(seal)?;
    let crate::ast::Ty::Subr { spec: Some(spec), .. } = c.arena.get(c.arena.resolve(t)) else { return None };
    let (up, x) = (c.name(seal), c.name(spec.params.first().copied().flatten()?).to_string());
    let holds = source(c, &spec.requires, std::slice::from_ref(&x));
    let (of, given) = (items.get(1)?.sym()?, crate::chars::slice(text, witness.span()));
    let again = checked_again(c, up, t, &spec.requires, &[x], &format!("{INVARIANT}{}", c.name(of)), &holds);
    Some(format!("{again}\n(tempest ({up} {given}))"))
}

/// A datatype's constructor `tag` again, if its variant has an invariant,
/// checking that it holds of what it is given.
fn maker_checked(c: &crate::Checker, tag: fixpt_read::Sym) -> Option<String> {
    let t = c.global_type(tag)?;
    let Ty::Subr { result, .. } = c.arena.get(c.arena.resolve(t)) else { return None };
    let Ty::Named { which, .. } = *c.arena.get(c.arena.resolve(*result)) else { return None };
    let spec = &c.generatives[which as usize].invariants.iter().find(|(n, _)| *n == tag)?.1;
    let names: Vec<String> = spec.params.iter().enumerate().map(|(i, n)| n.map_or(format!("%x{i}"), |n| c.name(n).to_string())).collect();
    let holds = source(c, &spec.requires, &names);
    Some(checked_again(c, c.name(tag), t, &spec.requires, &names, &format!("{INVARIANT}{}", c.show_ty(*result)), &holds))
}

/// Global `name`, of type `t`, again: checking that `holds`, `requires` as
/// written, of what it is given, `names`; else it fails, saying that `what`
/// does not.
fn checked_again(c: &crate::Checker, name: &str, t: TyId, requires: &Formula<Named>, names: &[String], what: &str, holds: &str) -> String {
    let mut called = Vec::new();
    calls_in(requires, &mut called);
    let bound: String = called.iter().map(|g| format!(" ({0} {0})", c.interner.name(*g))).collect();
    let (ty, plain, xs) = (c.show_ty(t), format!("{UNCHECKED}{name}"), names.join(" "));
    let checked = format!("(begin (if {holds} #u (error \"the {what} does not hold\")) ({plain} {xs}))");
    format!("\n(define {plain} {ty} (let (({name} {name})) (lambda ({xs}) ({name} {xs}))))")
        + &format!("\n(define {name} {ty} (let (({plain} {plain}){bound}) (lambda ({xs}) {checked})))")
}

/// The prefix of a seal that does not check its type's invariant.
const UNCHECKED: &str = "%seals-";
/// What a value sealed that its type's invariant does not hold of is said
/// to break.
const INVARIANT: &str = "invariant of ";

/// Each form of `text`, read in `session`: where it is, and whether it
/// defines (its head a `define…`, or a group of datatypes'). Once, one read
/// as several, as a `define-generative` is, its conversions after it.
fn definitions_of(session: &mut Fx26Session, text: &str) -> Result<Vec<(fixpt_read::Span, bool)>, String> {
    session
        .checking(|c| {
            let forms = c.read_in(FileId(0), text)?;
            let mut found: Vec<(fixpt_read::Span, bool)> = forms.iter().map(|f| (f.span(), c.syn_ref(|c| f.get().head().and_then(Syn::sym).is_some_and(|h| c.interner.name(h).starts_with("define") || c.interner.name(h) == crate::datatypes::GROUP)))).collect();
            // What a form made is at it, or within it (a group's member's).
            found.dedup_by(|(at, _), (of, _)| of.start <= at.start && at.end <= of.end);
            Ok(found)
        })
        .map_err(|e: crate::FxError| e.message.into())
}

/// The logic functions `f` calls (`Named::Call`), each once, onto `out`.
fn calls_in(f: &Formula<Named>, out: &mut Vec<fixpt_read::Sym>) {
    fn named(n: &Named, out: &mut Vec<fixpt_read::Sym>) {
        if let Named::Call(g, xs) = n {
            if !out.contains(g) {
                out.push(*g);
            }
            for x in xs.iter() {
                atoms(x, out);
            }
        }
    }
    fn atoms(e: &Expr<Named>, out: &mut Vec<fixpt_read::Sym>) {
        match e {
            Expr::Atom(n) => named(n, out),
            Expr::Lit(_) => {}
            Expr::Add(x, y) | Expr::Sub(x, y) | Expr::Mul(x, y) => {
                atoms(x, out);
                atoms(y, out);
            }
        }
    }
    match f {
        Formula::True | Formula::False => {}
        Formula::Rel(_, x, y) => {
            atoms(x, out);
            atoms(y, out);
        }
        Formula::Holds(n) => named(n, out),
        Formula::Not(p) => calls_in(p, out),
        Formula::And(ps) | Formula::Or(ps) => ps.iter().for_each(|p| calls_in(p, out)),
        Formula::Implies(p, q) => {
            calls_in(p, out);
            calls_in(q, out);
        }
    }
}

/// The specification of `t`, a global's type, as far as a run can check it,
/// `kept` of what a build leaves out being run: where no ghost code runs,
/// less what it says of ghost cells; and if its `requires` says anything of
/// one, no `ensures`, which may follow from that alone.
fn run_spec(c: &crate::Checker, t: TyId, kept: Kept) -> Option<Spec> {
    let spec = c.spec_of(t)?;
    let Ty::Subr { params, .. } = c.arena.get(c.arena.resolve(t)) else { return None };
    if kept == Kept::Both {
        return Some((*spec).clone());
    }
    let requires = c.less_ghost(&spec.requires, params);
    let ensures = if ghosts_in(c, &spec.requires, params) { Formula::True } else { c.less_ghost(&spec.ensures, params) };
    Some(Spec { requires, ensures, ..(*spec).clone() })
}

/// Whether `f` reads a ghost cell.
fn ghosts_in(c: &crate::Checker, f: &Formula<Named>, params: &[TyId]) -> bool {
    crate::specs::gets(&c.less_ghost(f, params)).len() != crate::specs::gets(f).len()
}

/// Whether the specification of `t` says anything of ghost state that no run
/// checks, and whether its `requires` does.
fn says_of_ghosts(session: &Fx26Session, t: TyId) -> (bool, bool) {
    let c = &session.checker;
    let (Some(spec), Ty::Subr { params, .. }) = (c.spec_of(t), c.arena.get(c.arena.resolve(t))) else { return (false, false) };
    let [requires, ensures] = [&spec.requires, &spec.ensures].map(|f| ghosts_in(c, f, params));
    (requires || ensures, requires)
}

/// What `t`, a global's type, is tested as, if it is a specified
/// procedure's or a harness's: its parameters' draws, and its
/// specification.
fn testable(session: &Fx26Session, t: TyId) -> Option<(Vec<Draw>, Option<Spec>)> {
    // Every procedure is tested that can be: what it calls checks its
    // specifications as it runs.
    let c = &session.checker;
    let Ty::Subr { effect, params, .. } = c.arena.get(c.arena.resolve(t)).clone() else { return None };
    let given: Vec<crate::ast::Region> = params.iter().filter_map(|p| if let Ty::Ref(_, r) = c.arena.get(c.arena.resolve(*p)) { Some(*r) } else { None }).collect();
    let seen = |a: &Atom| matches!(a, Atom::Write(r) if !given.contains(r) && !c.at_ghost(*r)) || matches!(a, Atom::Init(_) | Atom::Send(_) | Atom::Receive(_) | Atom::Await(_) | Atom::Io(_) | Atom::Goto(_) | Atom::Comefrom(_) | Atom::Nondet | Atom::Stage | Atom::Var(_) | Atom::App(_));
    if effect.0.iter().any(seen) {
        return None;
    }
    let draws = params.iter().map(|p| draw_of(session, *p)).collect::<Option<Vec<_>>>()?;
    let spec = run_spec(c, t, c.kept).filter(|s| !s.requires.trivial() || !s.ensures.trivial());
    Some((draws, spec))
}

fn draw_of(session: &Fx26Session, t: TyId) -> Option<Draw> {
    draw_within(session, t, SEALS)
}

fn draw_within(session: &Fx26Session, t: TyId, seals: usize) -> Option<Draw> {
    let c = &session.checker;
    let t = c.arena.resolve(t);
    match c.arena.get(t).clone() {
        _ if t == c.int => Some(Draw::Int),
        _ if t == c.bool_ => Some(Draw::Bool),
        Ty::Ref(held, crate::ast::Region::Const(_)) => Some(Draw::Ref(Box::new(draw_within(session, held, seals)?), c.show_ty(t))),
        Ty::Nat(crate::ast::Size::Finite) => Some(Draw::Nat),
        Ty::Nat(n) => n.as_lit().map(Draw::Exactly),
        Ty::Pair(e, tail, _, true) if c.arena.resolve(tail) == t => Some(Draw::List(Box::new(draw_within(session, e, seals)?), c.show_ty(t))),
        Ty::Named { which, args } if args.is_empty() && seals > 0 && c.generatives[which as usize].datatype && c.seal_of(which).is_none() => {
            let Ty::Sum(arms, _) = c.arena.get(c.arena.resolve(c.generatives[which as usize].rep)) else { return None };
            // Each constructor, if its name is its own still, whose members
            // can be drawn.
            let by = arms.iter().filter_map(|(tag, _)| {
                let Ty::Subr { params, result, .. } = c.arena.get(c.arena.resolve(c.global_type(*tag)?)) else { return None };
                let makes = matches!(c.arena.get(c.arena.resolve(*result)), Ty::Named { which: w, .. } if *w == which);
                let members = params.iter().map(|p| draw_within(session, *p, seals.min(DATATYPES) - 1)).collect::<Option<Vec<_>>>()?;
                makes.then(|| (c.name(*tag).to_string(), members))
            });
            Some(by.collect::<Vec<_>>()).filter(|by| !by.is_empty()).map(Draw::Made)
        }
        Ty::Named { which, args } if args.is_empty() && seals > 0 => {
            let (n, rep) = c.seal_of(which)?;
            Some(Draw::Sealed(c.name(n).to_string(), Box::new(draw_within(session, rep, seals - 1)?)))
        }
        _ => None,
    }
}

/// A fixed sequence of pseudo-random numbers (a linear congruential
/// generator, Knuth's constants).
struct Seq(u64);

impl Seq {
    fn next(&mut self, below: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % below
    }
}

/// The `k`th value of draw `d`, for parameter `j`, as written.
fn value(d: &Draw, k: usize, j: usize, seq: &mut Seq) -> String {
    let int = |seq: &mut Seq| if k < EDGES.len() { EDGES[(k + 3 * j) % EDGES.len()] } else { seq.next(201) as i64 - 100 };
    match d {
        Draw::Int => int(seq).to_string(),
        Draw::Nat => int(seq).abs().to_string(),
        Draw::Exactly(k) => k.to_string(),
        Draw::Sealed(n, d) => format!("({n} {})", value(d, k, j, seq)),
        Draw::Ref(d, t) => format!("(the {t} (new {}))", value(d, k, j, seq)),
        Draw::Made(by) => {
            let (tag, members) = &by[if k < by.len() { k } else { seq.next(by.len() as u64) as usize }];
            let members: String = members.iter().enumerate().map(|(i, d)| format!(" {}", value(d, k + i, j + i, seq))).collect();
            format!("({tag}{members})")
        }
        Draw::Bool => if (k + j) % 2 == 0 { "#t" } else { "#f" }.to_string(),
        Draw::List(e, t) => {
            let n = if k < 5 { k } else { seq.next(6) as usize };
            let xs: Vec<String> = (0..n).map(|i| value(e, k + i + 1, j + i, seq)).collect();
            if xs.is_empty() { format!("(the {t} nil)") } else { format!("(the {t} (list {}))", xs.join(" ")) }
        }
    }
}

/// The cell a specification reads, as its procedure's body names it; and
/// what a checking copy calls what it held on entry.
fn cell_name(c: &crate::Checker, cell: SpecCell, names: &[String]) -> String {
    match cell {
        SpecCell::Param(i) => names.get(i).cloned().unwrap_or_else(|| "?".into()),
        SpecCell::Global(g) => c.name(g).to_string(),
    }
}

fn old_name(c: &crate::Checker, cell: SpecCell, names: &[String]) -> String {
    let of = if matches!(cell, SpecCell::Param(_)) { "" } else { "global-" };
    format!("%old-{of}{}", cell_name(c, cell, names))
}

/// The `k`th input of parameters `draws`: each value as written; of two
/// `ref`s of one type, on every other input the one, as `%in-I`, `I` the
/// first's number, since a program may give one cell as both.
fn inputs(draws: &[Draw], k: usize, seq: &mut Seq) -> Vec<String> {
    let type_of = |d: &Draw| if let Draw::Ref(_, t) = d { Some(t.clone()) } else { None };
    let twin = |j: usize| (0..j).find(|i| k % 2 == 1 && type_of(&draws[j]).is_some_and(|t| type_of(&draws[*i]) == Some(t)));
    draws.iter().enumerate().map(|(j, d)| twin(j).map_or_else(|| value(d, k, j, seq), |i| format!("%in-{i}"))).collect()
}

/// Whether input `a` is a new cell (`value`'s, of a `Draw::Ref`).
fn is_cell(a: &str) -> bool {
    a.starts_with("(the (ref ")
}

/// `body` with each new cell of `args` bound, as `%in-I`.
fn given(args: &[String], body: &str) -> String {
    let bound: Vec<String> = args.iter().enumerate().filter(|(_, a)| is_cell(a)).map(|(i, a)| format!("(%in-{i} {a})")).collect();
    if bound.is_empty() { body.to_string() } else { format!("(let* ({}) {body})", bound.join(" ")) }
}

/// Input `i` of `args`, within `given`: a cell by its name; any other as
/// written, since a literal `2` is a `nat`, and a variable bound to it an
/// `int`.
fn operand(args: &[String], i: usize) -> String {
    if is_cell(&args[i]) { format!("%in-{i}") } else { args[i].clone() }
}

/// `args` said, each by its parameter's name.
fn shown(names: &[String], args: &[String]) -> String {
    let said = |a: &String| a.strip_prefix("%in-").and_then(|i| names.get(i.parse::<usize>().ok()?)).unwrap_or(a).clone();
    if args.is_empty() { "no input".into() } else { names.iter().zip(args).map(|(n, a)| format!("{n} = {}", said(a))).collect::<Vec<_>>().join(", ") }
}

/// Whether `spec`'s `requires` does not hold of input `args`.
fn not_an_input(session: &mut Fx26Session, spec: Option<&Spec>, names: &[String], args: &[String]) -> Result<bool, String> {
    // Each parameter's value, and what each cell the `requires` reads holds.
    let mut bound: Vec<String> = names.iter().enumerate().map(|(i, n)| format!("({n} {})", operand(args, i))).collect();
    // One sealed that its type's invariant does not hold of is no value.
    if !bound.is_empty() && session.checker.has_invariants() && matches!(run(session, &given(args, &format!("(let* ({}) #t)", bound.join(" "))))?, Ran::Failed(e) if e.contains(INVARIANT)) {
        return Ok(true);
    }
    let Some(s) = spec.filter(|s| !s.requires.trivial()) else { return Ok(false) };
    for (cell, _) in crate::specs::gets(&s.requires) {
        bound.push(format!("({} (get {}))", old_name(&session.checker, cell, names), cell_name(&session.checker, cell, names)));
    }
    let asked = given(args, &format!("(let* ({}) {})", bound.join(" "), source(&session.checker, &s.requires, names)));
    Ok(matches!(run(session, &asked)?, Ran::Value(v) if v == "#f"))
}

/// A proposition of a specification as an expression of FX-26, each
/// parameter by `names`, the result `%r`.
fn source(c: &crate::Checker, f: &Formula<Named>, names: &[String]) -> String {
    fn atom(c: &crate::Checker, n: &Named, names: &[String]) -> String {
        let p = |i: usize| names.get(i).cloned().unwrap_or_else(|| "?".into());
        match *n {
            Named::Param(i) => p(i),
            Named::Get(cell, old) => {
                if old { old_name(c, cell, names) } else { format!("(get {})", cell_name(c, cell, names)) }
            }
            Named::Result => "%r".into(),
            Named::Length(i) => format!("(length {})", p(i)),
            Named::Shape(i, k) => format!("({} {})", crate::check::SHAPES[k].1, p(i)),
            Named::Acyclic(i) => format!("(acyclic? {})", p(i)),
            Named::Nat(i) => format!("(nat? {})", p(i)),
            Named::LengthIs(i, j) => format!("(length-is? {} {})", p(i), p(j)),
            // A logic function's call, as written: the global called.
            Named::Call(g, ref xs) => {
                let xs: String = xs.iter().map(|x| format!(" {}", crate::logic::show_expr(x, &|n: &Named| atom(c, n, names)))).collect();
                format!("({}{xs})", c.name(g))
            }
        }
    }
    let atom = |n: &Named| atom(c, n, names);
    let expr = |e: &Expr<Named>| crate::logic::show_expr(e, &atom);
    let all = |ps: &[Formula<Named>]| ps.iter().map(|p| format!(" {}", source(c, p, names))).collect::<String>();
    match f {
        Formula::True => "#t".into(),
        Formula::False => "#f".into(),
        Formula::Rel(r, x, y) => {
            let (x, y) = (expr(x), expr(y));
            match r {
                crate::ast::Rel::Lt => format!("(< {x} {y})"),
                crate::ast::Rel::Le => format!("(<= {x} {y})"),
                crate::ast::Rel::Eq => format!("(= {x} {y})"),
                crate::ast::Rel::Ne => format!("(not (= {x} {y}))"),
            }
        }
        Formula::Holds(n) => atom(n),
        Formula::Not(p) => format!("(not {})", source(c, p, names)),
        Formula::And(ps) if ps.is_empty() => "#t".into(),
        Formula::And(ps) => format!("(and{})", all(ps)),
        Formula::Or(ps) if ps.is_empty() => "#f".into(),
        Formula::Or(ps) => format!("(or{})", all(ps)),
        Formula::Implies(p, q) => format!("(or (not {}) {})", source(c, p, names), source(c, q, names)),
    }
}

/// How a run ended: with a value, written; passed over (an `assume` that
/// did not hold); out of steps; an `assert` that did not hold; failing
/// otherwise.
enum Ran {
    Value(String),
    PassedOver,
    Unfinished,
    Asserted,
    Failed(String),
}

fn run(session: &mut Fx26Session, text: &str) -> Result<Ran, String> {
    Ok(match session.run_program(text).map_err(|e| format!("{text}: {}", e.message))? {
        Ok(v) => Ran::Value(v),
        Err(e) if e.contains("assumption not met") => Ran::PassedOver,
        Err(e) if e.contains("assertion failed") => Ran::Asserted,
        Err(e) if e.contains("step") && e.contains("limit") => Ran::Unfinished,
        Err(e) => Ran::Failed(e),
    })
}

/// How a call on an input went: it kept every specification, giving
/// this; it was passed over; it did not end in time; a specification or
/// an `assert` did not hold (`Broken`); it failed otherwise.
pub enum Tried {
    Kept(String),
    PassedOver,
    Unfinished,
    Broken(Broken),
    Failed(String),
}

/// A specification that did not hold in a run: whose it was (`its
/// ensures`, `the requires of clamp`, `an `assert``), the input said, and,
/// of its own `ensures`, the result.
pub struct Broken {
    pub what: String,
    pub input: String,
    pub result: Option<String>,
}

impl Broken {
    /// As `fixpt test` says it.
    pub fn said(&self) -> String {
        let r = self.result.as_ref().map_or(String::new(), |r| format!(": the result is {r}"));
        format!("{} does not hold, for {}{r}", self.what, self.input)
    }
}

/// `name` called on `args`, in a session running its program
/// `instrumented`.
fn tried(session: &mut Fx26Session, name: &str, args: &[String], shown: &str) -> Result<Tried, String> {
    let call = |f: &str| given(args, &format!("({f}{})", (0..args.len()).map(|i| format!(" {}", operand(args, i))).collect::<String>()));
    Ok(match run(session, &call(name))? {
        Ran::Value(v) => Tried::Kept(v),
        Ran::PassedOver => Tried::PassedOver,
        Ran::Unfinished => Tried::Unfinished,
        Ran::Asserted => Tried::Broken(Broken { what: "an `assert`".into(), input: shown.into(), result: None }),
        // A specification that does not hold: its own `ensures`, shown
        // with the result its copy that does not check gives; or what it
        // calls, said by whose.
        Ran::Failed(e) if e.contains(&format!("the ensures of {name} does not hold")) => {
            let result = match run(session, &call(&format!("{PLAIN}{name}")))? {
                Ran::Value(v) => Some(v),
                _ => None,
            };
            Tried::Broken(Broken { what: "its ensures".into(), input: shown.into(), result })
        }
        Ran::Failed(e) if e.contains("does not hold") => {
            let what = e.rsplit_once("the ").map_or(e.as_str(), |(_, w)| w).trim_end_matches(" does not hold");
            Tried::Broken(Broken { what: format!("the {what}"), input: shown.into(), result: None })
        }
        Ran::Failed(e) => Tried::Failed(format!("fails for {shown}: {e}")),
    })
}

/// A procedure's parameters' names (its specification's, else its
/// `lambda`'s) and draws, by its name in a session running its program
/// `instrumented` (`replaying`); none if it cannot be called on drawn
/// values.
fn callable(session: &Fx26Session, name: &str, params: &[String]) -> Option<(Vec<String>, Vec<Draw>, Option<Spec>)> {
    let n = session.checker.interner.get(name)?;
    let (draws, spec) = testable(session, session.checker.global_type(n)?)?;
    let names = (0..draws.len())
        .map(|i| match spec.as_ref().and_then(|s| s.params.get(i).copied().flatten()) {
            Some(n) => session.checker.interner.name(n).to_string(),
            None => own_name(params, i),
        })
        .collect();
    Some((names, draws, spec))
}

/// Program `text`, run in `session` with its specifications checked as it
/// runs, its definitions only: for calls to replay (`replay`). The names
/// it defines, each with its `lambda`'s parameters.
pub fn replaying(session: &mut Fx26Session, text: &str) -> Result<Vec<(String, Vec<String>)>, String> {
    let (checked, defined, _) = instrumented(session, text)?;
    let forms = definitions_of(session, &checked)?;
    let defs: String = forms.iter().filter(|(_, defines)| *defines).map(|(f, _)| format!("{}\n", crate::chars::slice(&checked, *f))).collect();
    if let Err(e) = session.run_program(&defs).map_err(|e| e.message)? {
        return Err(format!("the program's definitions fail: {e}"));
    }
    Ok(defined)
}

/// `name`, of a program `replaying` ran, called on the values `given`
/// some of its parameters, by position (as written: `5`, `#t`), the rest
/// their first drawn value: how it went, the input said, and its values
/// as written. None if it cannot be called so.
pub fn replay(session: &mut Fx26Session, defined: &[(String, Vec<String>)], name: &str, given: &[(usize, String)]) -> Result<Option<(Tried, String, Vec<String>)>, String> {
    let params = defined.iter().find(|(n, _)| n == name).map(|(_, ps)| ps.clone()).unwrap_or_default();
    let Some((names, draws, spec)) = callable(session, name, &params) else { return Ok(None) };
    let mut seq = Seq(0x5eed);
    // A value given of the parameter's kind only: a list's a list (`nil`,
    // `(list …)`), at the parameter's type; an integer the logic gives a
    // list (`smt`'s constants) is none of its values.
    let given_for = |j: usize, d: &Draw| {
        let (_, v) = given.iter().find(|(i, _)| *i == j)?;
        let list = v == "nil" || v.starts_with("(list");
        let (seals, d) = d.unsealed();
        let v = match d {
            Draw::List(_, t) if list => Some(format!("(the {t} {v})")),
            Draw::List(..) | Draw::Made(_) => None,
            _ if list => None,
            // A cell's, what it holds.
            Draw::Ref(_, t) => Some(format!("(the {t} (new {v}))")),
            _ => Some(v.clone()),
        };
        v.map(|v| seals.iter().rev().fold(v, |v, n| format!("({n} {v})")))
    };
    let args: Vec<String> = draws.iter().enumerate().map(|(j, d)| given_for(j, d).unwrap_or_else(|| value(d, 0, j, &mut seq))).collect();
    // Not an input of its own `requires`: passed over.
    let shown = shown(&names, &args);
    if not_an_input(session, spec.as_ref(), &names, &args)? {
        return Ok(Some((Tried::PassedOver, shown, args)));
    }
    tried(session, name, &args, &shown).map(|t| Some((t, shown, args)))
}

/// Expression `e`'s value, as written, in a session running a program
/// `replaying` ran; none if it does not give one.
pub fn evaluated(session: &mut Fx26Session, e: &str) -> Option<String> {
    match run(session, e) {
        Ok(Ran::Value(v)) => Some(v),
        _ => None,
    }
}

/// A value of the logic's as FX-26 writes it.
pub fn written(v: &crate::smt::Val) -> String {
    match v {
        crate::smt::Val::Int(k) => k.to_string(),
        crate::smt::Val::Bool(b) => if *b { "#t" } else { "#f" }.to_string(),
        crate::smt::Val::List(xs) if xs.is_empty() => "nil".into(),
        crate::smt::Val::List(xs) => format!("(list{})", xs.iter().map(|x| format!(" {}", written(x))).collect::<String>()),
    }
}

/// Parameter `i` by its `lambda`'s name, of `params`: a constructor's are the
/// front end's own, which no program writes.
fn own_name(params: &[String], i: usize) -> String {
    params.get(i).filter(|p| !p.starts_with('§')).cloned().unwrap_or(format!("%p{i}"))
}

fn test_one(session: &mut Fx26Session, name: &str, params: &[String], draws: &[Draw], spec: Option<&Spec>, runs: usize) -> Result<Tested, String> {
    // Each parameter by its specification's name, else its `lambda`'s.
    let names: Vec<String> = (0..draws.len())
        .map(|i| match spec.and_then(|s| s.params.get(i).copied().flatten()) {
            Some(n) => session.checker.interner.name(n).to_string(),
            None => own_name(params, i),
        })
        .collect();
    let mut t = Tested { name: name.to_string(), expression: false, runs: 0, passed_over: 0, unfinished: 0, counterexample: None, failure: None, ghost: false };
    let mut seq = Seq(0x5eed);
    // Of no parameters, one input.
    for k in 0..if draws.is_empty() { runs.min(1) } else { runs } {
        let args = inputs(draws, k, &mut seq);
        let shown = shown(&names, &args);
        t.runs += 1;
        // Not an input of its own `requires`.
        if not_an_input(session, spec, &names, &args)? {
            t.passed_over += 1;
            continue;
        }
        match tried(session, name, &args, &shown)? {
            Tried::Kept(_) => {}
            Tried::PassedOver => t.passed_over += 1,
            Tried::Unfinished => t.unfinished += 1,
            Tried::Broken(b) => {
                t.counterexample = Some(b.said());
                break;
            }
            Tried::Failed(f) => {
                t.failure.get_or_insert(f);
            }
        }
    }
    Ok(t)
}
