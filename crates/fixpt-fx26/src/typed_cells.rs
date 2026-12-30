//! Typed cellular code (`docs/research/typed-cellular-code.md`): a word's
//! certificate, and a verifier that checks the word's cells against it in
//! one pass, as Hoare logic: each routine a triple, the certificate's
//! assertions at the word's entry, exit and branch targets, and every
//! precondition a verification condition (VC) to discharge.
//!
//! The propositions start with type assertions, `(: t T)`, which the
//! verifier discharges itself, by subtyping (no inference: the certificate
//! gave what inference found). The others (`Prop`'s rest) are the logic's
//! room to grow: a VC the verifier cannot discharge is kept, open, for a
//! prover outside.

use crate::ast::{Effect, Region, Size, Ty, TyId};
use fixpt_read::Sym;
use crate::check::Checker;
use crate::logic::{Expr, Formula};
use fixpt_heap::layout::cellular::{operands, CLOSURE_FREE0, CLOSURE_WORD, GLOBAL_NAME, GLOBAL_VALUE, PRIMITIVES, ROUTINES, WORD_CELL0};
use fixpt_heap::{Heap, ObjType, Value};
use fixpt_hash::HashMap;

/// A term of the logic: what names a value at a cell boundary. A place
/// (`Slot`, `Free`), a literal, a value the verifier made (`Made`, the
/// result of an operation, named by number), or a function of the logic
/// applied (`(car t)`, `(field 2 t)`, `(eq t u)`): a term never runs.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Slot(usize),
    Free(usize),
    Lit(Value),
    Made(u32),
    App(&'static str, Vec<Term>),
    /// A logic function's value at its arguments (`ast::Named::Call`): a
    /// call of it in the cells, or in a specification, by its name.
    Call(std::rc::Rc<str>, Vec<Term>),
}

/// An integer relation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Rel {
    Lt,
    Le,
    Eq,
}

/// A proposition of the logic. `Has` is the baseline, the only one the
/// compilers' certificates state today; the rest are what assertions
/// beyond types are made of.
#[derive(Clone, Debug, PartialEq)]
pub enum Prop {
    /// `(: t T)`: `t`'s value is of type `T`.
    Has(Term, TyId),
    /// `(eq t u)`: the same value.
    Same(Term, Term),
    /// `(< t u)`, `(<= t u)`, `(= t u)`, of integers.
    Rel(Rel, Term, Term),
    Not(Box<Prop>),
    And(Vec<Prop>),
    Or(Vec<Prop>),
    Implies(Box<Prop>, Box<Prop>),
}

/// A word's certificate: its signature (the types of its parameters, slots
/// `0 …`, and of its free values; its result's and its latent effect, none
/// for a word that ends in `exit`), and assertions before some of its
/// cells, by cell number: at a branch target, what the join rule cannot
/// give.
#[derive(Clone, Debug, Default)]
pub struct Cert {
    /// The binders of a polymorphic value's word (a `plambda`'s): its
    /// types are under them, and a closure over it is of a `poly` type.
    pub poly: Vec<Vec<(crate::ast::DVar, crate::ast::Kind)>>,
    pub params: Vec<TyId>,
    /// Each parameter as bound inside the word, if not as declared: the
    /// declared type opened (a `nat`'s size named, an array's length, a
    /// module's abstract types), with the variables opened, which must be
    /// fresh: in no other type of the signature.
    pub inside: Vec<Option<(TyId, Vec<crate::ast::DVar>)>>,
    pub frees: Vec<TyId>,
    pub result: Option<TyId>,
    pub effect: Option<Effect>,
    pub notes: Vec<(usize, Vec<Prop>)>,
    /// The cells that run a standard operation, by cell number: its name,
    /// and what its type's binders are instantiated at (checking found it;
    /// the verifier substitutes, and does not search).
    pub ops: Vec<(usize, String, Vec<crate::ast::D>)>,
    /// A conversion's: the type it is bound at, between a representation
    /// and its abstract type (a module's `up-t`, `down-t`), where its
    /// signature is the representation's identity. Checked (`conversion`),
    /// not trusted.
    pub conversion: Option<TyId>,
    /// Where a `plambda`'s body is, by its first cell and the cell after
    /// its last, and its binders: the value it makes there, if made purely,
    /// is of the `poly` type over them (`generalize`).
    /// And how many of `ops` are before it ends: those at its last cell
    /// are inside it, the rest of that cell's after (a `proj` of it).
    pub gens: Vec<(usize, usize, Vec<(crate::ast::DVar, crate::ast::Kind)>, usize)>,
    /// The cells whose standard operation runs at its own binders, not
    /// instantiated: a standard operation's word as a value, verified
    /// generically.
    pub own_ops: Vec<usize>,
    /// Where data made packs abstract types (a module taking in another's,
    /// `include`): each fresh abstract type, with its witness. The values are
    /// checked with each witness in its type's place; the data made has the
    /// type with them abstract.
    pub packs: Vec<(usize, Vec<(crate::ast::DVar, TyId)>)>,
    /// Each region's scope (`letregion`, `letfreeze`, `letrena`,
    /// `letreap`): its first cell, the cell after its last, its form and
    /// its variable. Closed, its effects on it are masked and its value
    /// must not mention it (`letfreeze`: frozen).
    pub regions: Vec<(usize, usize, crate::ast::RegionForm, crate::ast::DVar)>,
    /// The cells of expressions whose effect checking masked, each from
    /// where to where: the verifier masks what they do as it finds them
    /// seen (`Verifier::masked`).
    pub masks: Vec<(usize, usize)>,
    /// The cells of each expression compiled, from where to where, and its
    /// span in the program's text: where what is said of a cell is, in
    /// the source (the innermost expression's whose cells it is among).
    pub sources: Vec<(usize, usize, fixpt_read::Span)>,
    /// Before which cell a `let`'s binding, in which slot, is opened as
    /// checking bound it (an array's length named): its type then, and the
    /// variables opened, fresh.
    pub opens: Vec<(usize, usize, TyId, Vec<crate::ast::DVar>)>,
    /// A standard `vsubr`'s word (`list`'s): its signature the procedure of
    /// one list this type, `(vsubr e t r)`, applies, `(subr e ((listof t
    /// acyclic)) r)`; filled in by `Certs::settle`.
    pub vsubr: Option<TyId>,
    /// Its specification (`requires`, `ensures`), its parameters by slot:
    /// assumed at entry, proved at each `return` (§8 of the note).
    pub spec: Option<std::rc::Rc<crate::ast::Spec>>,
    /// Of an `allof`'s lambda, or one inside it: the certificate at each
    /// signature it was checked at, one per member (`NodeFacts::
    /// lambda_variants`). The word must verify at each, and a closure of
    /// it is of their `allof`.
    pub variants: Vec<Cert>,
}

/// The certificates a compilation made: each word's, and each global cell's
/// type, by the word's or cell's address. Good until the heap collects.
#[derive(Default)]
pub struct Certs {
    pub words: HashMap<u64, Cert>,
    pub globals: HashMap<u64, TyId>,
    /// Each module's abstract type, by its variable: the representation its
    /// conversions are certified at. Made by `Certs::settle`, which refuses
    /// two that differ.
    pub reps: HashMap<crate::ast::DVar, TyId>,
    /// The generative datatypes modules define (`TODO.md` §374), each
    /// abstract type's variable and its representation, whose variants the
    /// cells of a constructor and of a `tagcase` make and read. Made by
    /// `Certs::settle`, from the checker's.
    pub datatypes: Vec<(crate::ast::DVar, TyId)>,
    /// The globals a path of a module's abstract types is read from
    /// (`TODO.md` §307): each cell whose binding names its module's paths'
    /// types, `mid.a..t` (`Checker::module_anchors`), by the binding's
    /// anchor, and the members from it to the module the cell holds: none
    /// for the binding's own, the path for one that keeps a path's
    /// (`(define q (with outer mid))`, `Checker::kept_here`), whose write
    /// must be of that path (`global!`). Only a cell the program writes
    /// once; a binding's own, the one global of its anchor: every read of
    /// it is then the one module, and a path from it the same module
    /// wherever it is read. Made by `Certs::settle`.
    pub path_roots: HashMap<u64, (crate::ast::DVar, Vec<Sym>)>,
    /// Each path's abstract type, by the anchor of the binding it is from,
    /// the members from that binding, and the type's name: the variable
    /// the checkers have for it (`Checker::path_members`), each of one path.
    pub path_vars: HashMap<(crate::ast::DVar, Vec<Sym>, Sym), crate::ast::DVar>,
    /// Each abstract type a global's module type binds, by its variable:
    /// the one cell whose module it names, if it is bound by no other
    /// global's type and the cell is written once; `None` if bound so but not of one cell. A
    /// member read from another value is at a fresh variable
    /// (`Verifier::unpacked`). Made by `Certs::settle`.
    pub binder_owners: HashMap<crate::ast::DVar, Option<u64>>,
    /// The global cells the program writes more than once: a read of one
    /// is not the value another read of it is.
    pub rewritten: fixpt_hash::HashSet<u64>,
    /// Types found to have a value (`Verifier::no_value`).
    pub valued: std::cell::RefCell<crate::ast::TySet>,
    /// The names the program defines more than once, in one cell or in
    /// several (`docs/fx26.md`, "Redefinition"): what a specification calls
    /// by such a name is not one function (`Verifier::called`).
    pub redefined: fixpt_hash::HashSet<Sym>,
}

impl Certs {
    /// The abstract types' representations, from the conversions'
    /// certificates: each conversion's signature is `(R) -> R`, and the type
    /// it is bound at names the variable. Two conversions of one variable at
    /// different representations are an error: the certificates would let a
    /// value of one be taken for the other.
    /// And each standard `vsubr`'s word's signature, its type unfolded.
    pub fn settle(&mut self, c: &mut Checker, heap: &Heap) -> Result<(), String> {
        self.settle_paths(c, heap);
        for cert in self.words.values_mut() {
            let Some(t) = cert.vsubr else { continue };
            let Some((effect, params, result)) = unfolded(c, t).and_then(|s| c.arena.get(s).as_subr()) else {
                return Err(format!("a vsubr's word signed {}", c.show_ty(t)));
            };
            (cert.params, cert.result, cert.effect) = (params, Some(result), Some(effect));
        }
        for cert in self.words.values() {
            let (Some(t), [rep]) = (cert.conversion, &cert.params[..]) else { continue };
            let Some((_, ps, r)) = c.arena.get(c.arena.resolve(t)).as_subr() else { continue };
            for side in [ps.first().copied(), Some(r)].into_iter().flatten() {
                if let Ty::Var(v) = c.arena.get(c.arena.resolve(side)) {
                    match self.reps.insert(*v, *rep) {
                        Some(old) if c.arena.resolve(old) != c.arena.resolve(*rep) => {
                            return Err(format!("two representations certified for {}", c.show_ty(side)));
                        }
                        _ => {}
                    }
                }
            }
        }
        // Each at its conversions' representation, if they are certified:
        // there the types it names of a module among its own's items are
        // that module's, which was not checked yet as it was noted.
        self.datatypes = c.facts.datatypes.iter().map(|(v, rep)| (*v, self.reps.get(v).copied().unwrap_or(*rep))).collect();
        Ok(())
    }
}

impl Certs {
    /// `path_roots` and `path_vars`, from the checker's anchors and the
    /// words' cells.
    fn settle_paths(&mut self, c: &Checker, heap: &Heap) {
        let mut writes: HashMap<u64, usize> = HashMap::default();
        for raw in self.words.keys() {
            for ins in cells_of(heap, Value::from_raw(*raw)) {
                if ins.name == Some("global!") {
                    *writes.entry(ins.ops[0].raw()).or_default() += 1;
                }
            }
        }
        let once = |cell: &u64| writes.get(cell).copied().unwrap_or(0) <= 1;
        self.rewritten = writes.iter().filter(|(_, n)| **n > 1).map(|(cell, _)| *cell).collect();
        let mut names: HashMap<Sym, usize> = HashMap::default();
        for (cell, n) in &writes {
            if let Some(name) = global_name(c, heap, Value::from_raw(*cell)) {
                *names.entry(name).or_default() += n;
            }
        }
        self.redefined = names.into_iter().filter(|(_, n)| *n > 1).map(|(name, _)| name).collect();
        let mut binders: HashMap<crate::ast::DVar, Vec<u64>> = HashMap::default();
        for (cell, t) in &self.globals {
            if let Ty::Module { abs, .. } = c.arena.get(c.arena.resolve(*t)) {
                for (_, w) in abs {
                    binders.entry(*w).or_default().push(*cell);
                }
            }
        }
        self.binder_owners = binders
            .into_iter()
            .map(|(w, cells)| {
                let owner = match cells[..] {
                    [cell] if once(&cell) => Some(cell),
                    _ => None,
                };
                (w, owner)
            })
            .collect();
        let mut by_anchor: HashMap<crate::ast::DVar, Vec<u64>> = HashMap::default();
        for (cell, t) in &self.globals {
            if let Some(anchor) = own_anchor(c, *t) {
                by_anchor.entry(anchor).or_default().push(*cell);
            } else if let Some(a) = c.module_anchors.get(t)
                && let Some(steps) = c.path_steps.get(&(a.anchor, a.path.clone()))
                && once(cell)
            {
                self.path_roots.insert(*cell, (a.anchor, steps.clone()));
            }
        }
        for (anchor, cells) in by_anchor {
            if let [cell] = cells[..]
                && once(&cell)
            {
                self.path_roots.insert(cell, (anchor, Vec::new()));
            }
        }
        let mut owners: HashMap<crate::ast::DVar, usize> = HashMap::default();
        for ws in c.anchored_vars.values() {
            for w in ws {
                *owners.entry(*w).or_default() += 1;
            }
        }
        for (anchor, ws) in &c.anchored_vars {
            for w in ws {
                if let Some((steps, a)) = c.path_members.get(w)
                    && owners.get(w) == Some(&1)
                {
                    self.path_vars.insert((*anchor, steps.clone(), *a), *w);
                }
            }
        }
    }
}

/// The anchor of the binding a module of type `t` is, if it is the
/// binding's own (`Checker::name_module`), not a path's kept
/// (`Checker::kept_here`, `(define p (with mid a))`).
fn own_anchor(c: &Checker, t: TyId) -> Option<crate::ast::DVar> {
    let a = c.module_anchors.get(&t)?;
    (!c.path_steps.contains_key(&(a.anchor, a.path.clone()))).then_some(a.anchor)
}

/// Word `word`'s cells, each with its operands.
fn cells_of(heap: &Heap, word: Value) -> Vec<Ins> {
    let n = heap.bloblet_head(word).fields;
    let mut out = Vec::new();
    let mut k = WORD_CELL0;
    while k <= n {
        let cell = heap.bloblet_slot(word, k); // fields: the word's cells, walked by their operands
        let (name, m) = if cell.is_fixnum() && (cell.as_fixnum() as usize) < PRIMITIVES {
            let name = ROUTINES[cell.as_fixnum() as usize].0;
            (Some(name), operands(name))
        } else {
            (None, 0)
        };
        let ops = (1..=m).map(|j| heap.bloblet_slot(word, k + j)).collect(); // fields: the cell's operands
        out.push(Ins { at: k - WORD_CELL0, name, ops });
        k += 1 + m;
    }
    out
}

/// `vsubr` type `t`, unfolded: `(vsubr e t r)` is `(subr e ((listof t
/// acyclic)) r)`.
fn unfolded(c: &mut Checker, t: TyId) -> Option<TyId> {
    match c.arena.get(c.arena.resolve(t)).clone() {
        Ty::Named { which: 0, args } => Some(c.unfold(0, &args)),
        _ => None,
    }
}

/// What verifying a word found: how many VCs it discharged, those that
/// failed (the word refused), those left open (for a prover outside), the
/// debts (preconditions the machine checks as it runs, failing safely
/// where one does not hold: `car` of a list that may be `nil`, `TODO.md`
/// §86), and, if it stopped, at which routine it has no rule for yet.
#[derive(Debug, Default)]
pub struct Outcome {
    pub discharged: usize,
    pub failed: Vec<String>,
    pub open: Vec<String>,
    pub debts: Vec<String>,
    /// What the certificate claimed and the verifier took, unproved: the
    /// built-in scheduler's procedures at their forms' types. The word is
    /// verified relative to these (the design note's §7: trusted).
    pub assumed: Vec<String>,
    pub stopped: Option<String>,
    /// Of `open`, those beyond types, as formulas for a prover outside
    /// (`crate::smt`): each one's index in `open`, where it is owed, and
    /// its VC.
    pub vcs: Vec<(usize, String, Formula<Term>)>,
    /// The values a global's call made, which the VCs after it assume to be
    /// what its type and `ensures` say: each one's term, the callee's
    /// name, and its arguments' terms (`crate::verifying`'s replay, §8 of
    /// `docs/research/specs-and-counterexamples.md`).
    pub calls: Vec<(Term, String, Vec<Term>)>,
    /// The cell each of `open` and `failed` is said of, by position, if
    /// one is (for `Cert::sources`).
    pub open_at: Vec<Option<usize>>,
    pub failed_at: Vec<Option<usize>>,
    /// The pairs `cons` made that nothing may write (of frozen data): each
    /// one's term, and its parts' (`crate::smt`'s datatypes).
    pub conses: Vec<(Term, Term, Term)>,
    /// The terms of values of finite lists, never written, each with its
    /// sort (`note_finite`).
    pub finite: Vec<(Term, crate::smt_theory::Sort)>,
    /// The word's effect as its cells do it, masked as the checkers mask,
    /// which the latent effect claimed must hold (if one is claimed).
    pub effect: Option<Effect>,
    /// The program's globals the word's cells name (`globals_named`), read
    /// off the cells alone, whatever the verifier made of them.
    pub named: Vec<Sym>,
}

impl Outcome {
    pub fn verified(&self) -> bool {
        self.failed.is_empty() && self.open.is_empty() && self.stopped.is_none()
    }
}

/// A value on the stack: its term, its type if known, and the type it was
/// made with, which a narrowing does not change and a join falls back to.
#[derive(Clone, Debug, PartialEq)]
struct V {
    term: Term,
    ty: Option<TyId>,
    made: Option<TyId>,
}

impl V {
    fn new(term: Term, ty: Option<TyId>) -> V {
        V { term, ty, made: ty }
    }
}

/// The state at a cell boundary: the data stack above the frame pointer,
/// slot 0 first.
#[derive(Clone, Debug)]
struct State {
    stack: Vec<V>,
    /// Closures made with a placeholder for a free value (a `letrec`'s, `#f`
    /// for a sibling not made yet): each closure's term, the free value,
    /// the type it must be given (by `field!`) before the closure is used,
    /// and the modules it must be shown to be (`free_claims`).
    pending: Vec<(Term, usize, TyId, Vec<(usize, crate::ast::DVar)>)>,
    /// What is known of sizes here, as the checkers keep it
    /// (`crate::sizes::SizeFact`: `lin = 0` or `lin ≥ 0`): learned from the
    /// tests the ways here passed.
    facts: Vec<crate::sizes::SizeFact>,
    /// Blobrefs to a flat sum, each with the variant the tests the ways
    /// here passed found its tag to name.
    variants: Vec<(Term, Sym)>,
    /// What else is known here, of the terms: the word's `requires`, each
    /// branch's condition, each call's `ensures` (§8 of the note).
    props: Vec<Formula<Term>>,
    /// Paths a test narrowed (`(car x)`, a product's field, from a value):
    /// each one's term and type, until a step's effect may write a region
    /// it reads through (`Checker::path_killed`), as the checkers keep
    /// them.
    paths: Vec<(Term, TyId)>,
    /// The writes that what is read here may follow.
    log: Log,
    /// What fields hold, of those just written: each one's term
    /// (`Verifier::held`), and the value's.
    known: Vec<(Term, Term)>,
}

/// The steps before here that may have written something open, in order,
/// each its effect and its number, one no other step has: a field of
/// mutable data, read, is the same value until a step that may write its
/// region (`Checker::path_killed`), so its term says which was the last.
type Log = Vec<(Effect, i64)>;

/// Data's field, whatever it holds: its routine (`field`, `car`, …), of
/// what, and the data's region.
type Place = (&'static str, Vec<Term>, crate::ast::Region);

/// One instruction: where its cell is, its routine's name (or `None`, a
/// word run as a cell), and its operands.
struct Ins {
    at: usize,
    name: Option<&'static str>,
    ops: Vec<Value>,
}

/// The integer `t` is, if it is literals' sum, difference or product: the
/// value a literal written past a fixnum's range (`Checker::big_literal`),
/// or a negative one, is compiled to compute.
fn constant(t: &Term) -> Option<i128> {
    match t {
        Term::Lit(k) if k.is_fixnum() => Some(k.as_fixnum() as i128),
        Term::App(f @ ("+" | "-" | "*"), xs) if xs.len() == 2 => {
            let (a, b) = (constant(&xs[0])?, constant(&xs[1])?);
            match *f {
                "+" => a.checked_add(b),
                "-" => a.checked_sub(b),
                _ => a.checked_mul(b),
            }
        }
        _ => None,
    }
}

/// `t` as an integer of the logic: arithmetic taken apart, any other term
/// an atom.
pub(crate) fn expr_of(t: &Term) -> Expr<Term> {
    match t {
        Term::Lit(k) if k.is_fixnum() => Expr::Lit(k.as_fixnum()),
        Term::App(f @ ("+" | "-" | "*"), xs) if xs.len() == 2 => {
            let (a, b) = (Box::new(expr_of(&xs[0])), Box::new(expr_of(&xs[1])));
            match *f {
                "+" => Expr::Add(a, b),
                "-" => Expr::Sub(a, b),
                _ => Expr::Mul(a, b),
            }
        }
        _ => Expr::Atom(t.clone()),
    }
}

/// `t`, a boolean, as a proposition: an integer test the relation it
/// tested, a test of `#f` its denial, any other term an atom.
fn prop_of(t: &Term) -> Formula<Term> {
    use crate::ast::Rel;
    match t {
        Term::Lit(v) if v.is_false() => Formula::False,
        Term::Lit(v) if *v == Value::TRUE => Formula::True,
        Term::App(f @ ("<" | "="), xs) if xs.len() == 2 => Formula::Rel(if *f == "<" { Rel::Lt } else { Rel::Eq }, expr_of(&xs[0]), expr_of(&xs[1])),
        Term::App("eq", xs) if xs.len() == 2 && matches!(xs[1], Term::Lit(f) if f.is_false()) => Formula::Not(Box::new(prop_of(&xs[0]))),
        _ => Formula::Holds(t.clone()),
    }
}

/// The name of global `cell`, if the program has one of that name.
fn global_name(c: &Checker, heap: &Heap, cell: Value) -> Option<Sym> {
    let n = heap.bloblet_slot(cell, GLOBAL_NAME);
    if heap.is_a(n, ObjType::Symbol) { c.interner.get(&heap.symbol_name(n)) } else { None }
}

/// A specification's proposition, of a word or a call: each parameter the
/// term given for it, and the result `r`; `called`, what each logic
/// function's call is a call of (`Verifier::called`).
fn instance(called: &impl Fn(Sym) -> std::rc::Rc<str>, held: &impl Fn(crate::ast::SpecCell, bool) -> Term, f: &Formula<crate::ast::Named>, args: &[Term], r: Option<&Term>) -> Formula<Term> {
    use crate::ast::Named;
    fn term(called: &impl Fn(Sym) -> std::rc::Rc<str>, held: &impl Fn(crate::ast::SpecCell, bool) -> Term, n: &Named, args: &[Term], r: Option<&Term>) -> Term {
        let arg = |i: usize| args.get(i).cloned().unwrap_or(Term::App("unnamed", Vec::new()));
        let t = match n {
            Named::Param(i) => args.get(*i),
            Named::Result => r,
            // What a test proves of its arguments: a term of each, the
            // prover's atom.
            Named::Length(i) => return Term::App("length", vec![arg(*i)]),
            Named::Shape(i, k) => return Term::App("shape", vec![Term::Lit(Value::fixnum(*k as i64)), arg(*i)]),
            Named::Acyclic(i) => return Term::App("acyclic", vec![arg(*i)]),
            Named::Nat(i) => return Term::App("nat", vec![arg(*i)]),
            Named::LengthIs(i, j) => return Term::App("length-is", vec![arg(*i), arg(*j)]),
            Named::Get(cell, old) => return held(*cell, *old),
            // A logic function's call: its arguments' terms (an integer's,
            // arithmetic of the logic).
            Named::Call(g, xs) => {
                let xs = xs.iter().map(|x| term_of(&x.subst(&|n: &Named| Expr::Atom(term(called, held, n, args, r))))).collect();
                return Term::Call(called(*g), xs);
            }
        };
        t.cloned().unwrap_or(Term::App("unnamed", Vec::new()))
    }
    f.subst(&|n| expr_of(&term(called, held, n, args, r)), &|n| prop_of(&term(called, held, n, args, r)))
}

/// An integer of the logic as a term: arithmetic as `expr_of` takes it
/// apart.
fn term_of(e: &Expr<Term>) -> Term {
    let app = |f: &'static str, x: &Expr<Term>, y: &Expr<Term>| Term::App(f, vec![term_of(x), term_of(y)]);
    match e {
        Expr::Atom(t) => t.clone(),
        Expr::Lit(k) => Term::Lit(Value::fixnum(*k)),
        Expr::Add(x, y) => app("+", x, y),
        Expr::Sub(x, y) => app("-", x, y),
        Expr::Mul(x, y) => app("*", x, y),
    }
}

/// A size as an integer of the logic, each size variable an atom
/// (`(size v)`); none for `finite`.
fn size_expr(n: &Size) -> Option<Expr<Term>> {
    let Size::Lin { k, terms } = n else { return None };
    let var = |v: &crate::ast::DVar| Expr::Atom(Term::App("size", vec![Term::Lit(Value::fixnum(v.0 as i64))]));
    Some(terms.iter().fold(Expr::Lit(*k), |e, (v, c)| Expr::Add(Box::new(e), Box::new(Expr::Mul(Box::new(Expr::Lit(*c)), Box::new(var(v)))))))
}

/// A term written as an open VC writes it.
pub fn show_term(t: &Term) -> String {
    match t {
        Term::Slot(i) => format!("(slot {i})"),
        Term::Free(i) => format!("(free {i})"),
        Term::Lit(v) if v.is_false() => "#f".into(),
        Term::Lit(v) if *v == Value::TRUE => "#t".into(),
        Term::Lit(v) => format!("{v:?}"),
        Term::Made(k) => format!("v{k}"),
        Term::App(f, xs) => format!("({f}{})", xs.iter().map(|x| format!(" {}", show_term(x))).collect::<String>()),
        Term::Call(f, xs) => format!("({f}{})", xs.iter().map(|x| format!(" {}", show_term(x))).collect::<String>()),
    }
}

/// Whether the ensures of a callee of latent effect `e` may be assumed
/// after its call: not if it may capture its continuation or jump past
/// it (or might, an effect variable), for then the call may return again,
/// with a value its `return` never saw (§8 of the note, point 4).
fn returns_once(e: &Effect) -> bool {
    use crate::ast::Atom;
    !e.0.iter().any(|a| matches!(a, Atom::Goto(_) | Atom::Comefrom(_) | Atom::Var(_) | Atom::App(_)))
}

/// Whether a certificate's operation note is an instantiation's (of a
/// callee, a value, a `proj`), not a standard operation's.
fn marker(op: &str) -> bool {
    matches!(op, "%call" | "%inst" | "%proj" | "%make" | "%trust" | "%flat" | "%copy")
}

/// Verify `word` against `cert`, one of its certificate's variants.
fn verify_as(c: &mut Checker, heap: &Heap, certs: &Certs, word: Value, cert: &Cert) -> Outcome {
    let mut v = Verifier { c, heap, certs, out: Outcome::default(), made: 0, effect: Effect::pure(), proving: Vec::new(), latent_sizes: Vec::new(), joined: Vec::new(), path_reads: Vec::new(), masking: Vec::new(), contributed: Vec::new(), gen_effects: Vec::new(), frames: Vec::new(), region_closures: Vec::new(), relations: Vec::new(), nats: Vec::new(), places: Vec::new(), stored: Vec::new(), logged: false, paths_from: Vec::new(), claimed: Vec::new(), unpacked: Vec::new(), stable: Vec::new(), witnesses: Vec::new(), made_of: Vec::new(), closures_made: Vec::new(), cell: None, written: 0 };
    v.word(word, cert);
    v.finish()
}

/// Verify `word` against its certificate in `certs`, the modules'
/// datatypes known as they are to the module that defines each.
pub fn verify(c: &mut Checker, heap: &Heap, certs: &Certs, word: Value) -> Outcome {
    let outer = std::mem::replace(&mut c.datatypes, certs.datatypes.clone());
    let out = verify_known(c, heap, certs, word);
    c.datatypes = outer;
    out
}

fn verify_known(c: &mut Checker, heap: &Heap, certs: &Certs, word: Value) -> Outcome {
    let mut v = Verifier { c, heap, certs, out: Outcome::default(), made: 0, effect: Effect::pure(), proving: Vec::new(), latent_sizes: Vec::new(), joined: Vec::new(), path_reads: Vec::new(), masking: Vec::new(), contributed: Vec::new(), gen_effects: Vec::new(), frames: Vec::new(), region_closures: Vec::new(), relations: Vec::new(), nats: Vec::new(), places: Vec::new(), stored: Vec::new(), logged: false, paths_from: Vec::new(), claimed: Vec::new(), unpacked: Vec::new(), stable: Vec::new(), witnesses: Vec::new(), made_of: Vec::new(), closures_made: Vec::new(), cell: None, written: 0 };
    match certs.words.get(&word.raw()) {
        // At each signature: the first that does not verify, else the
        // last, with what all of them discharged.
        Some(cert) if !cert.variants.is_empty() => {
            drop(v);
            let mut discharged = 0;
            let mut last = Outcome::default();
            for var in &cert.variants {
                let o = verify_as(c, heap, certs, word, var);
                discharged += o.discharged;
                if !o.verified() {
                    return o;
                }
                last = o;
            }
            last.discharged = discharged;
            return last;
        }
        Some(cert) => v.word(word, cert),
        None => v.out.stopped = Some("no certificate".into()),
    }
    v.finish()
}

impl Verifier<'_> {
    /// The outcome, once the word is walked.
    fn finish(mut self) -> Outcome {
        self.place();
        self.out
    }
}

/// A masked expression's cells, from `start` to `end` (`Cert::masks`): the
/// stack's height where they start, and the regions seen from outside them,
/// in the types of what they read that was made before them (a slot below
/// that height, a free value, a global), and in their result's (the value
/// they leave, or the word's, where they return). Not `valid` if they
/// could be entered other than at their start, left other than at their
/// end, by a `return` or by the loop back to the word's start, or reach
/// below where they start (a `slot!` there, the stack lower): then nothing
/// is masked by them.
struct Masking {
    start: usize,
    end: usize,
    base: Option<usize>,
    visible: fixpt_hash::HashSet<crate::ast::Region>,
    in_result: fixpt_hash::HashSet<crate::ast::Region>,
    valid: bool,
}

struct Verifier<'a> {
    c: &'a mut Checker,
    /// The cell being verified, if one is: what is said is said of it.
    cell: Option<usize>,
    /// Which of the program's writes of its globals what follows may
    /// follow: one more at each write here, and at each call that may
    /// return again, after a write that comes after it.
    written: usize,
    heap: &'a Heap,
    certs: &'a Certs,
    out: Outcome,
    made: u32,
    effect: Effect,
    /// The values a call made that prove something (a predicate's result,
    /// `(bool (then …) (else …))`): its term, what holds where it is true and
    /// where false, and the call's arguments' terms, by position. Its
    /// `ensures`, assumed where a branch tests it (`narrow`).
    proving: Vec<(Term, Vec<crate::ast::Prop>, Vec<crate::ast::Prop>, Vec<Term>)>,
    /// Of those, the size facts its relations are, where true and where
    /// false, of its arguments' sizes at the call.
    latent_sizes: Vec<(Term, Vec<crate::sizes::SizeFact>, Vec<crate::sizes::SizeFact>)>,
    /// The values made where ways join (at an assertion): each one's term,
    /// and each way's state and value there, for what a branch on it
    /// learns (`and`'s and `or`'s, as the checkers' rules have it).
    joined: Vec<(Term, Vec<(State, Term)>)>,
    /// The paths read (`(car x)`, …, from a value), each one's term, the
    /// regions it reads through, and the type it was read at.
    path_reads: Vec<(Term, Vec<crate::ast::Region>, TyId)>,
    /// The values that are a module binding's, or a path's from one, whose
    /// abstract types the checkers name by the path (`mid.a..t`): each
    /// one's term, the binding's anchor, and the members from it. A
    /// binding a global's (`Certs::path_roots`) or a parameter's
    /// (`Verifier::word`), and a member read from one (`open_path`).
    paths_from: Vec<(Term, crate::ast::DVar, Vec<Sym>)>,
    /// The abstract types a parameter's or a free value's module type
    /// binds, each the value whose module it names: that value, if one of
    /// them binds it and no global's type does (`Certs::binder_owners`),
    /// else `None`.
    claimed: Vec<(crate::ast::DVar, Option<Term>)>,
    /// A module's abstract type, bound by its type, as a member read from
    /// a value not certified to be the module it names has it: a variable
    /// made fresh for the value's term and the bound one, so two modules
    /// of one type are of two (`Verifier::unpack`). Of a term not known
    /// to be one value wherever read, fresh at each read.
    unpacked: Vec<(Term, crate::ast::DVar, crate::ast::DVar)>,
    /// The fields read whose terms are one value wherever read: of a
    /// module, a product or a frozen bloblet, itself such a value.
    stable: Vec<Term>,
    /// The modules made here, each abstract type its type binds that its
    /// values were checked at as it is, packed at no other witness: a
    /// member read from it is at that very type (`unpack`). One packed at
    /// another witness claims the type (`claimed`), alone.
    witnesses: Vec<(Term, crate::ast::DVar)>,
    /// The frozen data made here (`%make-frozen`), each with its values'
    /// terms: a field read from one is that value (`canonical`).
    made_of: Vec<(Term, Vec<Term>)>,
    /// The closures made here, each with its word and the values it was
    /// made over: what a prompt's thunk can reach (`prompt_delimits`).
    closures_made: Vec<(Term, Value, Vec<V>)>,
    /// The masked expressions' cells (`Cert::masks`), as the walk finds
    /// what each is given and gives.
    masking: Vec<Masking>,
    /// What each step did: the cells it took, the first and the last, and
    /// its effect.
    contributed: Vec<(usize, usize, Effect)>,
    /// The effect so far where each `plambda` body being verified started:
    /// the body's own is what is added since, which must be none.
    gen_effects: Vec<Effect>,
    /// The regions open, innermost last: each one's variable, form, and the
    /// effect so far where it opened (what is added since is its own).
    frames: Vec<(crate::ast::DVar, crate::ast::RegionForm, Effect)>,
    /// The closures `%region-closure` made (an `rlambda`'s): a `plambda`
    /// body that makes one may allocate, and be generalized still
    /// (`Checker::generalizable`).
    region_closures: Vec<Term>,
    /// The integer tests made (`int-eq`, `int-less`): each one's flag's
    /// term, and the sizes it compared (`(= a b)`, `(< a b)`), for what a
    /// branch on it then knows.
    relations: Vec<(Term, crate::ast::Rel, Size, Size)>,
    /// The terms known to be naturals, from their types, with their sizes:
    /// no less than 0, and their size, wherever they are.
    nats: Vec<(Term, Size)>,
    /// The mutable fields of an `int` or a `bool` read, written or named by
    /// a specification here, each with its type: what ways that join may
    /// differ on (`agree`).
    places: Vec<(Place, TyId)>,
    /// What the step being taken wrote: each field, and its new value.
    stored: Vec<(Place, Term, TyId)>,
    /// Whether the step being taken put itself in the log (a call's, whose
    /// `ensures` is of what is so after it).
    logged: bool,
}

impl Verifier<'_> {
    /// What was said since the last cell, said of it.
    fn place(&mut self) {
        let o = &mut self.out;
        o.open_at.resize(o.open.len(), self.cell);
        o.failed_at.resize(o.failed.len(), self.cell);
    }

    /// What each value of type `ty` satisfies, of what it is made of
    /// (`Checker::invariant_of`).
    fn invariant_of(&self, ty: Option<TyId>) -> Option<std::rc::Rc<crate::ast::Spec>> {
        match self.c.arena.get(self.c.arena.resolve(ty?)) {
            Ty::Named { which, .. } => self.c.invariant_of(*which),
            _ => None,
        }
    }

    /// The invariant of variant `tag` of generative datatype `t`, if it has
    /// one (`TODO.md` §362), with its members' types.
    fn variant_invariant(&mut self, t: TyId, tag: Sym) -> Option<(std::rc::Rc<crate::ast::Spec>, Vec<TyId>)> {
        let Ty::Named { which, .. } = *self.c.arena.get(self.c.arena.resolve(t)) else { return None };
        let spec = self.c.generatives[which as usize].invariants.iter().find(|(l, _)| *l == tag)?.1.clone();
        let view = self.c.datatype_view(t)?;
        let Ty::Sum(arms, _) = self.c.arena.get(self.c.arena.resolve(view)) else { return None };
        let of = arms.iter().find(|(l, _)| *l == tag)?.1;
        let Ty::Product(fields, _) = self.c.arena.get(self.c.arena.resolve(of)) else { return None };
        Some((spec, fields.iter().map(|(_, t)| *t).collect()))
    }

    /// What is known of `o`'s members, read of it as `term`, once its tag is
    /// known: its variant's invariant, as its constructor alone made it,
    /// which owed that (`invariant_owed`).
    fn invariant_known(&mut self, s: &mut State, o: &V, term: &Term) {
        let (Some(t), Some(ty)) = (o.made, o.ty) else { return };
        let view = self.c.datatype_view(ty).unwrap_or(ty);
        let Ty::Sum(arms, _) = self.c.arena.get(self.c.arena.resolve(view)) else { return };
        let &[(tag, _)] = &arms[..] else { return };
        let Some((spec, members)) = self.variant_invariant(t, tag) else { return };
        let field = |i: usize| Term::App("field", vec![Term::Lit(Value::fixnum(i as i64 + 2)), term.clone()]);
        let args: Vec<V> = members.iter().enumerate().map(|(i, t)| V::new(field(i), Some(*t))).collect();
        for v in &args {
            self.note_finite(v);
            self.note_nat(v);
        }
        let now = s.clone();
        let p = self.instance(&spec.requires, &args, None, &now, &now);
        if !s.props.contains(&p) {
            s.props.push(p);
        }
    }

    /// A VC: a value of generative datatype `t` made of `tag` and `value`,
    /// a product, satisfies that variant's invariant, if it has one.
    fn invariant_owed(&mut self, s: &State, t: TyId, tag: Sym, value: &V, at: &str) {
        let Some((spec, members)) = self.variant_invariant(t, tag) else { return };
        let made = self.made_of.iter().find(|(m, _)| *m == value.term).map(|(_, vs)| vs.clone());
        let field = |i: usize| Term::App("field", vec![Term::Lit(Value::fixnum(i as i64 + 2)), value.term.clone()]);
        let args: Vec<V> = members.iter().enumerate().map(|(i, t)| V::new(made.as_ref().and_then(|vs| vs.get(i).cloned()).unwrap_or_else(|| field(i)), Some(*t))).collect();
        let p = self.instance(&spec.requires, &args, None, s, s);
        self.prove(s, &p, &format!("{at}: the invariant of {}", self.show(t)));
    }

    /// A specification's proposition (`instance`): of arguments `args`, each
    /// a term and its type, and result `r`; a cell's `(get c)` what it holds
    /// at `now`, and what is `old`, at `old`.
    fn instance(&mut self, f: &Formula<crate::ast::Named>, args: &[V], r: Option<&Term>, old: &State, now: &State) -> Formula<Term> {
        let mut held = Vec::new();
        for (cell, before) in crate::specs::gets(f) {
            let s = if before { old } else { now };
            let term = match self.spec_cell(cell, args) {
                Some((c, t, region)) => {
                    let term = self.held(s, ("field", vec![Term::Lit(Value::fixnum(2)), c], region), Some(t));
                    self.note_nat(&V::new(term.clone(), Some(t)));
                    term
                }
                None => self.fresh(),
            };
            held.push((cell, before, term));
        }
        let terms: Vec<Term> = args.iter().map(|a| a.term.clone()).collect();
        let at = |c, b| held.iter().find(|(d, o, _)| (*d, *o) == (c, b)).map(|(_, _, t)| t.clone()).expect("found by `gets`");
        instance(&|g| self.called(g), &at, f, &terms, r)
    }

    /// The `ref` a specification names, with what it holds and its region:
    /// an argument, or a global the program defines once.
    fn spec_cell(&self, cell: crate::ast::SpecCell, args: &[V]) -> Option<(Term, TyId, crate::ast::Region)> {
        let v = match cell {
            crate::ast::SpecCell::Param(i) => args.get(i)?.clone(),
            crate::ast::SpecCell::Global(g) => {
                if self.certs.redefined.contains(&g) {
                    return None;
                }
                let mut named = self.certs.globals.iter().filter(|(raw, _)| global_name(self.c, self.heap, Value::from_raw(**raw)) == Some(g));
                let ((raw, t), None) = (named.next()?, named.next()) else { return None };
                V::new(self.global_term(Value::from_raw(*raw)), Some(*t))
            }
        };
        match self.ty_of(&v) {
            Some(Ty::Ref(t, r)) => Some((v.term, t, r)),
            _ => None,
        }
    }

    /// What field `at` holds in `s`: the value just written, if it is known;
    /// else a term, of frozen data the same wherever it is read, of mutable
    /// the same until a step that may write its region. The two never one:
    /// data read as mutable may be frozen after a write.
    fn held(&mut self, s: &State, at: Place, ty: Option<TyId>) -> Term {
        self.note_place(&at, ty);
        let term = self.held_term(&s.log, &at);
        s.known.iter().find(|(t, _)| *t == term).map_or(term, |(_, v)| v.clone())
    }

    /// Field `at`, of type `ty`, noted: what it holds is told where ways join
    /// (`agree`).
    fn note_place(&mut self, at: &Place, ty: Option<TyId>) {
        if !at.2.is_frozen()
            && let Some(t) = ty.filter(|t| self.c.is_int(*t) || self.c.is_bool(*t))
            && !self.places.iter().any(|(p, _)| p == at)
        {
            self.places.push((at.clone(), t));
        }
    }

    fn held_term(&self, log: &Log, (f, of, region): &Place) -> Term {
        let mut parts = of.clone();
        if !region.is_frozen() {
            let last = log.iter().rev().find(|(e, _)| self.c.path_killed(std::slice::from_ref(region), e));
            parts.push(Term::Lit(Value::fixnum(last.map_or(0, |(_, k)| *k))));
        }
        Term::App(f, parts)
    }

    /// The state after a step of effect `eff`: what it may have written, no
    /// longer known.
    fn wrote(&mut self, s: &mut State, eff: &Effect) {
        use crate::ast::Atom;
        let writes = |a: &Atom| !matches!(a, Atom::Read(_) | Atom::Alloc(_));
        if eff.0.iter().any(writes) {
            self.made += 1;
            s.log.push((Effect(eff.0.iter().copied().filter(writes).collect()), self.made as i64));
        }
    }

    /// Of ways that join having written differently, their logs made one:
    /// what they share, then one step of all the rest's effects. Each way
    /// is told what each field then holds, there: what it held on that way.
    /// Whether any differed.
    fn agree(&mut self, ways: &mut [State]) -> bool {
        let first = ways[0].log.clone();
        if ways.iter().all(|w| w.log == first) {
            return false;
        }
        let shared = (0..first.len()).take_while(|i| ways.iter().all(|w| w.log.get(*i) == Some(&first[*i]))).count();
        let rest = ways.iter().flat_map(|w| w.log[shared..].iter()).fold(Effect::pure(), |e, (f, _)| e.union(f));
        self.made += 1;
        let mut log = first[..shared].to_vec();
        log.push((rest, self.made as i64));
        for (place, t) in self.places.clone() {
            let now = self.held_term(&log, &place);
            let on: Vec<Term> = ways.iter().map(|w| self.held_term(&w.log, &place)).collect();
            // Nothing known of it on any way: nothing to say.
            let told = |(w, t): (&State, &Term)| w.known.iter().any(|(k, _)| k == t) || w.props.iter().any(|p| p.mentions(&|a| a == t));
            if on.iter().all(|t| *t == now) || !ways.iter().zip(&on).any(told) {
                continue;
            }
            for (w, term) in ways.iter_mut().zip(on) {
                let value = w.known.iter().find(|(k, _)| *k == term).map_or(term, |(_, v)| v.clone());
                w.props.extend(self.same(&now, &value, t));
            }
        }
        for w in ways {
            w.log = log.clone();
        }
        true
    }

    /// That `fresh` is `value`, both of type `t`, an integer's or a
    /// boolean's: else nothing the prover reads.
    fn same(&self, fresh: &Term, value: &Term, t: TyId) -> Vec<Formula<Term>> {
        if self.c.is_int(t) {
            return vec![Formula::Rel(crate::ast::Rel::Eq, Expr::Atom(fresh.clone()), expr_of(value))];
        }
        if self.c.is_bool(t) {
            let (h, p) = (Formula::Holds(fresh.clone()), prop_of(value));
            return vec![Formula::Implies(Box::new(h.clone()), Box::new(p.clone())), Formula::Implies(Box::new(p), Box::new(h))];
        }
        Vec::new()
    }

    /// What logic function `g`'s calls are calls of, here: `g`; or, if the
    /// program defines `g` again, that and which of its globals' writes
    /// this follows, as another definition is another function. (No
    /// definition is the solver's of such a name: `Theory::of`.)
    fn called(&self, g: Sym) -> std::rc::Rc<str> {
        match self.certs.redefined.contains(&g) {
            true => format!("{} as of {}", self.c.name(g), self.written).into(),
            false => self.c.name(g).into(),
        }
    }

    /// Global `cell`, as read here: one value wherever it is read, unless
    /// the program writes it more than once; then, one until the next write
    /// this may follow.
    fn global_term(&self, cell: Value) -> Term {
        let mut parts = vec![Term::Lit(cell)];
        if self.certs.rewritten.contains(&cell.raw()) {
            parts.push(Term::Lit(Value::fixnum(self.written as i64)));
        }
        Term::App("global", parts)
    }

    fn fresh(&mut self) -> Term {
        self.made += 1;
        Term::Made(self.made)
    }

    fn show(&self, t: TyId) -> String {
        self.c.show_ty(t)
    }

    /// A VC: `v` is of type `t`. A literal is looked at; anything else is
    /// within `t` by subtyping.
    fn holds(&mut self, v: &V, t: TyId, what: &str) {
        match self.fits(v, t) {
            Some(true) => self.out.discharged += 1,
            Some(false) => {
                let msg = format!("{what}: {} is not within {}", self.show(v.ty.expect("known")), self.show(t));
                self.out.failed.push(msg);
            }
            None => self.out.open.push(format!("{what}: (: {:?} {})", v.term, self.show(t))),
        }
    }

    /// Whether `v` is of type `t`: a literal looked at, anything else by
    /// subtyping; none if `v`'s type is not known.
    fn fits(&mut self, v: &V, t: TyId) -> Option<bool> {
        // A generative datatype's value, narrowed to some of its variants by
        // a test of its tag, is of the datatype still.
        if let (Some(made), true) = (v.made, v.made != v.ty)
            && self.c.datatype_view(made).is_some()
            && self.fits(&V::new(v.term.clone(), Some(made)), t) == Some(true)
        {
            return Some(true);
        }
        if let Term::Lit(x) = v.term
            && self.inhabits(x, t)
        {
            return Some(true);
        }
        // An integer known here, of a fixed-width type: in its range, as a
        // literal checked against one is (`Checker::literal_in_range`).
        if let (Some((lo, hi)), Some(k)) = (self.c.fixed_expected(t), constant(&v.term))
            && (lo..=hi).contains(&k)
        {
            return Some(true);
        }
        // A `poly`'s value, made of a value checked against its body with
        // its binders held abstract (no `plambda`): of the body's type.
        let is_poly = |me: &Self, t: Option<TyId>| t.is_some_and(|t| matches!(me.c.arena.get(me.c.arena.resolve(t)), Ty::Poly { .. }));
        let t = match self.c.arena.get(self.c.arena.resolve(t)).clone() {
            Ty::Poly { body, .. } if !is_poly(self, v.ty) => body,
            _ => t,
        };
        let (mut s, mut t) = (v.ty?, t);
        // A process's body, given the scheduler (`spawn`'s): what it does
        // to its own place is its own, the rest within the process type's
        // effect (`Checker::process_effect`), its type the one the process
        // type stands for.
        if let Ty::Named { which: crate::check::PROCESS_INDEX, args } = self.c.arena.get(self.c.arena.resolve(t)).clone()
            && let Ty::Poly { binders, body } = self.c.arena.get(self.c.arena.resolve(s)).clone()
            && let [(r, crate::ast::Kind::Place)] = binders[..]
            && let Ty::Subr { conv, effect, params, result, spec } = self.c.arena.get(self.c.arena.resolve(body)).clone()
        {
            let effect = self.c.process_effect(crate::ast::Region::Var(r), &effect);
            let body = self.c.arena.ty(Ty::Subr { conv, effect, params, result, spec });
            s = self.c.arena.ty(Ty::Poly { binders, body });
            t = self.c.unfold(crate::check::PROCESS_INDEX, &args);
        }
        // A dependent module type (`Ty::MemberSel`): each member's type a
        // later one names the value's own member's there, as the checkers
        // compare (`Checker::members_closed`).
        if let Some((s2, t2)) = self.members_given(s, t) {
            (s, t) = (s2, t2);
        }
        // Two `poly`s over binders of the same kinds (a value checked
        // against the `poly` it is stored as): their bodies compared, the
        // second's binders renamed to the first's, as the checker checks a
        // `plambda` against its signature.
        loop {
            match (self.c.arena.get(self.c.arena.resolve(s)).clone(), self.c.arena.get(self.c.arena.resolve(t)).clone()) {
                (Ty::Poly { binders: a, body: x }, Ty::Poly { binders: b, body: y })
                    if a.len() == b.len() && a.iter().zip(&b).all(|((v, j), (w, k))| j == k && self.c.arena.show_of(*v) == self.c.arena.show_of(*w)) =>
                {
                    (s, t) = (x, self.c.renamed(y, &b, &a));
                }
                _ => break,
            }
        }
        if self.c.subtype(s, t) {
            return Some(true);
        }
        // A `poly`'s value where no `poly` is wanted (`nil` where a list of
        // data is): of the type the checker instantiates it at there
        // (`Checker::instantiate_against`, its bounds, distinctness and
        // sizes checked), a value of a `poly` being of each instance.
        if is_poly(self, Some(s)) && !is_poly(self, Some(t))
            && let Ok(i) = self.c.instantiate_against(s, t, fixpt_read::Span::new(fixpt_read::FileId(0), 0, 0))
            && self.c.subtype(i, t)
        {
            return Some(true);
        }
        // A module type with abstract types `s`'s does not have: `s`'s
        // value packed at what it has there (`packed_at_witnesses`).
        Some(self.packed_at_witnesses(s, t).is_some_and(|t2| self.c.subtype(s, t2)))
    }

    /// Module type `t` with each abstract type that module type `s` has
    /// no type of that name for given what `s` has at its places
    /// (`Checker::witnesses_matched`), no longer abstract: what `s`'s value
    /// is of if it is of `t` at those witnesses, as an existential's value
    /// is at any witness. None if none is found. As the checker's
    /// `left_members_types` lets a type wanted say a member left out's
    /// type abstractly (`dependent-moduleof.md`, §4.5).
    /// And so each of its values' module types, packed at what `s`'s value
    /// of that name has (`TODO.md` §345: a module made of a module a call
    /// made, whose hidden type that value's type has manifest).
    fn packed_at_witnesses(&mut self, s: TyId, t: TyId) -> Option<TyId> {
        let Ty::Module { abs, descs, vals } = self.c.arena.get(self.c.arena.resolve(t)).clone() else { return None };
        let Ty::Module { abs: sa, descs: sd, vals: sv } = self.c.arena.get(self.c.arena.resolve(s)).clone() else { return None };
        let mut own = Vec::new();
        for n in sa.iter().map(|(n, _)| *n) {
            own.push(self.c.bare_name(n));
        }
        let mut vars = Vec::new();
        let mut found = HashMap::default();
        for (n, w) in &abs {
            // A type `s` has of that name, manifest: the witness itself.
            if let Some((_, d)) = sd.iter().find(|(m, _)| self.c.bare_name(*m) == self.c.bare_name(*n)) {
                found.insert(*w, *d);
            } else if !own.contains(&self.c.bare_name(*n)) {
                vars.push(*w);
            }
        }
        if !vars.is_empty() {
            self.c.witnesses_matched(s, t, &vars, &mut found);
        }
        let map = self.witness_map(&found);
        let mut nested = false;
        let mut packed_vals = Vec::new();
        for (n, x) in vals {
            let x = if map.is_empty() { x } else { self.c.subst(x, &map) };
            let inner = sv.iter().find(|(m, _)| *m == n).and_then(|(_, y)| self.packed_at_witnesses(*y, x));
            nested |= inner.is_some();
            packed_vals.push((n, inner.unwrap_or(x)));
        }
        if found.is_empty() && !nested {
            return None;
        }
        let abs = abs.into_iter().filter(|(_, w)| !found.contains_key(w)).collect();
        let descs = descs.into_iter().map(|(n, x)| (n, self.c.subst(x, &map))).collect();
        Some(self.c.arena.ty(Ty::Module { abs, descs, vals: packed_vals }))
    }

    /// Each variable `found` gives a witness of, to it, a description of
    /// its kind.
    fn witness_map(&mut self, found: &HashMap<crate::ast::DVar, TyId>) -> HashMap<crate::ast::DVar, crate::ast::D> {
        found.iter().map(|(w, x)| (*w, if self.c.arena.dvar_kind(*w) == crate::ast::Kind::Type { crate::ast::D::Type(*x) } else { crate::ast::D::Fun(*x) })).collect()
    }

    /// Module `layout`'s abstract types no witness is given of (`packs`),
    /// where values `vals` are not within their fields `fields` as they
    /// are: each a witness found where the values have one
    /// (`witnesses_matched`), the type itself where one is the variable.
    /// Sound at any: each value is then checked at its field, the
    /// witnesses in their types' places.
    fn packs_matched(&mut self, vals: &[V], fields: &[TyId], layout: TyId, packs: &mut HashMap<crate::ast::DVar, crate::ast::D>) {
        let Ty::Module { abs, .. } = self.c.arena.get(self.c.arena.resolve(layout)).clone() else { return };
        let missing: Vec<crate::ast::DVar> = abs.iter().map(|(_, w)| *w).filter(|w| !packs.contains_key(w)).collect();
        if missing.is_empty() {
            return;
        }
        let mut fit = true;
        for (v, f) in vals.iter().zip(fields) {
            let f = if packs.is_empty() { *f } else { self.c.subst(*f, packs) };
            fit &= self.fits(v, f) != Some(false);
        }
        if fit {
            return;
        }
        let mut found = HashMap::default();
        for (v, f) in vals.iter().zip(fields) {
            if let Some(vt) = v.ty {
                self.c.witnesses_matched(vt, *f, &missing, &mut found);
            }
        }
        found.retain(|w, x| !matches!(self.c.arena.get(self.c.arena.resolve(*x)), Ty::Var(v) if v == w));
        packs.extend(self.witness_map(&found));
    }

    /// Whether literal `x` is of type `t`, by looking at it: a quote's
    /// constant (TODO §229) down its list's spine in a loop, so that a long
    /// one takes no stack, a pair being of the one pair type of a union
    /// that has one.
    fn inhabits(&mut self, mut x: Value, t: TyId) -> bool {
        let mut t = self.c.arena.resolve(t);
        loop {
            match self.c.arena.get(t).clone() {
                Ty::Pair(a, b, _, nil) => {
                    if nil && x.is_null() {
                        return true;
                    }
                    if !(x.is_pair() && self.inhabits(self.heap.car(x), a)) {
                        return false;
                    }
                    (x, t) = (self.heap.cdr(x), self.c.arena.resolve(b));
                    continue;
                }
                Ty::Union(ms) if x.is_pair() => {
                    let pairs: Vec<TyId> = ms.iter().map(|m| self.c.arena.resolve(*m)).filter(|m| matches!(self.c.arena.get(*m), Ty::Pair(..))).collect();
                    if let [one] = pairs[..]
                        && ms.iter().all(|m| matches!(self.c.arena.get(self.c.arena.resolve(*m)), Ty::Pair(..) | Ty::Base(_) | Ty::Nil | Ty::False | Ty::Nat(_)))
                    {
                        t = one;
                        continue;
                    }
                }
                _ => {}
            }
            return self.inhabits_here(x, t);
        }
    }

    /// Whether literal `x` is of type `t`, its pairs to `inhabits`.
    fn inhabits_here(&mut self, x: Value, t: TyId) -> bool {
        match self.c.arena.get(t).clone() {
            Ty::Nat(Size::Finite) => x.is_fixnum() && x.as_fixnum() >= 0,
            Ty::Nat(s) => x.is_fixnum() && s.as_lit() == Some(x.as_fixnum()),
            Ty::False => x.is_false(),
            Ty::Nil => x.is_null(),
            Ty::Union(ms) => ms.iter().any(|m| self.inhabits(x, *m)),
            Ty::AllOf(ms) => ms.iter().all(|m| self.inhabits(x, *m)),
            Ty::Pair(..) => self.inhabits(x, t),
            _ if t == self.c.int => x.is_fixnum(),
            // `string`, by name: `(stringof const)` is made as one too; and
            // `bytevector`, `(bytevectorof const)`.
            Ty::Base(b) if self.c.arena.base_frozen(b) == Some(crate::check::STRINGOF_INDEX) => self.heap.is_a(x, ObjType::String),
            Ty::Base(b) if self.c.arena.base_frozen(b) == Some(crate::check::BYTEVECTOROF_INDEX) => {
                self.heap.is_a(x, ObjType::Bytevector)
            }
            // A view (`TODO.md` §310): a whole buffer or a slice of one.
            Ty::Base(b) if self.c.arena.base_frozen(b) == Some(crate::check::STROF_INDEX) => self.heap.str_span(x).is_some(),
            Ty::Base(b) if self.c.arena.base_frozen(b) == Some(crate::check::BYTESOF_INDEX) => self.heap.bytes_span(x).is_some(),
            // A scalar by its name: `f64` the flat names is the base type.
            Ty::Base(b) if self.c.interner.name(b) == "f64" => self.heap.is_a(x, ObjType::Flonum),
            // A datum's vector, keyword and `utf8`, by their names: what a
            // quote's constant holds.
            Ty::Base(b) if self.c.interner.name(b) == "vector" => self.heap.is_a(x, ObjType::Vector),
            Ty::Base(b) if self.c.interner.name(b) == "keyword" => self.heap.is_keyword(x),
            // UTF-8 text, `#utf8"…"`: frozen, a whole one or a slice.
            Ty::Base(b) if self.c.interner.name(b) == "utf8" => self.heap.is_utf8(x),
            _ if t == self.c.bool_ => x.is_boolean(),
            _ if t == self.c.char_ => x.is_char(),
            _ if t == self.c.unit => x.is_unit(),
            _ if t == self.c.symbol => self.heap.is_a(x, ObjType::Symbol),
            _ => false,
        }
    }

    /// A literal's type, where one is plain from the value.
    fn lit_type(&mut self, x: Value) -> Option<TyId> {
        if x.is_fixnum() && x.as_fixnum() >= 0 {
            Some(self.c.arena.ty(Ty::Nat(Size::lit(x.as_fixnum()))))
        } else if x.is_fixnum() {
            Some(self.c.int)
        } else if x.is_boolean() {
            Some(self.c.bool_)
        } else if x.is_null() {
            Some(self.c.arena.ty(Ty::Nil))
        } else if x.is_char() {
            Some(self.c.char_)
        } else if x.is_unit() {
            Some(self.c.unit)
        } else if self.heap.is_a(x, ObjType::Symbol) {
            Some(self.c.symbol)
        } else if self.heap.is_utf8(x) {
            self.base_named("utf8")
        } else if self.heap.is_keyword(x) {
            self.base_named("keyword")
        } else if self.heap.is_a(x, ObjType::String) && self.heap.is_interned(x) {
            // A quote's string, which nothing writes: `string`,
            // `(stringof const)`.
            Some(self.c.string)
        } else if self.heap.is_a(x, ObjType::Bytevector) && self.heap.is_interned(x) {
            self.base_named("bytevector")
        } else if (x.is_pair() || self.heap.is_a(x, ObjType::Vector)) && self.heap.is_interned(x) {
            // A quote's list or vector (`TODO.md` §316): interned, so nothing
            // writes it and no cycle runs through it; a `datum` if every
            // part is one's.
            let datum = self.c.standard_datum()?;
            self.inhabits(x, datum).then_some(datum)
        } else if x.is_bloblet() && self.heap.bloblet_kind(x) == fixpt_heap::layout::kind("cellular-closure") {
            // A closure made while compiling (a lifted procedure's): its
            // word's signature, closed over nothing.
            let w = self.heap.bloblet_slot(x, CLOSURE_WORD);
            let cert = self.certs.words.get(&w.raw())?.clone();
            self.subr_of(&cert)
        } else {
            None
        }
    }

    /// The base type named `name` (`Checker::base`), whatever a program
    /// binds the name to.
    fn base_named(&mut self, name: &str) -> Option<TyId> {
        let sym = self.c.interner.intern(name);
        self.c.base.get(&sym).copied()
    }

    /// The procedure type a word's signature gives a closure over it: a
    /// conversion's, the type it is bound at.
    fn subr_of(&mut self, cert: &Cert) -> Option<TyId> {
        if let Some(t) = cert.conversion {
            return Some(t);
        }
        // An `allof`'s lambda's: each member's, together.
        if !cert.variants.is_empty() {
            let ms = cert.variants.iter().map(|v| self.subr_of(v)).collect::<Option<Vec<_>>>()?;
            return Some(self.c.arena.ty(Ty::AllOf(ms)));
        }
        let (result, effect) = (cert.result?, cert.effect.clone()?);
        let conv = self.c.conv_default;
        let subr = self.c.arena.ty(Ty::Subr { conv, effect, params: cert.params.clone(), result, spec: cert.spec.clone() });
        // Under each level's binders, the innermost first.
        let mut t = subr;
        for level in cert.poly.iter().rev() {
            t = self.c.arena.ty(Ty::Poly { binders: level.clone(), body: t });
        }
        Some(t)
    }

    fn decode(&mut self, word: Value) -> Vec<Ins> {
        cells_of(self.heap, word)
    }

    fn word(&mut self, word: Value, cert: &Cert) {
        let code = self.decode(word);
        if self.conversion(&code, cert) {
            return;
        }
        // A dependent procedure's (`(select $k t)`, the abstract type `t` of
        // parameter `k`, a module): seen from inside, each such type is that
        // module's own abstract type, as its body was checked.
        // (Through each parameter as bound inside: a module parameter's
        // abstract types named for it, `o..t`, as the body was checked.)
        let bound: Vec<TyId> = cert.params.iter().enumerate().map(|(i, p)| cert.inside.get(i).and_then(|o| o.as_ref()).map_or(*p, |(t, _)| *t)).collect();
        let given = self.selects(&bound);
        // The signature as written, before its selects are filled in: what
        // an opened variable must not be in.
        let written: Vec<TyId> = cert.params.iter().chain(&cert.frees).chain(cert.result.iter()).copied().collect();
        let mut cert = cert.clone();
        for p in &mut cert.params {
            *p = self.c.instantiate_params(*p, &given);
        }
        cert.result = cert.result.map(|r| self.c.instantiate_params(r, &given));
        let cert = &cert;
        // Each parameter opened as the body binds it: within its declared
        // type, the variables opened fresh.
        let mut slot_types = cert.params.clone();
        for (i, opened) in cert.inside.iter().enumerate() {
            let Some((inner, vars)) = opened else { continue };
            let declared = cert.params[i];
            let inner = self.c.instantiate_params(*inner, &given);
            if vars.iter().any(|v| written.iter().any(|t| self.c.mentions_var(*t, *v))) {
                self.out.failed.push(format!("parameter {i} opened at a variable not fresh"));
                return;
            }
            if !self.c.subtype(inner, declared) {
                let msg = format!("parameter {i} opened as {}, not within {}", self.show(inner), self.show(declared));
                self.out.failed.push(msg);
                return;
            }
            slot_types[i] = inner;
        }
        // Each module parameter whose binding names its paths' types: a
        // path from it is of those types, if they are in no type of the
        // signature nor of a global, and so never leave this call of the
        // word (`TODO.md` §307).
        for (i, t) in bound.iter().enumerate() {
            let Some(anchor) = own_anchor(self.c, *t) else { continue };
            let vars: Vec<crate::ast::DVar> = self.certs.path_vars.iter().filter(|((x, ..), _)| *x == anchor).map(|(_, v)| *v).collect();
            let outside = written.iter().chain(self.certs.globals.values()).copied().collect::<Vec<TyId>>();
            if !vars.iter().any(|v| outside.iter().any(|t| self.c.mentions_var(*t, *v))) {
                self.paths_from.push((Term::Slot(i), anchor, Vec::new()));
            }
        }
        // The modules this word is given whose abstract types it names
        // (TAL's unpack, `docs/research/typed-cellular-code.md`, §10): a
        // parameter opened at entry (`Cert::inside`), each variable opened
        // fresh, its own; a free value that the word's signature says is the
        // module of a type it binds (`free_claims`), which whoever makes a
        // closure of the word must show (`"closure"`). A member read from
        // any other is opened as it is read (`unpack`).
        for (i, opened) in cert.inside.iter().enumerate() {
            let Some((_, vars)) = opened else { continue };
            let Ty::Module { abs, .. } = self.c.arena.get(self.c.arena.resolve(slot_types[i])).clone() else { continue };
            for (_, w) in abs.into_iter().filter(|(_, w)| vars.contains(w)) {
                self.claim(w, Term::Slot(i));
            }
        }
        for (j, w) in self.free_claims(cert) {
            self.claim(w, Term::Free(j));
        }
        // A dependent procedure's module parameter, whose abstract type
        // another type of the signature selects (`(select $k t)`): its own,
        // which each caller gives as the argument's module has it.
        let mut sels = Vec::new();
        let mut seen = crate::ast::TySet::default();
        for t in &written {
            self.c.param_sels(*t, &mut seen, &mut sels);
        }
        for (k, path, a) in sels {
            if let (true, Some(t)) = (path.is_empty(), given.get(&(k, Vec::new(), a)))
                && let Ty::Var(w) = self.c.arena.get(self.c.arena.resolve(*t)).clone()
                && matches!(slot_types.get(k).map(|x| self.c.arena.get(self.c.arena.resolve(*x)).clone()), Some(Ty::Module { abs, .. }) if abs.iter().any(|(_, x)| *x == w))
            {
                self.claim(w, Term::Slot(k));
            }
        }
        let entry = State {
            stack: slot_types.iter().enumerate().map(|(i, t)| V::new(Term::Slot(i), Some(*t))).collect(),
            pending: Vec::new(),
            facts: Vec::new(),
            variants: Vec::new(),
            props: Vec::new(),
            paths: Vec::new(),
            log: Vec::new(),
            known: Vec::new(),
        };
        let mut entry = entry;
        for v in entry.stack.clone() {
            self.note_finite(&v);
        }
        if let Some(spec) = &cert.spec {
            let p = self.instance(&spec.requires, &entry.stack.clone(), None, &entry, &entry);
            entry.props.push(p);
        }
        for v in entry.stack.clone() {
            self.note_nat(&v);
            // One of a type with an invariant satisfies it: it was sealed,
            // by the seal alone, which requires it (`TODO.md` §362). So an
            // unseal's own `ensures` holds.
            if let Some(spec) = self.invariant_of(v.ty) {
                let p = self.instance(&spec.requires, &[v], None, &entry, &entry);
                entry.props.push(p);
            }
        }
        self.masking = cert.masks.iter().map(|(start, end)| Masking { start: *start, end: *end, base: None, visible: Default::default(), in_result: Default::default(), valid: true }).collect();
        for ins in code.iter().filter(|ins| matches!(ins.name, Some("branch" | "0branch"))) {
            let to = (ins.at as i64 + 2 + ins.ops[0].as_fixnum()) as usize;
            for m in &mut self.masking {
                let inside = m.start <= ins.at && ins.at < m.end;
                if (!inside && m.start < to && to < m.end) || (inside && !(m.start..=m.end).contains(&to) && to != 0) {
                    m.valid = false;
                }
            }
        }
        let notes: HashMap<usize, &Vec<Prop>> = cert.notes.iter().map(|(k, p)| (*k, p)).collect();
        // The states waiting at each later cell, from branches to it.
        let mut waiting: HashMap<usize, Vec<State>> = HashMap::default();
        let mut cur = Some(entry.clone());
        let mut i = 0;
        while i < code.len() {
            let ins = &code[i];
            i += 1;
            self.place();
            self.cell = Some(ins.at);
            // The regions that close here: the way out of their bodies.
            cur = match self.close_regions(cert, ins.at, cur) {
                Ok(c) => c,
                Err(()) => return,
            };
            let mut arriving: Vec<State> = waiting.remove(&ins.at).unwrap_or_default();
            if let Some(s) = cur.take() {
                arriving.push(s);
            }
            if arriving.is_empty() {
                // Reached by no way: the code after an unconditional branch
                // that nothing branches to. Not run, so not verified.
                continue;
            }
            let at = format!("cell {} ({})", ins.at, ins.name.unwrap_or("a word"));
            let differ = self.agree(&mut arriving);
            let mut s = match notes.get(&ins.at) {
                Some(note) => self.assume(&arriving, note, &at),
                None => match self.join(&arriving, &at) {
                    Some(mut s) => {
                        // What each way knew of what it wrote, a case each.
                        if differ {
                            let own = |w: &State| Formula::And(w.props.iter().filter(|p| !s.props.contains(p)).cloned().collect());
                            s.props.push(Formula::Or(arriving.iter().map(own).collect()));
                        }
                        s
                    }
                    None => return,
                },
            };
            let rest = match self.generalize(cert, ins.at, &mut s, &at) {
                Ok(from) => from..usize::MAX,
                Err(()) => return,
            };
            if self.instances(cert, ins.at, rest, &mut s, &at).is_err() || self.opens(cert, ins.at, &mut s, &at).is_err() {
                return;
            }
            // The regions that open here, the outermost first.
            // (Among those of one start and end, the certificate lists the
            // inner first, as their ends are met.)
            let mut opening: Vec<(usize, &(usize, usize, crate::ast::RegionForm, crate::ast::DVar))> =
                cert.regions.iter().enumerate().filter(|(_, (start, ..))| *start == ins.at).collect();
            opening.sort_by_key(|(k, (_, end, ..))| (std::cmp::Reverse(*end), std::cmp::Reverse(*k)));
            for (_, (_, _, form, r)) in opening {
                let before = std::mem::replace(&mut self.effect, Effect::pure());
                self.frames.push((*r, *form, before));
            }
            if let Some(t) = self.no_value(&s) {
                let msg = format!("{at}: `{}` is not known to have a value, and a proof about one would prove anything", self.show(t));
                self.out.open.push(msg);
                return;
            }
            // A value of a sum with no arm left (every tag tested, and none
            // was it): no way reaches here, so nothing here runs.
            if s.stack.iter().any(|v| v.ty.is_some_and(|t| matches!(self.c.arena.get(self.c.arena.resolve(t)), Ty::Sum(arms, _) if arms.is_empty()))) {
                continue;
            }
            let Some(name) = ins.name else {
                self.out.stopped = Some("a word run as a cell".into());
                return;
            };
            self.mask_cell(&code, i - 1, &s, cert, &slot_types);
            let before = std::mem::replace(&mut self.effect, Effect::pure());
            let done = self.idiom(&code[i - 1..], cert, &mut s, &at, &waiting);
            let eff = std::mem::replace(&mut self.effect, before);
            self.effect = self.effect.union(&eff);
            match done {
                Some(Ok(n)) => {
                    self.contribute(ins.at, code[i + n - 2].at, eff.clone(), s.stack.len(), false);
                    self.forget_paths(&mut s, &eff);
                    i += n - 1;
                    cur = Some(s);
                    continue;
                }
                Some(Err(())) => return,
                None => {}
            }
            let before = std::mem::replace(&mut self.effect, Effect::pure());
            let done = self.flat(&code[i - 1..], cert, &mut s, &at, &waiting);
            let eff = std::mem::replace(&mut self.effect, before);
            self.effect = self.effect.union(&eff);
            match done {
                Some(Ok(n)) => {
                    self.contribute(ins.at, code[i + n - 2].at, eff.clone(), s.stack.len(), false);
                    self.forget_paths(&mut s, &eff);
                    i += n - 1;
                    cur = Some(s);
                    continue;
                }
                Some(Err(())) => return,
                None => {}
            }
            // What is known of sizes here, the checker's for what it is
            // asked (subtyping, a tail's size).
            let outer = std::mem::replace(&mut self.c.size_facts, s.facts.clone());
            let before = std::mem::replace(&mut self.effect, Effect::pure());
            self.logged = false;
            let stepped = self.step(name, &ins.ops, &mut s, cert, &at, &entry, ins.at, &mut waiting);
            let done = std::mem::replace(&mut self.effect, before);
            self.effect = self.effect.union(&done);
            self.c.size_facts = outer;
            let exits = matches!(name, "return" | "exit" | "tailcall" | "ttailcall");
            self.contribute(ins.at, ins.at, done.clone(), s.stack.len(), exits);
            match stepped {
                Ok(Some(mut next)) => {
                    self.forget_paths(&mut next, &done);
                    cur = Some(next)
                }
                Ok(None) => {}
                Err(()) => return,
            }
        }
        // Regions whose bodies left by `return` only, closing past the last
        // cell: their effects masked.
        let past = code.last().map_or(0, |ins| ins.at + 1 + ins.ops.len());
        if self.close_regions(cert, past, None).is_err() {
            return;
        }
        if cur.is_some() {
            self.out.failed.push("the last cell falls through".into());
        }
        if let Some(latent) = &cert.effect {
            let effect = self.masked(&code, cert, &slot_types);
            let effect = self.masked_within(effect);
            if !self.c.effect_le(&effect, latent) {
                let msg = format!("effect {} is not within the latent {}", self.c.show_effect(&effect), self.c.show_effect(latent));
                self.out.open.push(msg);
            }
            self.out.effect = Some(effect);
        }
    }

    /// The word's effect, masked as the checkers mask a lambda's body
    /// (`Checker::mask`): an atom kept if its region is seen from outside,
    /// in the type of something the word is given (a parameter, a free
    /// value, a global its cells name) or a global's own; in its result's
    /// type, only allocation and control; otherwise nothing outside can
    /// tell, and it is dropped.
    fn masked(&mut self, code: &[Ins], cert: &Cert, slot_types: &[TyId]) -> Effect {
        let mut seen: Vec<TyId> = slot_types.iter().chain(&cert.frees).copied().collect();
        let mut named = Vec::new();
        self.globals_named(code, &mut fixpt_hash::HashSet::default(), &mut named);
        for g in named {
            if let Some(t) = self.certs.globals.get(&g) {
                seen.push(*t);
            }
            let n = self.heap.bloblet_slot(Value::from_raw(g), GLOBAL_NAME);
            if self.heap.is_a(n, ObjType::Symbol)
                && let Some(g) = self.c.interner.get(&self.heap.symbol_name(n))
            {
                self.out.named.push(g);
            }
        }
        let mut visible = fixpt_hash::HashSet::default();
        for t in seen {
            self.c.regions_in(t, &mut visible);
        }
        let mut in_result = fixpt_hash::HashSet::default();
        if let Some(r) = cert.result {
            self.c.regions_in(r, &mut in_result);
        }
        self.effect.waits_dropped(Effect(self.effect.0.iter().copied().filter(|a| Checker::mask_keeps(*a, &visible, &in_result)).collect()))
    }

    /// The globals `code`'s cells name, and those of the words of the
    /// closures it makes, and theirs: as the checker masks an expression
    /// with the globals it names seen, whichever of its lambdas names them
    /// (`masked`; `TODO.md` §224, where a wait masked away leaves `spin`).
    fn globals_named(&mut self, code: &[Ins], words: &mut fixpt_hash::HashSet<u64>, out: &mut Vec<u64>) {
        for ins in code {
            match ins.name {
                Some("global" | "global!") => out.push(ins.ops[0].raw()),
                Some("closure" | "nclosure") if words.insert(ins.ops[0].raw()) => {
                    let inner = self.decode(ins.ops[0]);
                    self.globals_named(&inner, words, out);
                }
                _ => {}
            }
        }
    }

    /// Whether a prompt of tag `tag`, around `thunk`, delimits the
    /// transfers of control to region `r` that the thunk does, as the
    /// checker's `reaches_only` has it: the thunk a closure made here, and
    /// nothing it can reach naming `r` but the tag, so that each transfer
    /// to `r` it makes is to this prompt (a tag in `r` made inside it has
    /// its own prompt there, or is an error). What it can reach: the values
    /// it is made over; the globals its word reads, and the words' it makes
    /// closures of (`globals_named`), a global the tag was read from apart
    /// if written once, its one value; and the words' literals. Each by its
    /// type, as a value made of them is, a procedure's naming what its
    /// calls do.
    fn prompt_delimits(&mut self, thunk: &V, tag: &V, r: crate::ast::Region) -> bool {
        let Some((_, w, frees)) = self.closures_made.iter().find(|(t, _, _)| *t == thunk.term).cloned() else { return false };
        let names_r = |me: &Self, t: Option<TyId>| {
            t.is_none_or(|t| {
                let mut rs = fixpt_hash::HashSet::default();
                me.c.regions_in(t, &mut rs);
                rs.contains(&r)
            })
        };
        if frees.iter().any(|v| v.term != tag.term && names_r(self, v.ty)) {
            return false;
        }
        let code = self.decode(w);
        let mut words: fixpt_hash::HashSet<u64> = [w.raw()].into_iter().collect();
        let mut globals = Vec::new();
        self.globals_named(&code, &mut words, &mut globals);
        for g in globals {
            let the_tag = tag.term == Term::App("global", vec![Term::Lit(Value::from_raw(g))]) && !self.certs.rewritten.contains(&g);
            if !the_tag && names_r(self, self.certs.globals.get(&g).copied()) {
                return false;
            }
        }
        let mut lits = Vec::new();
        for word in words {
            for ins in self.decode(Value::from_raw(word)) {
                if ins.name == Some("lit") {
                    lits.push(ins.ops[0]);
                }
            }
        }
        lits.into_iter().all(|x| {
            let t = self.lit_type(x);
            t.is_none() || !names_r(self, t)
        })
    }

    /// At the cell `code[k]`, with state `s` there: each masked
    /// expression's cells that start here, what they are given from
    /// outside, by the cells they have (`Masking`); each that ends here,
    /// the value it leaves.
    fn mask_cell(&mut self, code: &[Ins], k: usize, s: &State, cert: &Cert, slot_types: &[TyId]) {
        let at = code[k].at;
        let mut masking = std::mem::take(&mut self.masking);
        for m in masking.iter_mut().filter(|m| m.valid && m.end == at && m.base.is_some()) {
            if let Some(t) = s.stack.last().and_then(|v| v.ty) {
                self.c.regions_in(t, &mut m.in_result);
            }
        }
        for m in masking.iter_mut().filter(|m| m.valid && m.start == at) {
            let base = s.stack.len();
            m.base = Some(base);
            for ins in code[k..].iter().take_while(|ins| ins.at < m.end) {
                let n = ins.ops.first().filter(|o| o.is_fixnum()).map_or(usize::MAX, |o| o.as_fixnum() as usize);
                let given = match ins.name {
                    Some("slot") if n < base => s.stack[n].ty,
                    Some("slot!") if n < base => {
                        m.valid = false;
                        None
                    }
                    Some("free") => cert.frees.get(n).copied(),
                    Some("global" | "global!") => self.certs.globals.get(&ins.ops[0].raw()).copied(),
                    _ => None,
                };
                if let Some(t) = given {
                    self.c.regions_in(t, &mut m.visible);
                }
                // Left by a `return` (or a tail call): the word's result;
                // by the loop back to the start, its parameters, again.
                if matches!(ins.name, Some("return" | "tailcall" | "ttailcall"))
                    && let Some(r) = cert.result
                {
                    self.c.regions_in(r, &mut m.in_result);
                }
                if matches!(ins.name, Some("branch" | "0branch")) && ins.at as i64 + 2 + ins.ops[0].as_fixnum() == 0 {
                    for t in slot_types {
                        self.c.regions_in(*t, &mut m.visible);
                    }
                }
            }
        }
        self.masking = masking;
    }

    /// A step's effect, of the cells from `first` to `last`, the stack
    /// left at `height`: noted, and any masked expression's cells it reaches
    /// below the start of made not valid (unless it left them: `exits`).
    fn contribute(&mut self, first: usize, last: usize, eff: Effect, height: usize, exits: bool) {
        for m in &mut self.masking {
            if m.start <= first && first < m.end && (last >= m.end || (!exits && m.base.is_some_and(|b| height < b))) {
                m.valid = false;
            }
        }
        if !eff.is_pure() {
            self.contributed.push((first, last, eff));
        }
    }

    /// The word's effect `effect` with what masked expressions' cells did
    /// masked: an atom kept if some step that did it is in no valid such
    /// cells whose mask drops it (`Checker::mask_keeps`), or if no step
    /// noted did it.
    fn masked_within(&self, effect: Effect) -> Effect {
        let kept = effect
            .0
            .iter()
            .copied()
            .filter(|a| {
                let mut doing = self.contributed.iter().filter(|(_, _, e)| e.0.contains(a)).peekable();
                doing.peek().is_none()
                    || doing.any(|(first, last, _)| {
                        self.masking.iter().filter(|m| m.valid && m.base.is_some() && m.start <= *first && *last < m.end).all(|m| Checker::mask_keeps(*a, &m.visible, &m.in_result))
                    })
            })
            .collect();
        effect.waits_dropped(Effect(kept))
    }

    /// The regions whose scopes end before cell `at`, innermost first, closed
    /// on `cur`, the way out of their bodies: each one's own effect, its
    /// atoms on it masked (none may be `comefrom`: no continuation is
    /// captured into a region that is gone), joined to the effect outside;
    /// the value its body made closed (`close_value`).
    fn close_regions(&mut self, cert: &Cert, at_cell: usize, mut cur: Option<State>) -> Result<Option<State>, ()> {
        let mut ending: Vec<(usize, &(usize, usize, crate::ast::RegionForm, crate::ast::DVar))> =
            cert.regions.iter().enumerate().filter(|(_, (_, end, ..))| *end == at_cell).collect();
        ending.sort_by_key(|(k, (start, ..))| (std::cmp::Reverse(*start), *k));
        for (_, (_, _, _, r)) in ending {
            let at = format!("cell {at_cell}");
            let Some((fr, form, before)) = self.frames.pop() else {
                self.out.failed.push(format!("{at}: a region closes that did not open"));
                return Err(());
            };
            if fr != *r {
                self.out.failed.push(format!("{at}: regions close out of order"));
                return Err(());
            }
            let own = std::mem::replace(&mut self.effect, before);
            let region = crate::ast::Region::Var(*r);
            if own.0.contains(&crate::ast::Atom::Comefrom(region)) {
                self.out.failed.push(format!("{at}: a continuation captured into a region that closes"));
                return Err(());
            }
            let written = own.0.iter().any(|a| matches!(a, crate::ast::Atom::Write(g) | crate::ast::Atom::Init(g) if *g == region));
            // A wait on it dropped leaves `spin` (`Effect::waits_dropped`).
            let masked = own.waits_dropped(Effect(own.0.iter().copied().filter(|a| a.region() != Some(region)).collect()));
            self.effect = self.effect.union(&masked);
            if let Some(s) = cur.as_mut()
                && let Some(v) = s.stack.last_mut()
                && let Some(t) = v.ty
            {
                let t = self.close_value(t, *r, form, written, &at)?;
                v.ty = Some(t);
                v.made = Some(t);
            }
        }
        Ok(cur)
    }

    /// A value leaving region `r`'s scope: of a type that does not mention
    /// it; from a `letfreeze`, one that cannot still write it, `r` frozen
    /// (`acyclic` if the body wrote nothing in it).
    fn close_value(&mut self, t: TyId, r: crate::ast::DVar, form: crate::ast::RegionForm, written: bool, at: &str) -> Result<TyId, ()> {
        let region = crate::ast::Region::Var(r);
        if let crate::ast::RegionForm::Freeze(into) = form {
            if self.c.writes_in(t, region) {
                let msg = format!("{at}: a `letfreeze`'s value that could still write its region: {}", self.show(t));
                self.out.failed.push(msg);
                return Err(());
            }
            let map = HashMap::from_iter([(r, crate::ast::D::Region(crate::ast::Region::Frozen(into, !written)))]);
            return Ok(self.c.subst(t, &map));
        }
        let mut in_t = fixpt_hash::HashSet::default();
        self.c.regions_in(t, &mut in_t);
        if in_t.contains(&region) {
            let msg = format!("{at}: a value of {} leaves its region's scope", self.show(t));
            self.out.failed.push(msg);
            return Err(());
        }
        Ok(t)
    }

    /// A value returned from inside regions still open: closed through
    /// each, the innermost first, as if their scopes ended here.
    fn returned(&mut self, v: &V, at: &str) -> Result<V, ()> {
        let mut v = v.clone();
        for k in (0..self.frames.len()).rev() {
            let (r, form, _) = self.frames[k].clone();
            let region = crate::ast::Region::Var(r);
            let inside = self.frames[k + 1..].iter().fold(self.effect.clone(), |e, (_, _, b)| e.union(b));
            let written = inside.0.iter().any(|a| matches!(a, crate::ast::Atom::Write(g) | crate::ast::Atom::Init(g) if *g == region));
            if let Some(t) = v.ty {
                v.ty = Some(self.close_value(t, r, form, written, at)?);
            }
        }
        Ok(v)
    }

    /// The `plambda` bodies that end before cell `at`, innermost first: the
    /// value each made, on top, generalized over its binders, where it was
    /// made purely (its effect nothing: a `plambda` body must be pure, so
    /// that nothing depends on the binders' instances); then those that
    /// start there. The cell's instances (`instances`) in the order made,
    /// each before the bodies that end after it (a value of a `poly` type
    /// instantiated at the binders it is generalized over); those after
    /// all are the caller's, from the index given back.
    fn generalize(&mut self, cert: &Cert, at_cell: usize, s: &mut State, at: &str) -> Result<usize, ()> {
        let mut ends: Vec<&(usize, usize, Vec<(crate::ast::DVar, crate::ast::Kind)>, usize)> = cert.gens.iter().filter(|(_, e, _, _)| *e == at_cell).collect();
        ends.sort_by_key(|(start, _, _, mark)| (*mark, std::cmp::Reverse(*start)));
        let mut from = 0;
        for (_, _, binders, mark) in ends {
            self.instances(cert, at_cell, from..*mark, s, at)?;
            from = from.max(*mark);
            let Some(before) = self.gen_effects.pop() else {
                self.out.failed.push(format!("{at}: a `plambda` body ends that did not start"));
                return Err(());
            };
            // Pure, as the value restriction has it, but for reading globals,
            // the same whatever the binders (`Checker::generalizable`); or an
            // `rlambda`'s closure, made by allocating only: it holds nothing
            // mutable.
            use crate::ast::{Atom, Region};
            let reads_global = |a: &Atom| matches!(a, Atom::Read(Region::Global(_) | Region::Globals));
            let rlambda = s.stack.last().is_some_and(|v| self.region_closures.contains(&v.term))
                && self.effect.0.iter().all(|a| matches!(a, Atom::Alloc(_)) || reads_global(a));
            if !self.effect.0.iter().all(reads_global) && !rlambda {
                let msg = format!("{at}: a `plambda` body with effect {}", self.c.show_effect(&self.effect));
                self.out.failed.push(msg);
                return Err(());
            }
            // What the body did (its globals read, an `rlambda`'s
            // allocation) done where the value is made.
            self.effect = before.union(&self.effect);
            let Some(v) = s.stack.last_mut() else {
                self.out.failed.push(format!("{at}: a `plambda` body that made no value"));
                return Err(());
            };
            // Unless already over them: a lambda's word under the chain of
            // `plambda`s it is the body of (`Cert::poly`).
            if let Some(t) = v.ty {
                let mut under = self.c.arena.resolve(t);
                let mut already = false;
                while let Ty::Poly { binders: bs, body } = self.c.arena.get(under).clone() {
                    already |= bs == *binders;
                    under = self.c.arena.resolve(body);
                }
                if !already {
                    v.ty = Some(self.c.arena.ty(Ty::Poly { binders: binders.clone(), body: t }));
                    v.made = v.ty;
                }
            }
        }
        for _ in cert.gens.iter().filter(|(start, _, _, _)| *start == at_cell) {
            self.gen_effects.push(std::mem::replace(&mut self.effect, Effect::pure()));
        }
        Ok(from)
    }

    /// The `let` bindings opened before cell `at`: each slot's value of a
    /// type with sizes not known (an array's length) taken as one with them
    /// named, fresh: in no type the signature or the state has. Its type,
    /// those named `finite`, must hold the value.
    fn opens(&mut self, cert: &Cert, at_cell: usize, s: &mut State, at: &str) -> Result<(), ()> {
        for (_, slot, opened, vars) in cert.opens.iter().filter(|(k, ..)| *k == at_cell) {
            let Some(v) = s.stack.get(*slot).cloned() else {
                self.out.failed.push(format!("{at}: no slot {slot} to open"));
                return Err(());
            };
            let mut elsewhere: Vec<TyId> = cert.params.iter().chain(&cert.frees).chain(cert.result.iter()).copied().collect();
            elsewhere.extend(s.stack.iter().filter_map(|w| w.ty));
            if vars.iter().any(|x| elsewhere.iter().any(|t| self.c.mentions_var(*t, *x))) {
                self.out.failed.push(format!("{at}: slot {slot} opened at a variable not fresh"));
                return Err(());
            }
            let unnamed: HashMap<crate::ast::DVar, crate::ast::D> = vars.iter().map(|x| (*x, crate::ast::D::Size(Size::Finite))).collect();
            let unopened = self.c.subst(*opened, &unnamed);
            self.holds(&v, unopened, at);
            // A module opened: each abstract type its type binds, among
            // those made fresh here, this value's (`claimed`), its term one
            // value wherever read.
            let binds: Vec<crate::ast::DVar> = match self.c.arena.get(self.c.arena.resolve(*opened)) {
                Ty::Module { abs, .. } => abs.iter().map(|(_, w)| *w).filter(|w| vars.contains(w)).collect(),
                _ => Vec::new(),
            };
            let term = if binds.is_empty() || self.is_stable(&v.term) { v.term.clone() } else { self.fresh() };
            for w in s.stack.iter_mut().filter(|w| w.term == v.term) {
                w.ty = Some(*opened);
                w.made = Some(*opened);
                w.term = term.clone();
            }
            for w in binds {
                match self.claimed.iter_mut().find(|(x, _)| *x == w) {
                    Some((_, owner)) => *owner = None,
                    None => self.claimed.push((w, Some(term.clone()))),
                }
            }
        }
        Ok(())
    }

    /// The values instantiated before cell `at`, on top, in the order made,
    /// of the cell's operations `within` (`generalize`): `%inst`, every
    /// binder (outermost first, as checking found them); `%proj`, the
    /// outermost level's, at its arguments.
    fn instances(&mut self, cert: &Cert, at_cell: usize, within: std::ops::Range<usize>, s: &mut State, at: &str) -> Result<(), ()> {
        let ops: Vec<(usize, String, Vec<crate::ast::D>)> = cert.ops.iter().enumerate().filter(|(i, (k, _, _))| *k == at_cell && within.contains(i)).map(|(_, o)| o.clone()).collect();
        // A trusted claim: the value on top taken at the type it names, an
        // assumption.
        for (_, _, ds) in ops.iter().filter(|(_, op, _)| op == "%trust") {
            let ([crate::ast::D::Type(t)], Some(top)) = (&ds[..], s.stack.last_mut()) else {
                self.out.failed.push(format!("{at}: a trusted claim of nothing"));
                return Err(());
            };
            top.ty = Some(*t);
            top.made = Some(*t);
            let msg = format!("{at}: the scheduler's procedure at its form's type, {}", self.show(*t));
            self.out.assumed.push(msg);
        }
        for (_, op, ds) in ops.iter().filter(|(_, op, _)| op == "%inst" || op == "%proj") {
            let Some(v) = s.stack.last().cloned() else {
                self.out.failed.push(format!("{at}: an instance of nothing"));
                return Err(());
            };
            let Some(t) = v.ty else { continue };
            let (kinds, inner) = match op.as_str() {
                "%inst" => self.c.binders_of(t),
                _ => match self.c.arena.get(self.c.arena.resolve(t)).clone() {
                    Ty::Poly { binders, body } => (binders, body),
                    _ => (Vec::new(), t),
                },
            };
            // Already of no binders (a literal, `nil`, of its exact type):
            // nothing to instantiate.
            if kinds.is_empty() {
                continue;
            }
            if kinds.len() != ds.len() {
                let msg = format!("{at}: {} instantiated at {} descriptions", self.show(t), ds.len());
                self.out.failed.push(msg);
                return Err(());
            }
            // Each as its binder's kind takes it, as the checkers do
            // (`Checker::d_as_kind`: a module's effect name, given an
            // effect's binder).
            let map: HashMap<crate::ast::DVar, crate::ast::D> = kinds.iter().zip(ds.iter().cloned()).map(|((v, k), d)| (*v, self.c.d_as_kind(d, *k))).collect();
            // At a cyclic type, what calls through it says `spin`, as the
            // checkers instantiate (`Checker::spin_for_cyclic`).
            let inst = self.c.subst(inner, &map);
            let inst = self.c.spin_for_cyclic(inner, inst, &map);
            let top = s.stack.last_mut().expect("there");
            top.ty = Some(inst);
            top.made = Some(inst);
        }
        Ok(())
    }

    /// A standard operation compiled as an idiom, several routines, where
    /// the certificate says the operation runs at `code`'s first cell and
    /// the cells are the idiom's, as the compilers make it
    /// (`Compiler::standard_on`), no branch landing inside: the operation's
    /// triple, applied to the whole, and how many instructions it is.
    fn idiom(&mut self, code: &[Ins], cert: &Cert, s: &mut State, at: &str, waiting: &HashMap<usize, Vec<State>>) -> Option<Result<usize, ()>> {
        let (_, op, inst) = cert.ops.iter().find(|(k, op, _)| *k == code[0].at && !marker(op))?.clone();
        let lit = |v: i64| move |ins: &Ins| ins.name == Some("lit") && ins.ops[0] == Value::fixnum(v);
        let named = |r: &'static str| move |ins: &Ins| ins.name == Some(r);
        let prim = |p: &'static str, n: i64| {
            move |ins: &Ins| ins.name == Some("prim") && ins.ops[1].as_fixnum() == n && fixpt_runtime::PRIMITIVES.get(ins.ops[0].as_fixnum() as usize).is_some_and(|d| d.name == p)
        };
        let unit = move |ins: &Ins| ins.name == Some("lit") && ins.ops[0].is_unit();
        type Is<'a> = Box<dyn Fn(&Ins) -> bool + 'a>;
        // Each idiom's cells, and how many values the operation takes off
        // the stack beyond its arguments (`make-array`'s 0, pushed first).
        let (cells, extra): (Vec<Is>, usize) = match op.as_str() {
            "array-ref" => (vec![Box::new(lit(2)), Box::new(named("int-add")), Box::new(named("field@"))], 0),
            "array-length" => (vec![Box::new(prim("%bloblet-fields", 1)), Box::new(lit(1)), Box::new(named("int-sub"))], 0),
            "array-set!" => (
                vec![
                    Box::new(named("swap")),
                    Box::new(lit(2)),
                    Box::new(named("int-add")),
                    Box::new(named("swap")),
                    Box::new(prim("%bloblet-set!", 3)),
                    Box::new(named("drop")),
                    Box::new(unit),
                ],
                0,
            ),
            "make-array" => (vec![Box::new(prim("%make-bloblet-filled", 3))], 1),
            // A tag or a key: a new box, of unit.
            "make-continuation-prompt-tag" | "make-escape-tag" | "make-continuation-mark-key" => (vec![Box::new(unit), Box::new(prim("%make-box", 1))], 0),
            _ => return None,
        };
        let n = cells.len();
        if code.len() < n || !cells.iter().zip(code).all(|(is, ins)| is(ins)) || code[1..n].iter().any(|ins| waiting.contains_key(&ins.at)) {
            return None;
        }
        let Some((params, result, effect)) = self.op_type(&op, &inst, 0, cert.own_ops.contains(&code[0].at)) else {
            self.out.stopped = Some(format!("`{op}`: its type, instantiated"));
            return Some(Err(()));
        };
        let mut args = Vec::new();
        for _ in 0..params.len() {
            args.push(self.pop(s, at).ok()?);
        }
        args.reverse();
        for _ in 0..extra {
            match self.pop(s, at) {
                Ok(v) if v.term == Term::Lit(Value::fixnum(0)) => {}
                _ => {
                    self.out.failed.push(format!("{at}: `{op}` without its 0"));
                    return Some(Err(()));
                }
            }
        }
        for (a, p) in args.iter().zip(&params) {
            self.holds(a, *p, at);
        }
        self.effect = self.effect.union(&effect);
        // An array made is as long as its first argument says, where its
        // type knows (`Checker::array_sized`).
        let result = match (op.as_str(), self.c.arena.get(self.c.arena.resolve(result)).clone()) {
            ("make-array", Ty::Array(t, _, r)) => {
                let size = match (&args[0].term, self.ty_of(&args[0])) {
                    (Term::Lit(k), _) if k.is_fixnum() && k.as_fixnum() >= 0 => Some(Size::lit(k.as_fixnum())),
                    (_, Some(Ty::Nat(s))) => Some(s),
                    _ => None,
                };
                size.map_or(result, |n| self.c.arena.ty(Ty::Array(t, n, r)))
            }
            _ => result,
        };
        // An element, by the array and its index, as any field; a length,
        // of the array alone; anything else, a value of its own.
        let array = args.first().and_then(|a| self.ty_of(a));
        let mut terms: Vec<Term> = args.into_iter().map(|a| a.term).collect();
        let term = match (op.as_str(), array) {
            ("array-ref", Some(Ty::Array(_, _, r))) => Some(self.held(s, ("array-ref", terms, r), Some(result))),
            ("array-set!", Some(Ty::Array(t, _, r))) => {
                let value = terms.pop().expect("three");
                self.stored.push((("array-ref", terms, r), value, t));
                None
            }
            ("array-length", _) => Some(Term::App("array-length", terms)),
            _ => None,
        };
        self.push_made(s, Some(result), term);
        Some(Ok(n))
    }

    /// A bloblet's suffix or a blobref read, written or moved (`TODO.md`
    /// §77), as the compiler runs it (`Compiler::bloblet`): the checker's
    /// own rule for the form (`Checker::blobref_rule`), on the operands'
    /// types, and the operand the compiler gives the primitive for the
    /// layout the same as the rule's. A new blobref's flat is the one the
    /// certificate says (`%flat`), which the type it was checked against
    /// said; its bytes checked to lie in the suffix, at run time, by the
    /// cells after it (`%fx26-suffix-fits`), no branch landing between. How
    /// many instructions it is, or none if the first is no such primitive.
    fn flat(&mut self, code: &[Ins], cert: &Cert, s: &mut State, at: &str, waiting: &HashMap<usize, Vec<State>>) -> Option<Result<usize, ()>> {
        use crate::ast::{Atom, BlobletOp};
        use crate::check::Datum;
        let ins = &code[0];
        if ins.name != Some("prim") {
            return None;
        }
        let pname = fixpt_runtime::PRIMITIVES.get(ins.ops[0].as_fixnum() as usize).map(|d| d.name)?;
        let n = ins.ops[1].as_fixnum() as usize;
        let op = match (pname, n) {
            ("%suffix-ref", 2) => BlobletOp::RefAt,
            ("%suffix-ref+", 2) => BlobletOp::RefAdd,
            ("%suffix-ref-owner", 1) => BlobletOp::RefOwner,
            ("%suffix-ref-offset", 1) => BlobletOp::RefOffset,
            ("%fx26-suffix-ref-index", 3) => BlobletOp::RefIndex,
            ("%fx26-suffix-ref-length", 2) => BlobletOp::RefLength,
            ("%fx26-suffix-ref-get", 2) => BlobletOp::RefGet,
            ("%fx26-suffix-ref-set!", 3) => BlobletOp::RefSet,
            ("%fx26-flat-variant!", 3) => BlobletOp::RefVariant,
            ("%bloblet-byte", 2) => BlobletOp::Byte,
            ("%bloblet-set-byte!", 3) => BlobletOp::SetByte,
            ("%bloblet-bytes", 1) => BlobletOp::Bytes,
            ("%bloblet-set!", 3) => BlobletOp::Set(0),
            ("%bloblet-freeze!", 3) => BlobletOp::Freeze,
            ("%fx26-flat-tag", 2) => return Some(self.flat_tag(s, at).map(|()| 1)),
            // A flat sum's tag that no arm has: an error at run time.
            ("%fx26-flat-no-arm", 1) => {
                let _ = self.pop(s, at).ok()?;
                let void = self.c.void;
                self.push_made(s, Some(void), None);
                return Some(Ok(1));
            }
            _ => return None,
        };
        let int = self.c.int;
        let mut vals = Vec::new();
        for _ in 0..n {
            vals.push(self.pop(s, at).ok()?);
        }
        vals.reverse();
        let fail = |me: &mut Self, why: String| {
            me.out.failed.push(format!("{at}: {why}"));
            Some(Err(()))
        };
        // A bloblet's own: its suffix's bytes, or a field written.
        // `bloblet-freeze` (`dup`, `#t`, `#t`, the primitive, `drop`): the
        // bloblet frozen whole, its fields and its bytes, and the copy left
        // under it, the same term, of the frozen type. Its other names keep
        // theirs, whose writes the header's bits refuse.
        if op == BlobletOp::Freeze {
            let Some(Ty::Bloblet { fields, region, .. }) = self.ty_of(&vals[0]) else {
                return fail(self, format!("{pname} of no bloblet"));
            };
            let whole = |v: &V| matches!(v.term, Term::Lit(k) if k == Value::TRUE);
            if !(whole(&vals[1]) && whole(&vals[2])) || s.stack.last().is_none_or(|v| v.term != vals[0].term) {
                return fail(self, "a bloblet frozen but not whole, or its copy not under it".into());
            }
            // Into the part of its region that is frozen (TODO.md §367).
            let frozen = match region {
                Region::Frozen(..) => region,
                Region::Var(v) => Region::Frozen(Some(v), false),
                _ => Region::Frozen(None, false),
            };
            if !region.is_frozen() {
                self.effect = self.effect.union(&Effect::atom(Atom::Write(region)));
            }
            let t = self.c.arena.ty(Ty::Bloblet { fields, region: frozen });
            let copy = s.stack.pop().expect("under it");
            self.push_made(s, Some(t), Some(copy.term));
            self.push_made(s, None, None);
            return Some(Ok(1));
        }
        if matches!(op, BlobletOp::Byte | BlobletOp::SetByte | BlobletOp::Bytes | BlobletOp::Set(_)) {
            let Some(Ty::Bloblet { fields, region }) = self.ty_of(&vals[0]) else {
                return fail(self, format!("{pname} of no bloblet"));
            };
            let frozen = region.is_frozen();
            let result = match op {
                BlobletOp::Bytes => Some(int),
                // A frozen bloblet's bytes frozen with its fields.
                BlobletOp::Byte => {
                    self.holds(&vals[1], int, at);
                    self.reads(region);
                    Some(int)
                }
                BlobletOp::SetByte => {
                    if frozen {
                        return fail(self, "a frozen bloblet's byte written".into());
                    }
                    self.holds(&vals[1], int, at);
                    self.holds(&vals[2], int, at);
                    self.effect = self.effect.union(&Effect::atom(Atom::Write(region)));
                    None
                }
                _ => {
                    let field = match vals[1].term {
                        Term::Lit(k) if k.is_fixnum() && k.as_fixnum() >= 2 => fields.get(k.as_fixnum() as usize - 2).copied(),
                        _ => None,
                    };
                    let Some(t) = field.filter(|_| !frozen) else {
                        return fail(self, "a bloblet's field written, of no field it has, or frozen".into());
                    };
                    self.holds(&vals[2], t, at);
                    self.effect = self.effect.union(&Effect::atom(Atom::Write(region)));
                    None
                }
            };
            // What a mutator gives is dropped (`unit_after`): of no type.
            self.push_made(s, result, None);
            return Some(Ok(1));
        }
        let Some(xt) = vals[0].ty else {
            return fail(self, format!("{pname} of a value of no known type"));
        };
        // A blobref moved by a literal, with no flat said: to a flat
        // product's field at that offset, or to the variant of a flat sum
        // the tag was found to be (`tagcase`).
        let wanted = cert.ops.iter().find(|(k, op, _)| *k == ins.at && op == "%flat").map(|(_, _, ds)| ds.clone());
        if op == BlobletOp::RefAdd && wanted.is_none() {
            let (Some((b, f)), Term::Lit(k)) = (self.c.blobref_parts(xt), &vals[1].term) else {
                return fail(self, "a blobref moved, to no flat said".into());
            };
            let k = k.as_fixnum();
            let g = match self.c.arena.get(self.c.arena.resolve(f)).clone() {
                Ty::Product(ps, _) => ps.iter().find_map(|(l, _)| self.c.flat_field(f, *l).filter(|(o, _)| *o as i64 == k).map(|(_, g)| g)),
                _ => match (self.c.flat_sum_layout(f), s.variants.iter().find(|(t, _)| *t == vals[0].term)) {
                    (Some((code, _, _, variants)), Some((_, l))) if code >> 8 == k => variants.iter().find(|(m, _)| m == l).map(|(_, g)| *g),
                    _ => None,
                },
            };
            let Some(g) = g else {
                return fail(self, format!("a {} moved {k} bytes, to no field or variant known", self.show(xt)));
            };
            let t = self.c.blobref_of(b, g);
            self.push_made(s, Some(t), None);
            return Some(Ok(1));
        }
        let wanted = match wanted.as_deref() {
            Some([crate::ast::D::Type(t)]) => self.c.blobref_parts(*t).map(|(_, f)| f),
            _ => None,
        };
        // A variant's label, and whether it is a number.
        let label = match (op, &vals.get(2).map(|v| &v.term)) {
            (BlobletOp::RefVariant, Some(Term::Lit(l))) if self.heap.is_a(*l, ObjType::Symbol) => Some((self.c.interner.intern(&self.heap.symbol_name(*l)), false)),
            (BlobletOp::RefVariant, Some(Term::Lit(l))) if l.is_fixnum() => Some((self.c.interner.intern(&l.as_fixnum().to_string()), true)),
            _ => None,
        };
        let rule = match self.c.blobref_rule(op, xt, wanted, label) {
            Ok(r) => r,
            Err((_, why)) => return fail(self, why),
        };
        // The operands after the first: the layout's, which the compiler
        // gives after the index and before the rest (`Compiler::bloblet`),
        // and the form's own; a variant's label is the form's, not a value
        // of a type.
        let (given, rest): (Option<&V>, Vec<&V>) = match op {
            BlobletOp::RefIndex => (Some(&vals[2]), vec![&vals[1]]),
            BlobletOp::RefLength | BlobletOp::RefGet | BlobletOp::RefVariant => (Some(&vals[1]), Vec::new()),
            BlobletOp::RefSet => (Some(&vals[1]), vec![&vals[2]]),
            _ => (None, vals[1..].iter().collect()),
        };
        if let Some(d) = rule.datum.filter(|d| !matches!(d, Datum::Fits(_)))
            && given.map(|v| &v.term) != Some(&Term::Lit(Value::fixnum(d.operand())))
        {
            return fail(self, format!("{pname} given another layout than its, {}", d.operand()));
        }
        if rest.len() != rule.rest.len() {
            return fail(self, format!("{pname} with {} values", n));
        }
        for (v, t) in rest.into_iter().zip(&rule.rest) {
            self.holds(v, *t, at);
        }
        for a in &rule.effect {
            self.effect = self.effect.union(&Effect::atom(a.clone()));
        }
        self.push_made(s, Some(rule.result), None);
        // A new blobref's bytes checked to lie in the suffix, where it
        // takes more than the one its offset already does.
        match rule.datum {
            Some(Datum::Fits(size)) if size > 1 => {
                let fits = |ins: &Ins| {
                    ins.name == Some("prim")
                        && ins.ops[1].as_fixnum() == 2
                        && fixpt_runtime::PRIMITIVES.get(ins.ops[0].as_fixnum() as usize).is_some_and(|d| d.name == "%fx26-suffix-fits")
                };
                let checked = matches!(code, [_, k, f, ..] if k.name == Some("lit") && k.ops[0] == Value::fixnum(size as i64) && fits(f))
                    && code[1..3].iter().all(|ins| !waiting.contains_key(&ins.at));
                if !checked {
                    return fail(self, format!("a new blobref of {size} bytes, not checked to fit"));
                }
                Some(Ok(3))
            }
            _ => Some(Ok(1)),
        }
    }

    /// `( r k -- tag )`: a flat sum's tag, read from the blobref `r` to it
    /// by the layout's code `k` (`Checker::flat_sum_layout`), of the
    /// owner's region; a test of it teaches which variant `r` points to
    /// (`narrow`).
    fn flat_tag(&mut self, s: &mut State, at: &str) -> Result<(), ()> {
        let (k, r) = (self.pop(s, at)?, self.pop(s, at)?);
        let layout = r.ty.and_then(|t| self.c.blobref_parts(t)).and_then(|(b, f)| Some((b, self.c.flat_sum_layout(f)?.0)));
        let Some((b, _)) = layout.filter(|(_, code)| k.term == Term::Lit(Value::fixnum(*code))) else {
            self.out.failed.push(format!("{at}: a flat sum's tag, of no flat sum, or by another layout"));
            return Err(());
        };
        match self.c.arena.get(self.c.arena.resolve(b)).clone() {
            Ty::Bloblet { region, .. } => {
                self.reads(region);
                let term = self.held(s, ("flat-tag", vec![r.term], region), None);
                s.stack.push(V::new(term, None));
                Ok(())
            }
            _ => {
                self.out.failed.push(format!("{at}: a flat sum's tag, of an owner of no region known"));
                Err(())
            }
        }
    }

    /// Whether `code` is a conversion between a representation and its
    /// abstract type, and is certified as one rightly (a VC discharged, or
    /// failed); false if it is not one, to be verified as any word is.
    /// A conversion is the identity, `slot 0; return`, of one parameter.
    /// Certified at `(A) -> B`, one of `A` and `B` must be the other's
    /// representation:
    /// - a generative type (`define-generative`) and its unfolding;
    /// - a module's abstract type, a variable, and the representation its
    ///   conversions are certified at, each of them the same (`conversion`
    ///   on the module's `up-t` and `down-t`, signed `(R) -> R`).
    fn conversion(&mut self, code: &[Ins], cert: &Cert) -> bool {
        let identity = matches!(&code[..], [a, b] if a.name == Some("slot") && a.ops[0].as_fixnum() == 0 && b.name == Some("return"));
        if !identity || cert.params.len() != 1 {
            return false;
        }
        let (from, to) = match cert.conversion {
            Some(t) => match self.c.arena.get(self.c.arena.resolve(t)).as_subr() {
                Some((_, ps, r)) if ps.len() == 1 => (ps[0], r),
                _ => return false,
            },
            None => match cert.result {
                Some(r) => (cert.params[0], r),
                None => return false,
            },
        };
        let rep_of = |me: &mut Self, t: TyId| -> Option<TyId> {
            match me.c.arena.get(me.c.arena.resolve(t)).clone() {
                Ty::Named { which, args } if (which as usize) < me.c.generatives.len() => Some(me.c.unfold(which, &args)),
                Ty::Var(v) => me.certs.reps.get(&v).copied(),
                _ => None,
            }
        };
        let same = |me: &mut Self, a: TyId, b: TyId| me.c.subtype(a, b) && me.c.subtype(b, a);
        let ok = match (rep_of(self, to), rep_of(self, from)) {
            (Some(r), _) if same(self, r, from) => true,
            (_, Some(r)) if same(self, r, to) => true,
            _ => false,
        };
        if !ok {
            if cert.conversion.is_none() && self.c.subtype(from, to) {
                // The identity at a type it is: no conversion, verified as
                // any word is.
                return false;
            }
            let msg = format!("cell 0: a conversion from {} to {}, neither the other's representation", self.show(from), self.show(to));
            self.out.failed.push(msg);
        } else {
            self.out.discharged += 1;
        }
        true
    }

    /// What `(select $k t)` stands for, given values of `types` by
    /// position: for each that is a module, its abstract types, by name.
    /// And of each path from a parameter's binding that its body read, by
    /// the path, `(select (with $k m …) t)`: the variable the body has, as
    /// the checker made it (`Checker::params_paths_back`).
    fn selects(&mut self, types: &[TyId]) -> HashMap<crate::check::ParamKey, TyId> {
        let mut given = HashMap::default();
        for (k, t) in types.iter().enumerate() {
            if let Ty::Module { abs, descs, .. } = self.c.arena.get(self.c.arena.resolve(*t)).clone() {
                for (a, w) in abs {
                    given.insert((k, Vec::new(), a), self.c.arena.ty(Ty::Var(w)));
                }
                // A type it names, transparently: that type.
                for (a, d) in descs {
                    given.entry((k, Vec::new(), a)).or_insert(d);
                }
            }
            let Some(anchor) = self.c.module_anchors.get(t).map(|a| a.anchor) else { continue };
            for w in self.c.anchored_vars.get(&anchor).cloned().unwrap_or_default() {
                if let Some((path, a)) = self.c.path_members.get(&w).cloned() {
                    given.entry((k, path, a)).or_insert(self.c.arena.ty(Ty::Var(w)));
                }
            }
        }
        given
    }

    /// The state at a cell the ways in `arriving` reach, joined: each place
    /// keeps a value the ways agree on; one they do not agree on keeps its
    /// term if they share it, at the type it was made with.
    fn join(&mut self, arriving: &[State], at: &str) -> Option<State> {
        let first = &arriving[0];
        if arriving.iter().any(|s| s.stack.len() != first.stack.len()) {
            self.out.failed.push(format!("{at}: the ways in leave the stack at different heights"));
            return None;
        }
        if arriving.iter().any(|s| s.pending != first.pending) {
            self.out.failed.push(format!("{at}: the ways in leave different closures unfinished"));
            return None;
        }
        let mut stack = Vec::new();
        for (i, v) in first.stack.iter().enumerate() {
            if arriving.iter().all(|s| s.stack[i] == *v) {
                stack.push(v.clone());
            } else if arriving.iter().all(|s| s.stack[i].term == v.term && s.stack[i].made == v.made) {
                stack.push(V { term: v.term.clone(), ty: v.made, made: v.made });
            } else if let Some(t) = self.widest(arriving.iter().map(|s| &s.stack[i]), &v.term) {
                // One value, narrowed on some ways: of the type that holds
                // it on all.
                stack.push(V::new(v.term.clone(), Some(t)));
            } else {
                self.out.failed.push(format!("{at}: slot {i} differs on the ways in, and no assertion says what it is"));
                return None;
            }
        }
        // The facts every way in has.
        let facts = first.facts.iter().filter(|f| arriving.iter().all(|s| s.facts.iter().any(|g| g.eq == f.eq && g.lin == f.lin))).cloned().collect();
        let variants = first.variants.iter().filter(|v| arriving.iter().all(|s| s.variants.contains(v))).cloned().collect();
        let props = first.props.iter().filter(|p| arriving.iter().all(|s| s.props.contains(p))).cloned().collect();
        let paths = first.paths.iter().filter(|p| arriving.iter().all(|s| s.paths.contains(p))).cloned().collect();
        let known = first.known.iter().filter(|k| arriving.iter().all(|s| s.known.contains(k))).cloned().collect();
        Some(State { stack, pending: first.pending.clone(), facts, variants, props, paths, log: first.log.clone(), known })
    }

    /// Of values `vs`, each of term `term`: the type of one that every
    /// other's is within, if there is one.
    fn widest<'v>(&mut self, vs: impl Iterator<Item = &'v V>, term: &Term) -> Option<TyId> {
        let mut widest: Option<TyId> = None;
        for v in vs {
            let t = v.ty.filter(|_| v.term == *term)?;
            widest = match widest {
                None => Some(t),
                Some(w) if self.c.subtype(t, w) => Some(w),
                Some(w) if self.c.subtype(w, t) => Some(t),
                Some(_) => return None,
            };
        }
        widest
    }

    /// The state at a cell with an assertion: each way in must establish
    /// it (VCs); then the slots it names hold fresh values at the types it
    /// says, and the rest are joined.
    fn assume(&mut self, arriving: &[State], note: &[Prop], at: &str) -> State {
        let mut named: Vec<(usize, TyId)> = Vec::new();
        for p in note {
            match p {
                Prop::Has(Term::Slot(i), t) => named.push((*i, *t)),
                other => self.out.open.push(format!("{at}: an assertion the verifier does not read: {other:?}")),
            }
        }
        for s in arriving {
            let outer = std::mem::replace(&mut self.c.size_facts, s.facts.clone());
            for (i, t) in &named {
                match s.stack.get(*i).cloned() {
                    Some(v) => self.holds(&v, *t, at),
                    None => self.out.failed.push(format!("{at}: no slot {i}")),
                }
            }
            self.c.size_facts = outer;
        }
        // The named slots replaced by what is asserted, so that the ways'
        // values there need not agree.
        let mut ways: Vec<State> = arriving.to_vec();
        let mut made = Vec::new();
        for (i, t) in &named {
            let fresh = self.fresh();
            made.push((*i, *t, fresh.clone()));
            for s in &mut ways {
                if let Some(v) = s.stack.get_mut(*i) {
                    *v = V::new(fresh.clone(), Some(*t));
                }
            }
        }
        for (i, _, fresh) in &made {
            let each: Option<Vec<(State, Term)>> = arriving.iter().map(|w| Some((w.clone(), w.stack.get(*i)?.term.clone()))).collect();
            if let Some(each) = each {
                self.joined.push((fresh.clone(), each));
            }
        }
        let mut joined = self.join(&ways, at).unwrap_or(State { stack: Vec::new(), pending: Vec::new(), facts: Vec::new(), variants: Vec::new(), props: Vec::new(), paths: Vec::new(), log: Vec::new(), known: Vec::new() });
        // What each way knew of its value, an integer's or a boolean's, a
        // case each: the strongest postcondition of the join, not a least
        // upper bound found (which would be inference).
        let cases: Vec<Formula<Term>> = arriving
            .iter()
            .map(|w| {
                let mut conj: Vec<Formula<Term>> = w.props.iter().filter(|p| !joined.props.contains(p)).cloned().collect();
                for (i, t, fresh) in &made {
                    let Some(v) = w.stack.get(*i) else { continue };
                    conj.extend(self.same(fresh, &v.term, *t));
                }
                Formula::And(conj)
            })
            .collect();
        if cases.iter().any(|c| !c.trivial()) {
            joined.props.push(Formula::Or(cases));
        }
        joined
    }

    fn pop(&mut self, s: &mut State, at: &str) -> Result<V, ()> {
        s.stack.pop().ok_or_else(|| self.out.failed.push(format!("{at}: the stack is empty")))
    }

    fn push_made(&mut self, s: &mut State, ty: Option<TyId>, term: Option<Term>) {
        let term = term.unwrap_or_else(|| self.fresh());
        let v = V::new(term, ty);
        self.note_nat(&v);
        self.note_finite(&v);
        s.stack.push(v);
    }

    /// `v`'s term noted a finite list, never written, if its type says so
    /// (a `(listof T acyclic)`'s, `Region::Frozen(_, true)`), with its sort:
    /// what the solver may take for one of its lists (`crate::smt`).
    fn note_finite(&mut self, v: &V) {
        if let Some(l @ crate::smt_theory::Sort::List(_)) = v.ty.and_then(|t| crate::smt_theory::sort_of(self.c, t))
            && !self.out.finite.iter().any(|(t, _)| *t == v.term)
        {
            self.out.finite.push((v.term.clone(), l));
        }
    }

    /// `v`'s term noted a natural, if its type says so.
    fn note_nat(&mut self, v: &V) {
        if let Some(Ty::Nat(n)) = self.ty_of(v)
            && !matches!(v.term, Term::Lit(_))
            && !self.nats.iter().any(|(t, m)| *t == v.term && *m == n)
        {
            self.nats.push((v.term.clone(), n));
        }
    }

    /// A VC beyond types: what is known at `s` entails `goal`. Discharged
    /// by the logic's prover (`crate::logic::entails`), or left open,
    /// written out for a prover outside, as an implication.
    fn prove(&mut self, s: &State, goal: &Formula<Term>, what: &str) {
        if goal.trivial() {
            return;
        }
        let mut hyps = s.props.clone();
        // Each natural that the goal or what is known mentions: at least
        // 0, and its size where it is known. (Those on the stack, as
        // narrowed here, too.) Then what is known here of sizes, as the
        // checkers keep it: their facts and the propositions meet.
        let mut nats = self.nats.clone();
        nats.extend(s.stack.iter().filter_map(|v| match self.ty_of(v) {
            Some(Ty::Nat(n)) => Some((v.term.clone(), n)),
            _ => None,
        }));
        let mut known = Vec::new();
        for (t, n) in nats {
            let named = |f: &Formula<Term>| f.mentions(&|a| *a == t);
            if !(named(goal) || hyps.iter().any(named)) {
                continue;
            }
            known.push(Formula::Rel(crate::ast::Rel::Le, Expr::Lit(0), expr_of(&t)));
            if let Some(z) = size_expr(&n) {
                known.push(Formula::Rel(crate::ast::Rel::Eq, expr_of(&t), z));
            }
        }
        for f in &s.facts {
            if let Some(z) = size_expr(&f.lin) {
                let r = if f.eq { crate::ast::Rel::Eq } else { crate::ast::Rel::Le };
                known.push(Formula::Rel(r, Expr::Lit(0), z));
            }
        }
        for k in known {
            if !hyps.contains(&k) {
                hyps.push(k);
            }
        }
        if crate::logic::entails(&hyps, goal) {
            self.out.discharged += 1;
        } else {
            let vc = Formula::Implies(Box::new(Formula::And(hyps)), Box::new(goal.clone()));
            self.out.open.push(format!("{what}: {}", crate::logic::show(&vc, &show_term)));
            self.out.vcs.push((self.out.open.len() - 1, what.to_string(), vc));
        }
    }

    /// `v`'s size, if it is a natural of a known one, or a literal.
    fn size_of(&self, v: &V) -> Option<Size> {
        if let Term::Lit(k) = v.term
            && k.is_fixnum()
            && k.as_fixnum() >= 0
        {
            return Some(Size::lit(k.as_fixnum()));
        }
        match self.ty_of(v) {
            Some(Ty::Nat(s)) if !matches!(s, Size::Finite) => Some(s),
            _ => None,
        }
    }

    /// `f` asked of the checker with `facts` as what it knows of sizes: its
    /// own procedures for them (`size_nonneg`, Fourier–Motzkin), on the
    /// facts the ways here learned.
    fn with_facts<T>(&mut self, facts: &[crate::sizes::SizeFact], f: impl FnOnce(&mut Checker) -> T) -> T {
        let outer = std::mem::replace(&mut self.c.size_facts, facts.to_vec());
        let r = f(self.c);
        self.c.size_facts = outer;
        r
    }

    /// The resolved type of `v`, if known.
    fn ty_of(&self, v: &V) -> Option<Ty> {
        v.ty.map(|t| self.c.arena.get(self.c.arena.resolve(t)).clone())
    }

    /// Of union members `ms`, the pair every other pair is below, if one is.
    fn greatest_pair(&mut self, ms: &[TyId]) -> Option<TyId> {
        let pairs: Vec<TyId> = ms.iter().copied().filter(|m| matches!(self.c.arena.get(self.c.arena.resolve(*m)), Ty::Pair(..))).collect();
        self.c.greatest_of(&pairs)
    }

    /// The effect of reading region `r`, unless it is frozen.
    fn reads(&mut self, r: crate::ast::Region) {
        // Pure of data frozen in the heap alone: one frozen into a region
        // that ends ties a closure to it (soundness-findings.md, F2).
        if !matches!(r, crate::ast::Region::Frozen(None, _)) {
            self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Read(r)));
        }
    }

    /// One instruction's triple, on `s`: the state after it, or none if it
    /// leaves the word or branches away for good.
    #[allow(clippy::too_many_arguments)]
    fn step(&mut self, name: &'static str, ops: &[Value], s: &mut State, cert: &Cert, at: &str, entry: &State, here: usize, waiting: &mut HashMap<usize, Vec<State>>) -> Result<Option<State>, ()> {
        let int = self.c.int;
        let bool_ = self.c.bool_;
        // While a closure is unfinished, only what finishes a `letrec`'s
        // group: no closure may run, or be kept anywhere it could be found,
        // with a free value still owed.
        if !s.pending.is_empty() && !matches!(name, "slot" | "lit" | "drop" | "closure" | "field!") {
            self.out.failed.push(format!("{at}: a closure is used before its free values are all given"));
            return Err(());
        }
        // A mapping's entry, which a `tagcase` on `mapping-lookup` reads in
        // place of the sum (`TODO.md` §324), is taken as that sum: its tag
        // and payload its fields 2 and 3, and the sum it.
        if name == "prim" && ops[1].as_fixnum() == 1 {
            match fixpt_runtime::PRIMITIVES.get(ops[0].as_fixnum() as usize).map(|d| d.name) {
                Some("%fx26-mapping-entry-tag") => return self.step("field", &[Value::fixnum(2)], s, cert, at, entry, here, waiting),
                Some("%fx26-mapping-entry-payload") => return self.step("field", &[Value::fixnum(3)], s, cert, at, entry, here, waiting),
                Some("%fx26-mapping-entry-sum") => return Ok(Some(s.clone())),
                _ => {}
            }
        }
        match name {
            "lit" => {
                let ty = self.lit_type(ops[0]);
                s.stack.push(V::new(Term::Lit(ops[0]), ty));
            }
            "slot" => {
                let i = ops[0].as_fixnum() as usize;
                let v = s.stack.get(i).cloned().ok_or_else(|| self.out.failed.push(format!("{at}: no slot {i}")))?;
                s.stack.push(v);
            }
            "slot!" => {
                let i = ops[0].as_fixnum() as usize;
                let v = self.pop(s, at)?;
                match s.stack.get_mut(i) {
                    Some(slot) => *slot = v,
                    None => {
                        self.out.failed.push(format!("{at}: no slot {i}"));
                        return Err(());
                    }
                }
            }
            "drop" => {
                self.pop(s, at)?;
            }
            "dup" => {
                let v = s.stack.last().cloned().ok_or_else(|| self.out.failed.push(format!("{at}: the stack is empty")))?;
                s.stack.push(v);
            }
            "swap" => {
                let (b, a) = (self.pop(s, at)?, self.pop(s, at)?);
                s.stack.push(b);
                s.stack.push(a);
            }
            "over" => {
                let n = s.stack.len();
                if n < 2 {
                    self.out.failed.push(format!("{at}: over, on fewer than two"));
                    return Err(());
                }
                s.stack.push(s.stack[n - 2].clone());
            }
            "free" => {
                let i = ops[0].as_fixnum() as usize;
                let ty = cert.frees.get(i).copied();
                if ty.is_none() {
                    self.out.failed.push(format!("{at}: no free value {i}"));
                    return Err(());
                }
                s.stack.push(V::new(Term::Free(i), ty));
            }
            "global" => {
                // Reading a global of the program's: `(read (globals g))`,
                // as the checkers have naming it (`Checker::naming_effect`);
                // not the scheduler's, whose procedures the forms call
                // (`Checker::library_type`).
                let named = self.heap.bloblet_slot(ops[0], GLOBAL_NAME);
                if self.c.globals_effects
                    && self.heap.is_a(named, ObjType::Symbol)
                    && let Some(g) = self.c.interner.get(&self.heap.symbol_name(named))
                    && self.c.global_type(g).is_some()
                    && !crate::check::MODULE_BINDINGS.iter().any(|(_, f, _)| self.c.shared_loads.get(*f) == Some(&g))
                {
                    self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Read(crate::ast::Region::Global(g))));
                }
                let ty = self.certs.globals.get(&ops[0].raw()).copied();
                // A load's hidden global, read, has its abstract types as the
                // checkers have them where a load is used: its own
                // (`Checker::strengthened`); its definition writes it as it is.
                let shared = self.heap.is_a(named, ObjType::Symbol)
                    && self.c.interner.get(&self.heap.symbol_name(named)).is_some_and(|g| self.c.shared_globals.contains(&g));
                let ty = if shared { ty.map(|t| self.c.strengthened(t)) } else { ty };
                let term = self.global_term(ops[0]);
                if let Some((anchor, steps)) = self.certs.path_roots.get(&ops[0].raw()).cloned()
                    && !self.paths_from.iter().any(|(t, ..)| *t == term)
                {
                    self.paths_from.push((term.clone(), anchor, steps));
                }
                // A global known while compiling to hold a word's closure.
                let ty = ty.or_else(|| {
                    let v = self.heap.bloblet_slot(ops[0], GLOBAL_VALUE);
                    self.lit_type(v)
                });
                s.stack.push(V::new(term, ty));
            }
            "global!" => {
                let v = self.pop(s, at)?;
                self.written += 1;
                // A global that keeps a path's types holds that path's module.
                if let Some((anchor, steps)) = self.certs.path_roots.get(&ops[0].raw())
                    && !steps.is_empty()
                    && !self.paths_from.iter().any(|(t, a, p)| *t == v.term && a == anchor && p == steps)
                {
                    self.out.failed.push(format!("{at}: a global of a path's types written, not with that path's module"));
                    return Err(());
                }
                match self.certs.globals.get(&ops[0].raw()).copied() {
                    // A binding whose paths' types its type names, `e.base..t`:
                    // each the type the value's member there has.
                    Some(t) if let Some((anchor, steps)) = self.certs.path_roots.get(&ops[0].raw()).cloned()
                        && steps.is_empty()
                        && let Some(vt) = v.ty =>
                    {
                        let (vt, t) = self.witnessed(anchor, vt, t);
                        self.holds(&V { ty: Some(vt), ..v.clone() }, t, at);
                    }
                    Some(t) => self.holds(&v, t, at),
                    None => self.out.open.push(format!("{at}: a global of no known type written")),
                }
            }
            "int-add" | "int-sub" => {
                let (b, a) = (self.pop(s, at)?, self.pop(s, at)?);
                self.holds(&a, int, at);
                self.holds(&b, int, at);
                let f = if name == "int-add" { "+" } else { "-" };
                // Naturals added are a natural, their sizes added, as the
                // checkers' `+` types them.
                // as `nat_arith` does, a difference only where what is known
                // here shows it no less than 0.
                let ty = match (self.size_of(&a), self.size_of(&b)) {
                    (Some(x), Some(y)) => match self.with_facts(&s.facts, |c| c.nat_arith(f, &x, &y)) {
                        Some(n) => Some(self.c.arena.ty(Ty::Nat(n))),
                        None => Some(int),
                    },
                    _ => Some(int),
                };
                self.push_made(s, ty, Some(Term::App(f, vec![a.term, b.term])));
            }
            "int-less" | "int-eq" => {
                let (b, a) = (self.pop(s, at)?, self.pop(s, at)?);
                self.holds(&a, int, at);
                self.holds(&b, int, at);
                let f = if name == "int-less" { "<" } else { "=" };
                let flag = Term::App(f, vec![a.term.clone(), b.term.clone()]);
                if let (Some(x), Some(y)) = (self.size_of(&a), self.size_of(&b)) {
                    let rel = if name == "int-less" { crate::ast::Rel::Lt } else { crate::ast::Rel::Eq };
                    self.relations.push((flag.clone(), rel, x, y));
                }
                self.push_made(s, Some(bool_), Some(flag));
            }
            "eq" => {
                let (b, a) = (self.pop(s, at)?, self.pop(s, at)?);
                self.push_made(s, Some(bool_), Some(Term::App("eq", vec![a.term, b.term])));
            }
            "pair-car" | "pair-cdr" => {
                let p = self.pop(s, at)?;
                // A part of a quote's constant (`TODO.md` §316): interned, so
                // never written, so its part now is its part when this runs;
                // taken as the literal it is, its type the literal's.
                if let Term::Lit(x) = p.term
                    && x.is_pair()
                    && self.heap.is_interned(x)
                {
                    let part = if name == "pair-car" { self.heap.car(x) } else { self.heap.cdr(x) };
                    let ty = self.lit_type(part);
                    self.push_made(s, ty, Some(Term::Lit(part)));
                    return Ok(Some(s.clone()));
                }
                match self.ty_of(&p) {
                    Some(Ty::Pair(a, b, r, nil)) => {
                        if nil {
                            self.out.debts.push(format!("{at}: (not (eq {:?} nil))", p.term));
                        }
                        self.reads(r);
                        let f = if name == "pair-car" { "car" } else { "cdr" };
                        let part = if name == "pair-car" { a } else { b };
                        let term = self.held(s, (f, vec![p.term.clone()], r), Some(part));
                        let ty = self.read_path(s, &p, &term, Some(part), Some(r));
                        self.push_made(s, ty, Some(term));
                    }
                    // A list of a known length: a pair if longer than none.
                    // Its tail one shorter where what is known here shows it
                    // no shorter than 1 (`Checker::tail_size`).
                    Some(Ty::NList { elem, size, region }) => {
                        if matches!(size, Size::Finite) || !self.c.size_nonneg(&size.plus(-1)) {
                            self.out.debts.push(format!("{at}: (not (eq {:?} nil))", p.term));
                        }
                        self.reads(region);
                        let ty = if name == "pair-car" {
                            elem
                        } else {
                            let size = self.c.tail_size(&size);
                            self.c.arena.ty(Ty::NList { elem, size, region })
                        };
                        let f = if name == "pair-car" { "car" } else { "cdr" };
                        let term = self.held(s, (f, vec![p.term], region), Some(ty));
                        self.push_made(s, Some(ty), Some(term));
                    }
                    // A union with a pair in it (a `datum`): that pair's
                    // parts, the pair a debt, as the machine checks it; of
                    // several pairs, the greatest (`Checker::greatest_of`).
                    Some(Ty::Union(ms)) if self.greatest_pair(&ms).is_some() => {
                        let pair = self.greatest_pair(&ms).map(|m| match self.c.arena.get(self.c.arena.resolve(m)) {
                            Ty::Pair(a, b, r, _) => (*a, *b, *r),
                            _ => unreachable!("a pair"),
                        });
                        let (a, b, r) = pair.expect("a greatest pair");
                        self.out.debts.push(format!("{at}: (shape {:?} pair)", p.term));
                        self.reads(r);
                        let f = if name == "pair-car" { "car" } else { "cdr" };
                        let part = if name == "pair-car" { a } else { b };
                        let term = self.held(s, (f, vec![p.term], r), Some(part));
                        self.push_made(s, Some(part), Some(term));
                    }
                    // A union of pairs, none above the others: member by
                    // member (rule 5), the union of what each gives, as the
                    // checkers take it.
                    Some(Ty::Union(ms)) if ms.iter().all(|m| matches!(self.c.arena.get(self.c.arena.resolve(*m)), Ty::Pair(..))) => {
                        let mut parts = Vec::new();
                        let mut frozen = true;
                        for m in &ms {
                            let Ty::Pair(a, b, r, nil) = *self.c.arena.get(self.c.arena.resolve(*m)) else { unreachable!("a pair") };
                            if nil {
                                self.out.debts.push(format!("{at}: (not (eq {:?} nil))", p.term));
                            }
                            self.reads(r);
                            frozen &= r.is_frozen();
                            parts.push(if name == "pair-car" { a } else { b });
                        }
                        let ty = self.c.anyof_of(&parts, fixpt_read::Span::new(fixpt_read::FileId(0), 0, 0)).ok();
                        let f = if name == "pair-car" { "car" } else { "cdr" };
                        // Of a pair that may be written, a value of its own.
                        self.push_made(s, ty, frozen.then(|| Term::App(f, vec![p.term])));
                    }
                    // `nil` itself: the machine's test fails, safely, as the
                    // program means (a debt sure to fail).
                    Some(Ty::Nil) => {
                        self.out.debts.push(format!("{at}: (not (eq {:?} nil)), false", p.term));
                        return Ok(None);
                    }
                    Some(_) => {
                        let msg = format!("{at}: {name} of {}, not a pair", self.show(p.ty.expect("known")));
                        self.out.failed.push(msg);
                        return Err(());
                    }
                    None => {
                        self.out.open.push(format!("{at}: {name} of a value of no known type"));
                        self.push_made(s, None, None);
                    }
                }
            }
            "field" => {
                let k = ops[0].as_fixnum() as usize;
                let o = self.pop(s, at)?;
                let ty = self.field_type(&o, k, at)?;
                // Of a `ref` or a bloblet, what it holds now; of anything
                // else (a product, a sum, a module), what it was made with.
                let of = vec![Term::Lit(Value::fixnum(k as i64)), o.term.clone()];
                let term = match self.ty_of(&o) {
                    Some(Ty::Ref(_, r) | Ty::Bloblet { region: r, .. }) if !r.is_frozen() => self.held(s, ("field", of, r), ty),
                    _ => Term::App("field", of),
                };
                // A module's member read from a path: at the path's types.
                let ty = match (self.member_path(&o, k), ty) {
                    (Some((anchor, steps)), Some(t)) => {
                        let t = self.open_path(anchor, &steps, t);
                        if !self.paths_from.iter().any(|(p, ..)| *p == term) {
                            self.paths_from.push((term.clone(), anchor, steps));
                        }
                        Some(t)
                    }
                    (_, ty) => ty,
                };
                let ty = ty.map(|t| self.unpack(&o, t));
                let fixed = matches!(o.ty.map(|t| self.c.arena.get(self.c.arena.resolve(t)).clone()), Some(Ty::Module { .. } | Ty::Product(..) | Ty::Bloblet { region: Region::Frozen(..), .. }));
                if fixed && self.is_stable(&o.term) && !self.stable.contains(&term) {
                    self.stable.push(term.clone());
                }
                // A product's field, a path: nothing writes it.
                let ty = match self.ty_of(&o) {
                    Some(Ty::Product(..)) => self.read_path(s, &o, &term, ty, None),
                    _ => ty,
                };
                if k == 3 {
                    self.invariant_known(s, &o, &term);
                }
                self.push_made(s, ty, Some(term));
            }
            "closure" | "nclosure" => {
                let (w, n) = (ops[0], ops[1].as_fixnum() as usize);
                let Some(callee) = self.certs.words.get(&w.raw()).cloned() else {
                    let named = self.heap.bloblet_slot(w, fixpt_heap::layout::cellular::WORD_NAME);
                    let name = if self.heap.is_a(named, ObjType::Symbol) { self.heap.symbol_name(named) } else { "?".into() };
                    let name: String = name.chars().take_while(|c| *c != '@').collect();
                    self.out.stopped = Some(format!("a closure over a word with no certificate ({name})"));
                    return Err(());
                };
                if callee.frees.len() != n {
                    self.out.failed.push(format!("{at}: a closure over {n} values, of a word that has {}", callee.frees.len()));
                    return Err(());
                }
                let mut vals = Vec::new();
                for _ in 0..n {
                    vals.push(self.pop(s, at)?);
                }
                vals.reverse();
                if name == "nclosure" {
                    self.out.stopped = Some("nclosure (the native convention)".into());
                    return Err(());
                }
                // Of a word at several signatures (`Cert::variants`): those
                // whose free values' types these fit. A lambda inside an
                // `allof`'s, made under one member, is of that member's; an
                // `allof`'s own, of every member's.
                let mut callee = callee;
                if !callee.variants.is_empty() {
                    let mut kept = Vec::new();
                    for var in &callee.variants {
                        if vals.iter().zip(&var.frees).all(|(v, t)| v.term == Term::Lit(Value::FALSE) || self.fits(v, *t) == Some(true)) {
                            kept.push(var.clone());
                        }
                    }
                    let Some(first) = kept.first().cloned() else {
                        self.out.failed.push(format!("{at}: a closure over values that no signature of its word takes"));
                        return Err(());
                    };
                    callee = Cert { variants: if kept.len() > 1 { kept } else { Vec::new() }, ..first };
                }
                let made = self.fresh();
                let owed = self.free_claims(&callee);
                for (j, (v, t)) in vals.iter().zip(&callee.frees).enumerate() {
                    // A placeholder, `#f` where it does not fit: the free
                    // value is owed, to be given before the closure is used.
                    if v.term == Term::Lit(Value::FALSE) && self.fits(v, *t) != Some(true) {
                        s.pending.push((made.clone(), j, *t, owed.iter().filter(|(k, _)| *k == j).copied().collect()));
                    } else {
                        self.holds(v, *t, at);
                        self.shown_free(v, j, &owed, at);
                    }
                }
                let ty = self.subr_of(&callee);
                self.closures_made.push((made.clone(), w, vals));
                self.push_made(s, ty, Some(made));
            }
            "call" | "tcall" | "tailcall" | "ttailcall" => {
                let n = ops[0].as_fixnum() as usize;
                let f = self.pop(s, at)?;
                let mut args = Vec::new();
                for _ in 0..n {
                    args.push(self.pop(s, at)?);
                }
                args.reverse();
                // A polymorphic callee, instantiated as the certificate says:
                // its binders, outermost first, substituted.
                let callee: Option<Ty> = match (self.ty_of(&f), cert.ops.iter().find(|(k, op, _)| *k == here && op == "%call")) {
                    (Some(Ty::Poly { .. }), Some((_, _, inst))) => {
                        let t = f.ty.expect("known");
                        let (kinds, inner) = self.c.binders_of(t);
                        if kinds.len() != inst.len() {
                            self.out.failed.push(format!("{at}: a callee of {} binders, instantiated at {}", kinds.len(), inst.len()));
                            return Err(());
                        }
                        let map: HashMap<crate::ast::DVar, crate::ast::D> = kinds.iter().zip(inst.iter().cloned()).map(|((v, k), d)| (*v, self.c.d_as_kind(d, *k))).collect();
                        let t = self.c.subst(inner, &map);
                        let t = self.c.spin_for_cyclic(inner, t, &map);
                        Some(self.c.arena.get(self.c.arena.resolve(t)).clone())
                    }
                    (t, _) => t,
                };
                // Its specification: its `requires` owed here, its `ensures`
                // known after (§8 of the note).
                let spec = match &callee {
                    Some(Ty::Subr { spec, .. }) => spec.clone(),
                    _ => None,
                };
                let (params, result, effect) = match callee {
                    // A `vsubr`: as many values as it is called with, each
                    // its element type.
                    Some(Ty::Named { which: 0, args: ds }) if matches!(&ds[..], [crate::ast::D::Effect(_), crate::ast::D::Type(_), crate::ast::D::Type(_)]) => {
                        let [crate::ast::D::Effect(e), crate::ast::D::Type(elem), crate::ast::D::Type(r)] = &ds[..] else { unreachable!() };
                        (vec![*elem; n], *r, e.clone())
                    }
                    Some(t) if t.as_subr().is_some() => {
                        let (effect, params, result) = t.as_subr().expect("a subroutine");
                        (params, result, effect)
                    }
                    // An `allof`'s (`logical-types.md` §8.5, rule 4): every
                    // member its arguments' types fit; the meet of their
                    // results, the least of their latent effects if one is,
                    // else the first's, as the checkers have it.
                    Some(Ty::AllOf(ms)) => {
                        let mut fits = Vec::new();
                        for m in &ms {
                            let Some((latent, ps, r)) = self.c.arena.get(*m).as_subr() else { continue };
                            if ps.len() == n && args.iter().zip(&ps).all(|(a, p)| self.fits(a, *p) == Some(true)) {
                                fits.push((ps, r, latent));
                            }
                        }
                        // None fits whole: rule 5, an argument of a union taken
                        // as each member in turn, each fitting some member; the
                        // result their results' union.
                        if fits.is_empty()
                            && let Some((ps, r, l)) = self.allof_split(&ms, &args)
                        {
                            fits.push((ps, r, l));
                        }
                        let Some((ps0, r0, l0)) = fits.first().cloned() else {
                            self.out.failed.push(format!("{at}: a call that fits no member of {}", self.show(f.ty.expect("known"))));
                            return Err(());
                        };
                        let mut fresh = Vec::new();
                        for (_, _, l) in &fits {
                            for a in &l.0 {
                                if let crate::ast::Atom::Alloc(r) = a
                                    && !matches!(r, crate::ast::Region::Frozen(..))
                                    && !fresh.contains(r)
                                {
                                    fresh.push(*r);
                                }
                            }
                        }
                        let mut result = r0;
                        for (_, r, _) in &fits[1..] {
                            match self.c.meet(result, *r, &fresh) {
                                Ok(met) => result = met,
                                Err(_) => {
                                    self.out.failed.push(format!("{at}: a call whose members' results have no meet"));
                                    return Err(());
                                }
                            }
                        }
                        let latent = fits.iter().map(|(_, _, l)| l).find(|l| fits.iter().all(|(_, _, o)| self.c.effect_le(l, o))).unwrap_or(&l0).clone();
                        // Fitting whole, and by rule 5 too, of a result within
                        // the whole's and an effect within its: the closer, as
                        // the checkers take it where the whole's is not what
                        // is expected (an `(anyof expr op)` swapped, an
                        // `(anyof expr op)`, not an `sexp`).
                        match self.allof_split(&ms, &args) {
                            Some((ps, r, l)) if r != result && self.c.subtype(r, result) && self.c.effect_le(&l, &latent) => (ps, r, l),
                            _ => (ps0, result, latent),
                        }
                    }
                    Some(Ty::Poly { .. }) => {
                        self.out.stopped = Some("a call of a polymorphic value: no instantiation in the certificate yet".into());
                        return Err(());
                    }
                    Some(_) => {
                        let msg = format!("{at}: a call of {}, not a procedure", self.show(f.ty.expect("known")));
                        self.out.failed.push(msg);
                        return Err(());
                    }
                    None => {
                        self.out.open.push(format!("{at}: a call of a value of no known type"));
                        if name.ends_with("tailcall") {
                            return Ok(None);
                        }
                        self.push_made(s, None, None);
                        return Ok(Some(s.clone()));
                    }
                };
                if params.len() != n {
                    self.out.failed.push(format!("{at}: {n} arguments to a procedure of {}", params.len()));
                    return Err(());
                }
                // A dependent procedure's: each `(select $k t)` the abstract
                // type of argument `k`'s module.
                let arg_types: Vec<TyId> = args.iter().map(|a| a.ty.unwrap_or(self.c.void)).collect();
                let mut given = self.selects(&arg_types);
                // Each abstract type the argument's own module type binds, as
                // a member read from the argument has it (`unpack`): the
                // callee takes its parameter for that type's module (`word`),
                // so it is that type only of the module it names.
                for ((k, path, _), t) in given.iter_mut() {
                    if path.is_empty() && matches!(self.c.arena.get(self.c.arena.resolve(*t)), Ty::Var(_)) {
                        *t = self.unpack(&args[*k], *t);
                    }
                }
                let params: Vec<TyId> = params.iter().map(|p| self.c.instantiate_params(*p, &given)).collect();
                let result = self.c.instantiate_params(result, &given);
                for (a, p) in args.iter().zip(&params) {
                    self.holds(a, *p, at);
                }
                self.effect = self.effect.union(&effect);
                let terms: Vec<Term> = args.iter().map(|a| a.term.clone()).collect();
                // A global's call, by its name (its cell's). Of a logic
                // function (`Checker::logic_effect`, of an `int`, `nat` or `bool`: what a
                // specification may call, `specs::spec_call`), its value is
                // the term a specification names it by, so that what is
                // known of one is known of the other.
                let global = match &f.term {
                    Term::App("global", g) => match &g[..] {
                        [Term::Lit(g), ..] => global_name(self.c, self.heap, *g),
                        _ => None,
                    },
                    _ => None,
                };
                let logical = self.c.logic_effect(&effect) && (self.c.is_bool(result) || self.c.is_int(result));
                // A generative type's conversion, by its global: the value it
                // is given, at another type.
                let made = match &global {
                    Some(g) if terms.len() == 1 && self.c.is_conversion(*g) && !self.certs.redefined.contains(g) => terms[0].clone(),
                    Some(g) if logical => Term::Call(self.called(*g), terms.clone()),
                    _ => self.fresh(),
                };
                self.written += usize::from(!returns_once(&effect));
                let mut after = s.clone();
                if let Some(g) = &global {
                    self.out.calls.push((made.clone(), self.c.name(*g).to_string(), terms.clone()));
                }
                self.wrote(&mut after, &effect);
                self.logged = true;
                if let Some(spec) = &spec {
                    let given: Vec<V> = args.iter().zip(&params).map(|(a, p)| V::new(a.term.clone(), Some(*p))).collect();
                    let goal = self.instance(&spec.requires, &given, None, s, s);
                    self.prove(s, &goal, &format!("{at}: the callee's requires"));
                    if returns_once(&effect) {
                        let known = self.instance(&spec.ensures, &given, Some(&made), s, &after);
                        after.props.push(known);
                    }
                    self.latent(&made, spec, &args);
                }
                if name.ends_with("tailcall") {
                    let called = self.returned(&V::new(made.clone(), Some(result)), at)?;
                    match cert.result {
                        Some(want) => self.holds(&called, want, at),
                        None => self.out.failed.push(format!("{at}: a tail call from a word with no result")),
                    }
                    // Its result is the word's: what is known after the
                    // call must entail the word's `ensures`.
                    if let Some(own) = &cert.spec {
                        let goal = self.instance(&own.ensures, &entry.stack, Some(&made), entry, &after);
                        self.prove(&after, &goal, &format!("{at}: the ensures, by a tail call"));
                    }
                    return Ok(None);
                }
                *s = after;
                self.push_made(s, Some(result), Some(made));
            }
            "return" => {
                let r = self.pop(s, at)?;
                let r = self.returned(&r, at)?;
                match cert.result {
                    Some(want) => self.holds(&r, want, at),
                    None => self.out.failed.push(format!("{at}: a return from a word with no result")),
                }
                if let Some(spec) = &cert.spec {
                    let goal = self.instance(&spec.ensures, &entry.stack, Some(&r.term), entry, s);
                    self.prove(s, &goal, &format!("{at}: the ensures"));
                }
                return Ok(None);
            }
            "exit" => return Ok(None),
            // `( tag handler thunk -- r )`: the tag's type says the rest.
            "prompt" => {
                let (thunk, handler, tag) = (self.pop(s, at)?, self.pop(s, at)?, self.pop(s, at)?);
                // A `prompt-tag`'s bound on what the body does; an escape-only
                // tag's, none (`ESCAPE_TAG`), as `synth_prompt` has them.
                let (answer, payload, bound) = match self.ty_of(&tag) {
                    Some(Ty::PromptTag { answer, payload, effect, region }) => (answer, payload, Some((effect, region))),
                    Some(Ty::Named { which: crate::check::ESCAPE_TAG_INDEX, args }) => match args[..] {
                        [crate::ast::D::Type(a), crate::ast::D::Type(h), _] => (a, h, None),
                        _ => unreachable!("an escape tag's three descriptions"),
                    },
                    _ => {
                        self.out.stopped = Some("a prompt whose tag's type is not known".into());
                        return Err(());
                    }
                };
                let subr = |me: &Self, v: &V| v.ty.and_then(|t| me.c.arena.get(me.c.arena.resolve(t)).as_subr());
                match (subr(self, &thunk), subr(self, &handler)) {
                    (Some((te, tps, tr)), Some((he, hps, hr))) if tps.is_empty() && hps.len() == 1 => {
                        for (r, what) in [(tr, "the prompt's thunk's result"), (hr, "its handler's result")] {
                            self.holds(&V::new(Term::App("result", Vec::new()), Some(r)), answer, &format!("{at}: {what}"));
                        }
                        self.holds(&V::new(Term::App("payload", Vec::new()), Some(payload)), hps[0], &format!("{at}: the handler's parameter"));
                        // What the body does, within the tag's bound and its
                        // own transfers of control, as `synth_prompt` checks
                        // it; the prompt's effect, the body's and the
                        // handler's, its own transfers dropped where nothing
                        // but the tag reaches its region (`prompt_delimits`).
                        let mut te = te;
                        if let Some((bound, r)) = &bound {
                            let own = Effect([crate::ast::Atom::Goto(*r), crate::ast::Atom::Comefrom(*r)].into_iter().collect());
                            let beyond = Effect(te.0.iter().copied().filter(|a| !self.c.effect_le(&Effect::atom(*a), bound) && !own.0.contains(a)).collect());
                            if !beyond.is_pure() {
                                self.out.failed.push(format!("{at}: the prompt's body does {}, beyond its tag's {}", self.c.show_effect(&beyond), self.c.show_effect(bound)));
                            }
                            if self.prompt_delimits(&thunk, &tag, *r) {
                                te = Effect(te.0.iter().copied().filter(|a| !own.0.contains(a)).collect());
                            }
                        }
                        self.effect = self.effect.union(&te).union(&he);
                    }
                    _ => {
                        self.out.failed.push(format!("{at}: a prompt's thunk or handler is no procedure of the arity it must be"));
                        return Err(());
                    }
                }
                self.push_made(s, Some(answer), None);
            }
            "branch" | "0branch" => {
                let to = (here as i64 + 2 + ops[0].as_fixnum()) as usize;
                let (taken, rest) = if name == "branch" {
                    (s.clone(), None)
                } else {
                    let flag = self.pop(s, at)?;
                    let (mut no, mut yes) = (s.clone(), s.clone());
                    self.narrow(&flag.term, false, &mut no);
                    self.narrow(&flag.term, true, &mut yes);
                    // Each way knows its condition (taken: the flag `#f`).
                    let cond = prop_of(&flag.term);
                    no.props.push(Formula::Not(Box::new(cond.clone())));
                    yes.props.push(cond);
                    // A way the tests show is never taken: not followed.
                    if self.unreached(&no) {
                        return Ok((!self.unreached(&yes)).then_some(yes));
                    }
                    (no, (!self.unreached(&yes)).then_some(yes))
                };
                if to <= here {
                    // A loop: back to the start, whose assertion is the
                    // signature's precondition, the invariant.
                    if to != 0 || taken.stack.len() != entry.stack.len() {
                        self.out.failed.push(format!("{at}: a branch back to cell {to}, not a loop's start"));
                        return Err(());
                    }
                    for (v, t) in taken.stack.iter().zip(&cert.params) {
                        self.holds(v, *t, at);
                    }
                    // A self tail call, made a jump: its `requires`, of the
                    // values it passes, and its `ensures`, of them, entailing
                    // the word's, of any result (Hoare's loop rule).
                    if let Some(spec) = &cert.spec {
                        let args: Vec<V> = taken.stack.iter().zip(&cert.params).map(|(v, t)| V::new(v.term.clone(), Some(*t))).collect();
                        let goal = self.instance(&spec.requires, &args, None, &taken, &taken);
                        self.prove(&taken, &goal, &format!("{at}: the loop's requires"));
                        let r = self.fresh();
                        let mut after = taken.clone();
                        // The rest of the loop may write what the word may.
                        self.wrote(&mut after, cert.effect.as_ref().unwrap_or(&Effect::pure()));
                        let known = self.instance(&spec.ensures, &args, Some(&r), &taken, &after);
                        after.props.push(known);
                        let goal = self.instance(&spec.ensures, &entry.stack, Some(&r), entry, &after);
                        self.prove(&after, &goal, &format!("{at}: the loop's ensures"));
                    }
                } else {
                    waiting.entry(to).or_default().push(taken);
                }
                return Ok(rest);
            }
            "field!" => {
                // ( x obj k -- ), `k` a literal.
                let (k, o, x) = (self.pop(s, at)?, self.pop(s, at)?, self.pop(s, at)?);
                let Term::Lit(k) = k.term else {
                    self.out.stopped = Some("field! at a field not known".into());
                    return Err(());
                };
                let k = k.as_fixnum() as usize;
                // A closure's free value owed: given.
                if let Some(i) = s.pending.iter().position(|(c, j, ..)| *c == o.term && CLOSURE_FREE0 + *j == k) {
                    let (_, j, t, owed) = s.pending.remove(i);
                    self.holds(&x, t, at);
                    self.shown_free(&x, j, &owed, at);
                    return Ok(Some(s.clone()));
                }
                match self.ty_of(&o) {
                    Some(Ty::Ref(t, r)) if k == 2 => {
                        self.holds(&x, t, at);
                        self.stored.push((("field", vec![Term::Lit(Value::fixnum(2)), o.term.clone()], r), x.term.clone(), t));
                        self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Write(r)));
                    }
                    Some(Ty::Bloblet { fields, region }) if !region.is_frozen() && k >= 2 && k - 2 < fields.len() => {
                        self.holds(&x, fields[k - 2], at);
                        self.stored.push((("field", vec![Term::Lit(Value::fixnum(k as i64)), o.term.clone()], region), x.term.clone(), fields[k - 2]));
                        self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Write(region)));
                    }
                    _ => {
                        self.out.stopped = Some("field! of what it does not know".into());
                        return Err(());
                    }
                }
            }
            "prim" if cert.ops.iter().any(|(k, op, _)| *k == here && op == "%make") => {
                let Some((_, _, ds)) = cert.ops.iter().find(|(k, op, _)| *k == here && op == "%make") else { unreachable!() };
                // Made as `own` (a module's own type), taken as `t`.
                let (t, own) = match &ds[..] {
                    [crate::ast::D::Type(t)] => (*t, *t),
                    [crate::ast::D::Type(t), crate::ast::D::Type(own)] => (*t, *own),
                    _ => {
                        self.out.failed.push(format!("{at}: data made of no type"));
                        return Err(());
                    }
                };
                let pname = fixpt_runtime::PRIMITIVES.get(ops[0].as_fixnum() as usize).map_or("?", |d| d.name);
                let n = ops[1].as_fixnum() as usize;
                if !matches!(pname, "%make-frozen" | "%make-bloblet" | "%region-make-bloblet" | "%region-make-frozen") || n == 0 {
                    self.out.failed.push(format!("{at}: data said made by {pname}"));
                    return Err(());
                }
                let mut vals = Vec::new();
                for _ in 0..n {
                    vals.push(self.pop(s, at)?);
                }
                vals.reverse();
                // Made in a place (`placing-in`'s, `( place kind v … -- d )`):
                // at that place's frozen data, as `Checker::synth_placed`
                // types it, the place allocated in; then made as in the heap.
                if pname == "%region-make-frozen" {
                    let place = vals.remove(0);
                    let Some(Ty::Place(g)) = self.ty_of(&place) else {
                        self.out.failed.push(format!("{at}: data placed in no place"));
                        return Err(());
                    };
                    let to = match g {
                        crate::ast::Region::Var(p) => crate::ast::Region::Frozen(Some(p), true),
                        _ => crate::ast::Region::DATA,
                    };
                    match self.c.arena.get(self.c.arena.resolve(t)) {
                        Ty::Sum(_, r) | Ty::Product(_, r) if *r == to => {}
                        _ => {
                            self.out.failed.push(format!("{at}: data placed as a {}", self.show(t)));
                            return Err(());
                        }
                    }
                    self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Alloc(g)));
                }
                if matches!(self.c.arena.get(self.c.arena.resolve(own)), Ty::Bloblet { .. }) {
                    return self.bloblet_made(&vals, own, at).map(|()| {
                        self.push_made(s, Some(own), None);
                        Some(s.clone())
                    });
                }
                let kind = vals.remove(0);
                // Made where a union was expected: as its one member of the
                // shape made, a product or a sum, if one alone is.
                let own = match self.c.arena.get(self.c.arena.resolve(own)).clone() {
                    Ty::Union(ms) => {
                        let shaped = |me: &Self, m: &TyId| match (&kind.term, me.c.arena.get(me.c.arena.resolve(*m))) {
                            (Term::Lit(k), Ty::Product(..)) => *k == Value::fixnum(37),
                            (Term::Lit(k), Ty::Sum(..)) => *k == Value::fixnum(36),
                            _ => false,
                        };
                        let found: Vec<TyId> = ms.iter().copied().filter(|m| shaped(self, m)).collect();
                        // Of several sums, their one sum (`Checker::sum_head`).
                        match found[..] {
                            [m] => m,
                            [_, _, ..] if matches!(self.c.arena.get(self.c.arena.resolve(found[0])), Ty::Sum(..)) => self.c.sums_joined_raw(&found).unwrap_or(own),
                            _ => own,
                        }
                    }
                    _ => own,
                };
                // A generative datatype's value, made by its constructor: one
                // of its variants.
                let view = self.c.datatype_view(own).unwrap_or(own);
                let fields: Option<Vec<TyId>> = match (&kind.term, self.c.arena.get(self.c.arena.resolve(view)).clone()) {
                    (Term::Lit(k), Ty::Product(labels, _)) if *k == Value::fixnum(37) => Some(labels.iter().map(|(_, t)| *t).collect()),
                    // A module's values, as the type made lists them: its
                    // items' product (an `include`'s value the module
                    // included), or its own, picked from that by the paths
                    // checking found, each value checked here as it is.
                    (Term::Lit(k), Ty::Module { vals: vs, .. }) if *k == Value::fixnum(37) => Some(vs.iter().map(|(_, t)| *t).collect()),
                    // A sum: its tag, a literal symbol, names an arm, whose
                    // type the value must be.
                    (Term::Lit(k), Ty::Sum(arms, _)) if *k == Value::fixnum(36) && vals.len() == 2 => match vals[0].term {
                        Term::Lit(tag) if self.heap.is_a(tag, ObjType::Symbol) => {
                            let name = self.heap.symbol_name(tag);
                            arms.iter().find(|(l, _)| self.c.interner.name(*l) == name).map(|(_, a)| vec![self.c.symbol, *a])
                        }
                        _ => None,
                    },
                    _ => None,
                };
                // Its layout: its own type's, or, a module checked against a
                // type of fewer values (width), that type's, picked into.
                let (fields, layout) = match fields.filter(|f| f.len() == vals.len()) {
                    Some(f) => (f, own),
                    None => match self.c.arena.get(self.c.arena.resolve(t)).clone() {
                        Ty::Module { vals: vs, .. } if vs.len() == vals.len() && own != t => (vs.iter().map(|(_, t)| *t).collect(), t),
                        _ => {
                            let msg = format!("{at}: {} values made a {}", vals.len(), self.show(own));
                            self.out.failed.push(msg);
                            return Err(());
                        }
                    },
                };
                // A dependent module type's, made: each member's type a later
                // one names the value's own there (`members_given`).
                // And made of values whose types tie a member's abstract type
                // to another's type (an item over an earlier one, `base..t`):
                // of those types, which each value is checked within its
                // field's, so the tie is kept (`linked`).
                let mut linked = None;
                let (fields, own) = match self.c.arena.get(self.c.arena.resolve(layout)).clone() {
                    Ty::Module { abs, descs, vals: ov } if ov.len() == vals.len() => {
                        let given: Vec<(Sym, TyId)> = ov.iter().zip(&vals).map(|((n, f), v)| (*n, v.ty.unwrap_or(*f))).collect();
                        let sv = self.c.arena.ty(Ty::Module { abs, descs, vals: given });
                        if vals.iter().all(|v| v.ty.is_some()) && self.ties_members(sv) {
                            linked = Some(sv);
                        }
                        match self.members_given(sv, layout) {
                            Some((_, o)) => match self.c.arena.get(self.c.arena.resolve(o)).clone() {
                                Ty::Module { vals: ov2, .. } => (ov2.iter().map(|(_, t)| *t).collect(), if layout == own { o } else { own }),
                                _ => (fields, own),
                            },
                            None => (fields, own),
                        }
                    }
                    _ => (fields, own),
                };
                // Each value at its field's type, its packed abstract types
                // their witnesses.
                let mut packs: HashMap<crate::ast::DVar, crate::ast::D> =
                    cert.packs.iter().filter(|(k, _)| *k == here).flat_map(|(_, ps)| ps.iter().map(|(w, x)| (*w, crate::ast::D::Type(*x)))).collect();
                self.packs_unpacked(&vals, layout, &mut packs);
                self.packs_matched(&vals, &fields, layout, &mut packs);
                if let ([tag, value], Ty::Named { which, .. }) = (&vals[..], self.c.arena.get(self.c.arena.resolve(own))) {
                    // Of a tag not known, each variant's.
                    let known = match tag.term {
                        Term::Lit(l) if self.heap.is_a(l, ObjType::Symbol) => Some(self.heap.symbol_name(l)),
                        _ => None,
                    };
                    let of = self.c.generatives[*which as usize].invariants.iter().map(|(tag, _)| *tag);
                    let tags: Vec<Sym> = of.filter(|t| known.as_ref().is_none_or(|k| *k == self.c.interner.name(*t))).collect();
                    for tag in tags {
                        self.invariant_owed(s, own, tag, value, at);
                    }
                }
                for (v, f) in vals.iter().zip(&fields) {
                    let f = if packs.is_empty() { *f } else { self.c.subst(*f, &packs) };
                    self.holds(v, f, at);
                }
                let terms: Vec<Term> = vals.iter().map(|v| v.term.clone()).collect();
                if layout == t {
                    self.push_made(s, Some(linked.unwrap_or(t)), None);
                    self.made_of.push((s.stack.last().expect("pushed").term.clone(), terms));
                    // Its abstract types, each at its witness: the packed
                    // type, or, none packed, the very variable its values
                    // were checked at.
                    let made = s.stack.last().expect("pushed").term.clone();
                    if let Ty::Module { abs, .. } = self.c.arena.get(self.c.arena.resolve(t)).clone() {
                        for (_, w) in abs {
                            let itself = match packs.get(&w) {
                                None => true,
                                Some(crate::ast::D::Type(x) | crate::ast::D::Fun(x)) => matches!(self.c.arena.get(self.c.arena.resolve(*x)), Ty::Var(v) if *v == w),
                                Some(_) => false,
                            };
                            if itself {
                                self.witnesses.push((made.clone(), w));
                            } else {
                                match self.claimed.iter_mut().find(|(x, _)| *x == w) {
                                    Some((_, owner)) => *owner = None,
                                    None => self.claimed.push((w, Some(made.clone()))),
                                }
                            }
                        }
                    }
                    return Ok(Some(s.clone()));
                }
                // Made as its own type (or the values picked), which must be
                // within the one it is taken as: module subtyping, which
                // packs an abstract type with the type the module gives it
                // (`counter..t` for `t`).
                if own != t {
                    let made = V::new(Term::Made(0), Some(linked.unwrap_or(own)));
                    self.holds(&made, t, at);
                }
                self.push_made(s, Some(t), None);
                self.made_of.push((s.stack.last().expect("pushed").term.clone(), terms));
            }
            "prim" | "cons" | "abort" | "callcc" | "callcomp" | "callone" | "withmark" | "withmark-tail" | "firstmark" | "currentmarks" | "marksof"
                if cert.ops.iter().any(|(k, op, _)| *k == here && !marker(op)) =>
            {
                let (_, op, inst) = cert.ops.iter().find(|(k, op, _)| *k == here && !marker(op)).expect("found").clone();
                let pname = match name {
                    "prim" => fixpt_runtime::PRIMITIVES.get(ops[0].as_fixnum() as usize).map_or("?", |d| d.name),
                    other => other,
                };
                // The cell must run the operation, as the compilers' table
                // has it (`lower::STANDARD`; the few the compiler runs by
                // their own names; and control, each its routine,
                // `Compiler::standard_on`).
                let runs = pname == op
                    || crate::cellular::standard_primitive(&op) == Some(pname)
                    || matches!(
                        (op.as_str(), pname),
                        ("new", "%make-box")
                            | ("char->string", "string")
                            | ("abort-current-continuation" | "escape", "abort")
                            | ("cwcc", "callcc")
                            | ("call-with-composable-continuation", "callcomp")
                            | ("call-with-oneshot-continuation", "callone")
                            | ("with-mark", "withmark" | "withmark-tail")
                            | ("first-mark", "firstmark")
                            | ("current-marks", "currentmarks")
                            | ("marks-of", "marksof")
                            // A `tagcase` on a lookup reads the entry, taken
                            // here as the sum (`TODO.md` §324).
                            | ("mapping-lookup", "%fx26-mapping-entry")
                            // A value materialized (`TODO.md` §360): its
                            // datum (`op_type`).
                            | ("%materialize", "%fx26-identity-of")
                    );
                if !runs {
                    self.out.failed.push(format!("{at}: said to run `{op}`, and runs {pname}"));
                    return Err(());
                }
                // A routine takes as many values as the operation has
                // parameters; `prim` says how many, `cons` two.
                let n = match name {
                    "prim" => ops[1].as_fixnum() as usize,
                    "cons" => 2,
                    _ => match self.op_type(&op, &inst, 0, cert.own_ops.contains(&here)) {
                        Some((params, _, _)) => params.len(),
                        None => 0,
                    },
                };
                // `(certify-length v k)`: `v` as the `nlist` of length `k` a
                // test of its length has just found it (`narrow`'s
                // `Prop::Length`), its region acyclic, as the checker types it
                // (`synth_app`); at run time, `v`.
                if op == "certify-length" && n == 2 {
                    let (k, v) = (self.pop(s, at)?, self.pop(s, at)?);
                    let found = match (self.ty_of(&v), self.size_of(&k)) {
                        (Some(Ty::NList { elem, size, region }), Some(n)) if size == n => Some((elem, size, region)),
                        _ => None,
                    };
                    let Some((elem, size, region)) = found else {
                        self.out.failed.push(format!("{at}: a length certified that no test found"));
                        return Err(());
                    };
                    let region = match region {
                        crate::ast::Region::Frozen(p, _) => crate::ast::Region::Frozen(p, true),
                        r => r,
                    };
                    let t = self.c.arena.ty(Ty::NList { elem, size, region });
                    self.push_made(s, Some(t), Some(v.term));
                    return Ok(Some(s.clone()));
                }
                let Some((params, result, effect)) = self.op_type(&op, &inst, n, cert.own_ops.contains(&here)) else {
                    self.out.stopped = Some(format!("`{op}`: its type, instantiated"));
                    return Err(());
                };
                if params.len() != n {
                    self.out.failed.push(format!("{at}: `{op}` with {n} values, of {}", params.len()));
                    return Err(());
                }
                let mut args = Vec::new();
                for _ in 0..n {
                    args.push(self.pop(s, at)?);
                }
                args.reverse();
                for (a, p) in args.iter().zip(&params) {
                    self.holds(a, *p, at);
                }
                self.effect = self.effect.union(&effect);
                // In tail position: its result is the word's.
                if name == "withmark-tail" {
                    match cert.result {
                        Some(want) => self.holds(&V::new(Term::App("with-mark", Vec::new()), Some(result)), want, at),
                        None => self.out.failed.push(format!("{at}: a tail call from a word with no result")),
                    }
                    return Ok(None);
                }
                let terms: Vec<Term> = args.iter().map(|a| a.term.clone()).collect();
                // `cons` onto a `nlist` (instantiated so by the checkers' rule
                // for it): a `nlist` one longer.
                let result = match self.c.arena.get(self.c.arena.resolve(result)).clone() {
                    Ty::Pair(a, b, r, _) if op == "cons" || op == "rcons" => match self.c.arena.get(self.c.arena.resolve(b)).clone() {
                        Ty::NList { elem, size, region } if region == r && elem == a => self.c.arena.ty(Ty::NList { elem, size: size.plus(1), region }),
                        _ => result,
                    },
                    _ => result,
                };
                let vals = args;
                // A product, a term of the logic's.
                self.written += usize::from(!returns_once(&effect));
                let made = if op == "*" && terms.len() == 2 { Term::App("*", terms.clone()) } else { self.fresh() };
                // Mutable data made or written, what it then holds.
                match (op.as_str(), self.c.arena.get(self.c.arena.resolve(result)).clone(), vals.first().and_then(|v| self.ty_of(v))) {
                    ("new", Ty::Ref(t, r), _) => self.stored.push((("field", vec![Term::Lit(Value::fixnum(2)), made.clone()], r), terms[0].clone(), t)),
                    ("cons", Ty::Pair(a, d, r, _), _) if !r.is_frozen() => {
                        self.stored.push((("car", vec![made.clone()], r), terms[0].clone(), a));
                        self.stored.push((("cdr", vec![made.clone()], r), terms[1].clone(), d));
                    }
                    ("set-car!", _, Some(Ty::Pair(t, _, r, _) | Ty::NList { elem: t, region: r, .. })) => {
                        self.stored.push((("car", vec![terms[0].clone()], r), terms[1].clone(), t));
                    }
                    // The rest of a counted list, no field `agree` tells of.
                    ("set-cdr!", _, Some(Ty::Pair(_, t, r, _) | Ty::NList { elem: t, region: r, .. })) => {
                        self.stored.push((("cdr", vec![terms[0].clone()], r), terms[1].clone(), t));
                    }
                    _ => {}
                }
                let frozen = matches!(self.c.arena.get(self.c.arena.resolve(result)), Ty::Pair(_, _, r, _) | Ty::NList { region: r, .. } if r.is_frozen());
                if op == "cons" && terms.len() == 2 && frozen {
                    self.out.conses.push((made.clone(), terms[0].clone(), terms[1].clone()));
                }
                // Its `ensures`, assumed after it (the call rule), and what a
                // branch on it learns.
                if let Some(spec) = self.op_spec(&op) {
                    // Its `requires` owed here (`assert`'s), then its `ensures`.
                    let goal = self.instance(&spec.requires, &vals, None, s, s);
                    self.prove(s, &goal, &format!("{at}: `{op}`'s requires"));
                    if returns_once(&effect) {
                        let known = self.instance(&spec.ensures, &vals, Some(&made), s, s);
                        s.props.push(known);
                    }
                    self.latent(&made, &spec, &vals);
                }
                self.push_made(s, Some(result), Some(made));
            }
            "prim" => {
                let p = ops[0].as_fixnum() as usize;
                let pname = fixpt_runtime::PRIMITIVES.get(p).map_or("?", |d| d.name);
                match pname {
                    // An arena or a reap entered: its place, the region
                    // open innermost.
                    "%region-enter" | "%reap-enter" => match self.frames.last() {
                        Some((r, form, _)) if form.enter() == Some(pname) => {
                            let place = self.c.arena.ty(Ty::Place(crate::ast::Region::Var(*r)));
                            self.push_made(s, Some(place), None);
                        }
                        _ => {
                            self.out.failed.push(format!("{at}: {pname} where no such region opens"));
                            return Err(());
                        }
                    },
                    // A procedure converted to a convention (`( p k -- p' )`,
                    // `k` its arity times `convert::ARITY`, and what it is
                    // made, `fixpt_runtime::runtime::convert`): the same
                    // procedure in that convention, as `Checker::conversion`
                    // types it.
                    "%fx26-convert" => {
                        use fixpt_runtime::runtime::convert;
                        let (k, f) = (self.pop(s, at)?, self.pop(s, at)?);
                        let a = convert::ARITY as i128;
                        let to = match constant(&k.term).map(|k| (k / a, (k % a) as i64)) {
                            Some((n, convert::CELLULAR | convert::HELD_TO_CELLULAR)) => (n, crate::ast::Conv::Cellular),
                            Some((n, convert::NATIVE | convert::HELD_TO_NATIVE)) => (n, crate::ast::Conv::Native),
                            Some((n, convert::HELD)) => (n, crate::ast::Conv::Held),
                            _ => {
                                self.out.failed.push(format!("{at}: a conversion to no convention"));
                                return Err(());
                            }
                        };
                        match self.ty_of(&f) {
                            Some(Ty::Subr { effect, params, result, spec, .. }) if params.len() as i128 == to.0 => {
                                let t = self.c.arena.ty(Ty::Subr { conv: to.1, effect, params, result, spec });
                                self.push_made(s, Some(t), None);
                            }
                            _ => {
                                self.out.failed.push(format!("{at}: a conversion of no procedure of {} arguments", to.0));
                                return Err(());
                            }
                        }
                    }
                    // An `rlambda`'s closure, made in a place: `( place fv … w
                    // -- c )`, as `closure`'s, its type's latent effect
                    // reading the place's region (calling it reads the
                    // closure), making it allocating there.
                    "%region-closure" => {
                        let n = ops[1].as_fixnum() as usize;
                        let w = self.pop(s, at)?;
                        let Term::Lit(word) = w.term else {
                            self.out.failed.push(format!("{at}: a region closure over no word"));
                            return Err(());
                        };
                        let Some(callee) = self.certs.words.get(&word.raw()).cloned() else {
                            self.out.stopped = Some("a closure over a word with no certificate".into());
                            return Err(());
                        };
                        let mut vals = Vec::new();
                        for _ in 0..n.saturating_sub(2) {
                            vals.push(self.pop(s, at)?);
                        }
                        vals.reverse();
                        let place = self.pop(s, at)?;
                        let Some(Ty::Place(region)) = self.ty_of(&place) else {
                            self.out.failed.push(format!("{at}: a region closure made in no place"));
                            return Err(());
                        };
                        if callee.frees.len() != vals.len() {
                            self.out.failed.push(format!("{at}: a closure over {} values, of a word that has {}", vals.len(), callee.frees.len()));
                            return Err(());
                        }
                        let made = self.fresh();
                        let owed = self.free_claims(&callee);
                        for (j, (v, t)) in vals.iter().zip(&callee.frees).enumerate() {
                            if v.term == Term::Lit(Value::FALSE) && self.fits(v, *t) != Some(true) {
                                s.pending.push((made.clone(), j, *t, owed.iter().filter(|(k, _)| *k == j).copied().collect()));
                            } else {
                                self.holds(v, *t, at);
                                self.shown_free(v, j, &owed, at);
                            }
                        }
                        let mut cert = callee.clone();
                        cert.effect = cert.effect.map(|e| e.union(&Effect::atom(crate::ast::Atom::Read(region))));
                        let ty = self.subr_of(&cert);
                        self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Alloc(region)));
                        self.region_closures.push(made.clone());
                        self.push_made(s, ty, Some(made));
                    }
                    // `( v place -- v )`: left, keeping the body's value.
                    "%region-exit" => {
                        let (v, place) = (self.pop(s, at)?, self.pop(s, at)?);
                        match (self.ty_of(&place), self.frames.last()) {
                            (Some(Ty::Place(crate::ast::Region::Var(g))), Some((r, _, _))) if g == *r => s.stack.push(v),
                            _ => {
                                self.out.failed.push(format!("{at}: %region-exit of no region open"));
                                return Err(());
                            }
                        }
                    }
                    // A list copied (`list`'s, `apply`'s): fresh, so of any
                    // region, and of elements of any type the original's
                    // are within, as the certificate says (`%copy`); the
                    // original read. A cyclic one is an error at run time.
                    "%fx26-list-copy" => {
                        let v = self.pop(s, at)?;
                        // Said as a list type, or as the `vsubr` it is given
                        // to, by its descriptions (`apply`'s): the list that
                        // one takes.
                        let said = cert.ops.iter().find(|(k, op, _)| *k == here && op == "%copy").map(|(_, _, ds)| ds.clone());
                        let want = match said.as_deref() {
                            Some([crate::ast::D::Type(t)]) => Some(*t),
                            Some(ds @ [_, _, _]) => {
                                let vsubr = self.c.arena.ty(Ty::Named { which: 0, args: ds.to_vec() });
                                unfolded(self.c, vsubr).and_then(|u| self.c.arena.get(u).as_subr()).and_then(|(_, ps, _)| ps.first().copied())
                            }
                            _ => None,
                        };
                        let parts = |me: &Self, t: TyId| match me.c.arena.get(me.c.arena.resolve(t)).clone() {
                            Ty::Pair(e, _, r, true) | Ty::NList { elem: e, region: r, .. } => Some((Some(e), r)),
                            Ty::Nil => Some((None, crate::ast::Region::Frozen(None, true))),
                            _ => None,
                        };
                        let (Some(want), Some((from, g))) = (want, v.ty.and_then(|t| parts(self, t))) else {
                            self.out.failed.push(format!("{at}: a list copied, of no list, or to no list type said"));
                            return Err(());
                        };
                        let Some((Some(to), r)) = parts(self, want) else {
                            self.out.failed.push(format!("{at}: a list copied to a {}", self.show(want)));
                            return Err(());
                        };
                        if let Some(from) = from {
                            self.holds(&V::new(Term::App("element", vec![v.term.clone()]), Some(from)), to, at);
                        }
                        self.reads(g);
                        if !r.is_frozen() {
                            self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Alloc(r)));
                        }
                        self.push_made(s, Some(want), None);
                    }
                    // `append`'s and `string-append`'s operations, of the list
                    // of their arguments: the lists' elements in one list,
                    // in the lists' region, each list but the last copied
                    // there; the strings', one string.
                    "%fx26-append-list" | "%fx26-string-append-list" => {
                        let v = self.pop(s, at)?;
                        let elem = |me: &Self, t: TyId| match me.c.arena.get(me.c.arena.resolve(t)).clone() {
                            Ty::Pair(e, _, r, true) | Ty::NList { elem: e, region: r, .. } => Some((Some(e), r)),
                            Ty::Nil => Some((None, crate::ast::Region::Frozen(None, true))),
                            _ => None,
                        };
                        let Some((each, q)) = v.ty.and_then(|t| elem(self, t)) else {
                            self.out.failed.push(format!("{at}: {pname} of no list"));
                            return Err(());
                        };
                        self.reads(q);
                        let string = self.c.string;
                        let made = if pname == "%fx26-string-append-list" {
                            if let Some(e) = each {
                                self.holds(&V::new(Term::App("element", vec![v.term.clone()]), Some(e)), string, at);
                            }
                            string
                        } else {
                            let Some((Some(_), r)) = each.and_then(|e| elem(self, e)) else {
                                self.out.failed.push(format!("{at}: {pname} of no list of lists"));
                                return Err(());
                            };
                            self.reads(r);
                            self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Alloc(r)));
                            each.expect("a list")
                        };
                        self.push_made(s, Some(made), None);
                    }
                    // A procedure of one list made a `vsubr`, which gives it
                    // the list of its arguments: `(vsubr e t r)` is
                    // `(subr e ((listof t acyclic)) r)`.
                    "%fx26-vlambda" => {
                        let v = self.pop(s, at)?;
                        // Over a polymorphic word (`list`'s): a `vsubr` under
                        // the same binders.
                        let mut levels = Vec::new();
                        let mut inner = v.ty;
                        while let Some(Ty::Poly { binders, body }) = inner.map(|t| self.c.arena.get(self.c.arena.resolve(t)).clone()) {
                            levels.push(binders);
                            inner = Some(body);
                        }
                        let parts = inner.and_then(|t| self.c.arena.get(self.c.arena.resolve(t)).as_subr()).and_then(|(e, ps, r)| match ps[..] {
                            [l] => match self.c.arena.get(self.c.arena.resolve(l)) {
                                Ty::Pair(t, ..) => Some((e, *t, r)),
                                _ => None,
                            },
                            _ => None,
                        });
                        let Some((e, t, r)) = parts else {
                            self.out.failed.push(format!("{at}: a vsubr made of no procedure of a list"));
                            return Err(());
                        };
                        let vsubr = self.c.arena.ty(Ty::Named { which: 0, args: vec![crate::ast::D::Effect(e), crate::ast::D::Type(t), crate::ast::D::Type(r)] });
                        let as_subr = unfolded(self.c, vsubr).expect("a vsubr");
                        self.holds(&V::new(v.term.clone(), inner), as_subr, at);
                        let made = levels.into_iter().rev().fold(vsubr, |body, binders| self.c.arena.ty(Ty::Poly { binders, body }));
                        self.push_made(s, Some(made), None);
                    }
                    _ => {
                        self.out.stopped = Some(format!("prim {pname}"));
                        return Err(());
                    }
                }
            }
            other => {
                self.out.stopped = Some(other.to_string());
                return Err(());
            }
        }
        Ok(Some(s.clone()))
    }

    /// Standard operation `op`'s type, its binders instantiated at `inst`,
    /// for a call of `n` values: its parameters, result and effect.
    /// What a branch on `made`, a call's result, learns of its arguments
    /// `args`, as the callee's `ensures` says (`specs::latent_facts`):
    /// narrowings, and size facts of the sizes they have here.
    fn latent(&mut self, made: &Term, spec: &crate::ast::Spec, args: &[V]) {
        let (then, els) = (crate::specs::latent_facts(&spec.ensures, true), crate::specs::latent_facts(&spec.ensures, false));
        if then.is_empty() && els.is_empty() {
            return;
        }
        let (yes, no) = (self.latent_sizes_of(&then, args), self.latent_sizes_of(&els, args));
        if !yes.is_empty() || !no.is_empty() {
            self.latent_sizes.push((made.clone(), yes, no));
        }
        self.proving.push((made.clone(), then, els, args.iter().map(|a| a.term.clone()).collect()));
    }

    /// The state after a step of effect `eff`: the paths' facts it may end
    /// ended, and what it wrote in the log.
    fn forget_paths(&mut self, s: &mut State, eff: &Effect) {
        if !std::mem::take(&mut self.logged) {
            self.wrote(s, eff);
        }
        // What it wrote itself, known.
        for (place, value, ty) in std::mem::take(&mut self.stored) {
            self.note_place(&place, Some(ty));
            let term = self.held_term(&s.log, &place);
            s.known.push((term, value));
        }
        let reads = &self.path_reads;
        s.paths.retain(|(t, _)| reads.iter().find(|(p, ..)| p == t).is_some_and(|(_, regions, _)| !self.c.path_killed(regions, eff)));
    }

    /// Whether module type `t` has a member whose abstract type another
    /// member's type mentions.
    fn ties_members(&self, t: TyId) -> bool {
        let Ty::Module { vals, .. } = self.c.arena.get(self.c.arena.resolve(t)) else { return false };
        vals.iter().enumerate().any(|(k, (_, m))| match self.c.arena.get(self.c.arena.resolve(*m)) {
            Ty::Module { abs, .. } => abs.iter().any(|(_, w)| vals.iter().enumerate().any(|(j, (_, y))| j != k && self.c.mentions_free_var(*y, *w))),
            _ => false,
        })
    }

    /// A value of module type `s` taken as of dependent module type `t`,
    /// whose members' types name earlier members' (`(select base t)`,
    /// `Ty::MemberSel`; or, closed, the earlier member's own abstract type's
    /// variable, `Checker::members_closed`): `t` with each the type the
    /// value's member of that name has, as its type says, and that member's
    /// abstract type so taken as that, transparent, in `s`. None if `t`
    /// names none.
    fn members_given(&mut self, s: TyId, t: TyId) -> Option<(TyId, TyId)> {
        let Ty::Module { abs: ta, descs: td, vals: tv } = self.c.arena.get(self.c.arena.resolve(t)).clone() else { return None };
        let mut named = Vec::new();
        let mut seen = crate::ast::TySet::default();
        for (_, x) in &tv {
            self.c.member_sels(*x, &mut seen, &mut named);
        }
        // Each member's abstract type another member's type mentions.
        let mut closed: Vec<(usize, Sym, crate::ast::DVar)> = Vec::new();
        for (k, (_, m)) in tv.iter().enumerate() {
            if let Ty::Module { abs, .. } = self.c.arena.get(self.c.arena.resolve(*m)).clone() {
                for (n, w) in abs {
                    if tv.iter().enumerate().any(|(j, (_, y))| j != k && self.c.mentions_free_var(*y, w)) {
                        closed.push((k, n, w));
                    }
                }
            }
        }
        if named.is_empty() && closed.is_empty() {
            return None;
        }
        let Ty::Module { abs, descs, vals: sv } = self.c.arena.get(self.c.arena.resolve(s)).clone() else { return None };
        let mut shown: Vec<(Sym, Sym)> = Vec::new();
        // The type the value's member `x` has as its `n`.
        let mut given = |me: &mut Self, x: Sym, n: Sym| -> Option<TyId> {
            let (_, m) = sv.iter().find(|(y, _)| *y == x)?;
            let Ty::Module { abs: ma, descs: md, .. } = me.c.arena.get(me.c.arena.resolve(*m)).clone() else { return None };
            match ma.iter().find(|(a, _)| *a == n) {
                Some((_, w)) => {
                    shown.push((x, n));
                    Some(me.c.arena.ty(Ty::Var(*w)))
                }
                None => Some(md.iter().find(|(a, _)| *a == n)?.1),
            }
        };
        let mut members: HashMap<(usize, Sym), TyId> = HashMap::default();
        for (k, n) in named {
            let x = tv.get(k)?.0;
            members.insert((k, n), given(self, x, n)?);
        }
        let mut vars: Vec<(usize, crate::ast::DVar, TyId)> = Vec::new();
        for (k, n, w) in closed {
            vars.push((k, w, given(self, tv[k].0, n)?));
        }
        let mut out = Vec::with_capacity(sv.len());
        for (y, m) in sv {
            let m = match self.c.arena.get(self.c.arena.resolve(m)).clone() {
                Ty::Module { abs: ma, descs: md, vals: mv } if shown.iter().any(|(x, _)| *x == y) => {
                    let (kept, moved): (Vec<_>, Vec<_>) = ma.into_iter().partition(|(a, _)| !shown.contains(&(y, *a)));
                    let mut md2: Vec<(Sym, TyId)> = moved.iter().map(|(a, w)| (*a, self.c.arena.ty(Ty::Var(*w)))).collect();
                    md2.extend(md);
                    self.c.arena.ty(Ty::Module { abs: kept, descs: md2, vals: mv })
                }
                _ => m,
            };
            out.push((y, m));
        }
        let s = self.c.arena.ty(Ty::Module { abs, descs, vals: out });
        // In each other member, the closed variables the value's types.
        let mut tv2 = Vec::with_capacity(tv.len());
        for (j, (y, m)) in tv.iter().enumerate() {
            let map: HashMap<crate::ast::DVar, crate::ast::D> = vars
                .iter()
                .filter(|(k, ..)| *k != j)
                .map(|(_, w, g)| (*w, if self.c.arena.dvar_kind(*w) == crate::ast::Kind::Type { crate::ast::D::Type(*g) } else { crate::ast::D::Fun(*g) }))
                .collect();
            let m = if map.is_empty() { *m } else { self.c.subst(*m, &map) };
            tv2.push((*y, self.c.instantiate_members(m, &members)));
        }
        let t = self.c.arena.ty(Ty::Module { abs: ta, descs: td, vals: tv2 });
        Some((s, t))
    }

    /// A value of type `vt` written to the binding of `anchor`, of type `t`:
    /// each of the binding's paths' types (`Certs::path_vars`) in `t` the
    /// type the value's member at that path has, as its type says, and that
    /// member's abstract type so taken as that, transparent, in `vt`. A
    /// path's type is the type of the module the path reaches, which is the
    /// value's member there (`TODO.md` §307).
    fn witnessed(&mut self, anchor: crate::ast::DVar, vt: TyId, t: TyId) -> (TyId, TyId) {
        let mut map: HashMap<crate::ast::DVar, crate::ast::D> = HashMap::default();
        let vars: Vec<(Vec<Sym>, Sym, crate::ast::DVar)> = self.certs.path_vars.iter().filter(|((a, ..), _)| *a == anchor).map(|((_, p, n), v)| (p.clone(), *n, *v)).collect();
        for (steps, n, var) in &vars {
            let mut at = vt;
            for x in steps {
                let Ty::Module { vals, .. } = self.c.arena.get(self.c.arena.resolve(at)) else { break };
                // The member the path names, or the one `restrict` keeps
                // unnamed as it (`§hidden:base`, `Checker::val_fits_name`).
                let Some((_, y)) = vals.iter().find(|(m, _)| self.c.val_fits_name(*m, *x)) else { break };
                at = *y;
            }
            let Ty::Module { abs, descs, .. } = self.c.arena.get(self.c.arena.resolve(at)).clone() else { continue };
            let found = abs.iter().find(|(a, _)| a == n).map(|(_, w)| self.c.arena.ty(Ty::Var(*w))).or_else(|| descs.iter().find(|(a, _)| a == n).map(|(_, d)| *d));
            if let Some(d) = found {
                let d = if self.c.arena.dvar_kind(*var) == crate::ast::Kind::Type { crate::ast::D::Type(d) } else { crate::ast::D::Fun(d) };
                map.insert(*var, d);
            }
        }
        if map.is_empty() {
            return (vt, t);
        }
        let vt = self.transparent_at(anchor, &[], vt);
        (vt, self.c.subst(t, &map))
    }

    /// Module type `t`, at the path `steps` from the binding of `anchor`:
    /// each abstract type the binding names a path's type for given as
    /// itself, transparent, and so each member's.
    fn transparent_at(&mut self, anchor: crate::ast::DVar, steps: &[Sym], t: TyId) -> TyId {
        let Ty::Module { abs, descs, vals } = self.c.arena.get(self.c.arena.resolve(t)).clone() else { return t };
        let (mut kept, mut shown) = (Vec::new(), Vec::new());
        for (a, w) in abs {
            if self.certs.path_vars.contains_key(&(anchor, steps.to_vec(), a)) {
                shown.push((a, self.c.arena.ty(Ty::Var(w))));
            } else {
                kept.push((a, w));
            }
        }
        shown.extend(descs);
        let mut out = Vec::with_capacity(vals.len());
        for (x, z) in vals {
            let mut deeper = steps.to_vec();
            deeper.push(x);
            out.push((x, self.transparent_at(anchor, &deeper, z)));
        }
        self.c.arena.ty(Ty::Module { abs: kept, descs: shown, vals: out })
    }

    /// Member type `t`, read from module `o`: each abstract type `o`'s type
    /// binds that `t` names, a fresh variable unless `o` is certified to
    /// be the module it names (`owns`). A module's type binds its
    /// abstract types; two modules of one type, made by one maker, bind
    /// the same variable, so a value of one is not of the other only as
    /// each is opened apart, as a `let` opens one (`TODO.md` §307).
    fn unpack(&mut self, o: &V, t: TyId) -> TyId {
        let Some(Ty::Module { abs, .. }) = o.ty.map(|x| self.c.arena.get(self.c.arena.resolve(x)).clone()) else { return t };
        let term = self.canonical(&o.term);
        let mut map: HashMap<crate::ast::DVar, crate::ast::D> = HashMap::default();
        // A module binding's, or a path's from one (`paths_from`): each
        // abstract type as the checkers name it, the path's (`c..t`), as a
        // member read from it has it (`open_path`; `TODO.md` §220: a
        // dependent procedure given a global's module).
        // Or a module made here of fields of one such, as a module is
        // reshaped to a type of fewer members (`Checker::reshape`), whose
        // abstract types, by name, are that module's.
        let source = |v: &Term| match v {
            Term::App("field", parts) => parts.get(1).cloned(),
            _ => None,
        };
        let picked = self.made_of.iter().find(|(m, _)| *m == o.term).and_then(|(_, vs)| {
            let first = source(vs.first()?)?;
            vs.iter().all(|v| source(v).as_ref() == Some(&first)).then_some(first)
        });
        let path = [Some(o.term.clone()), picked.clone()]
            .into_iter()
            .flatten()
            .find_map(|x| self.paths_from.iter().find(|(p, ..)| *p == x).map(|(_, a, s)| (*a, s.clone())));
        // Of a module picked so from a global's, each of its members the
        // global's of the same name (a reshape's picks: the checkers matched
        // their types by name), each abstract type the global's type's of
        // that name: as a member read from the global has it.
        let made_names: Vec<Sym> = match o.ty.map(|x| self.c.arena.get(self.c.arena.resolve(x)).clone()) {
            Some(Ty::Module { vals, .. }) => vals.iter().map(|(n, _)| *n).collect(),
            _ => Vec::new(),
        };
        let picks: Vec<usize> = self
            .made_of
            .iter()
            .find(|(m, _)| *m == o.term)
            .map(|(_, vs)| {
                vs.iter()
                    .filter_map(|v| match v {
                        Term::App("field", parts) => match parts.first() {
                            Some(Term::Lit(k)) if k.is_fixnum() => usize::try_from(k.as_fixnum() - 2).ok(),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();
        let from_global: Vec<(Sym, crate::ast::D)> = match &picked {
            Some(Term::App("global", g)) => match &g[..] {
                [Term::Lit(cell)] => match self.certs.globals.get(&cell.raw()).map(|t| self.c.arena.get(self.c.arena.resolve(*t)).clone()) {
                    Some(Ty::Module { abs, descs, vals })
                        if picks.len() == made_names.len() && picks.iter().zip(&made_names).all(|(k, n)| vals.get(*k).is_some_and(|(m, _)| m == n)) =>
                    {
                        abs
                        .iter()
                        .map(|(a, v)| {
                            let var = self.c.arena.ty(Ty::Var(*v));
                            (*a, if self.c.arena.dvar_kind(*v) == crate::ast::Kind::Type { crate::ast::D::Type(var) } else { crate::ast::D::Fun(var) })
                        })
                            .chain(descs.iter().map(|(a, d)| (*a, crate::ast::D::Type(*d))))
                            .collect()
                    }
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        for (a, w) in abs {
            if !self.c.mentions_var(t, w) {
                continue;
            }
            if let Some((_, d)) = from_global.iter().find(|(x, _)| *x == a) {
                map.insert(w, d.clone());
                continue;
            }
            if let Some(v) = path.as_ref().and_then(|(anchor, steps)| self.certs.path_vars.get(&(*anchor, steps.clone(), a)).copied()) {
                let var = self.c.arena.ty(Ty::Var(v));
                let d = if self.c.arena.dvar_kind(w) == crate::ast::Kind::Type { crate::ast::D::Type(var) } else { crate::ast::D::Fun(var) };
                map.insert(w, d);
                continue;
            }
            if self.owns(&term, w) {
                continue;
            }
            if self.witnesses.iter().any(|(x, v)| *x == term && *v == w) {
                continue;
            }
            // (Its term as read is one value wherever read, and so the value
            // it was made of, the same.)
            let stable = self.is_stable(&o.term);
            let known = self.unpacked.iter().find(|(x, v, _)| stable && *x == term && *v == w).map(|(.., f)| *f);
            let f = match known {
                Some(f) => f,
                None => {
                    let kind = self.c.arena.dvar_kind(w);
                    let f = self.c.arena.dvar_of(a, kind);
                    self.c.arena.copy_show(w, f);
                    if stable {
                        self.unpacked.push((term.clone(), w, f));
                    }
                    f
                }
            };
            let var = self.c.arena.ty(Ty::Var(f));
            let d = if self.c.arena.dvar_kind(w) == crate::ast::Kind::Type { crate::ast::D::Type(var) } else { crate::ast::D::Fun(var) };
            map.insert(w, d);
        }
        if map.is_empty() { t } else { self.c.subst(t, &map) }
    }

    /// The witnesses of a module made of values `vals`, at `layout`, its
    /// abstract types packed (`packs`, the certificate's), where a value's
    /// type has a module's abstract type as a member read had it
    /// (`unpack`): each variable a read made for a module's type `w`, if
    /// the values have one only, taken for `w` in each witness, and the
    /// witness of `layout`'s own `w` if none is given. Two made for one,
    /// two modules' types, are no one witness, and the values are then
    /// not within their fields.
    fn packs_unpacked(&mut self, vals: &[V], layout: TyId, packs: &mut HashMap<crate::ast::DVar, crate::ast::D>) {
        let mut renames: Vec<(crate::ast::DVar, Option<crate::ast::DVar>)> = Vec::new();
        for (_, w, f) in &self.unpacked {
            if !vals.iter().any(|v| v.ty.is_some_and(|t| self.c.mentions_var(t, *f))) {
                continue;
            }
            match renames.iter_mut().find(|(x, _)| x == w) {
                Some((_, g)) if *g != Some(*f) => *g = None,
                Some(_) => {}
                None => renames.push((*w, Some(*f))),
            }
        }
        let map: HashMap<crate::ast::DVar, crate::ast::D> = renames
            .iter()
            .filter_map(|(w, f)| {
                let var = self.c.arena.ty(Ty::Var((*f)?));
                Some((*w, if self.c.arena.dvar_kind(*w) == crate::ast::Kind::Type { crate::ast::D::Type(var) } else { crate::ast::D::Fun(var) }))
            })
            .collect();
        if map.is_empty() {
            return;
        }
        for d in packs.values_mut() {
            if let crate::ast::D::Type(x) = d {
                *x = self.c.subst(*x, &map);
            }
        }
        if let Ty::Module { abs, .. } = self.c.arena.get(self.c.arena.resolve(layout)).clone() {
            for (_, w) in abs {
                if let (false, Some(d)) = (packs.contains_key(&w), map.get(&w)) {
                    packs.insert(w, d.clone());
                }
            }
        }
    }

    /// Whether value `term` is certified to be the module whose abstract
    /// type `w` is: a global's cell its one owner (`Certs::binder_owners`),
    /// or a parameter or a free value that alone binds it (`claimed`).
    fn owns(&self, term: &Term, w: crate::ast::DVar) -> bool {
        match term {
            Term::App("global", g) => match &g[..] {
                [Term::Lit(cell)] => self.certs.binder_owners.get(&w) == Some(&Some(cell.raw())) && !self.claimed.iter().any(|(x, _)| *x == w),
                _ => false,
            },
            _ => self.claimed.iter().any(|(x, owner)| *x == w && owner.as_ref() == Some(term)),
        }
    }

    /// Abstract type `w`, the module `term` is: that value's, unless
    /// another claims it too.
    fn claim(&mut self, w: crate::ast::DVar, term: Term) {
        match self.claimed.iter_mut().find(|(x, _)| *x == w) {
            Some((_, owner)) if owner.as_ref() == Some(&term) => {}
            Some((_, owner)) => *owner = None,
            None => self.claimed.push((w, Some(term))),
        }
    }

    /// The abstract types a word's free values are certified to be the
    /// modules of, each with the free value's number: of a free value's
    /// module type, each it binds that no other parameter's or free
    /// value's type binds, nor a global's (`Certs::binder_owners`), and
    /// that another type of the signature names (a value of it, a
    /// datatype that holds one, or a procedure on it, given too). Of one that none names, each read is
    /// as good opened (`unpack`), and nothing need be shown. Whoever makes
    /// a closure of the word shows each (`"closure"`).
    fn free_claims(&self, cert: &Cert) -> Vec<(usize, crate::ast::DVar)> {
        let params: Vec<TyId> = cert.params.iter().enumerate().map(|(i, p)| cert.inside.get(i).and_then(|o| o.as_ref()).map_or(*p, |(t, _)| *t)).collect();
        let sig: Vec<TyId> = params.iter().chain(&cert.frees).chain(cert.result.iter()).copied().collect();
        let binds = |t: TyId, w: crate::ast::DVar| matches!(self.c.arena.get(self.c.arena.resolve(t)), Ty::Module { abs, .. } if abs.iter().any(|(_, x)| *x == w));
        let mut out = Vec::new();
        for (j, f) in cert.frees.iter().enumerate() {
            let Ty::Module { abs, .. } = self.c.arena.get(self.c.arena.resolve(*f)).clone() else { continue };
            let me = params.len() + j;
            for (_, w) in abs {
                let alone = sig.iter().enumerate().all(|(k, t)| k == me || !binds(*t, w));
                let named = sig.iter().enumerate().any(|(k, t)| k != me && self.names_type(*t, w));
                if alone && named && !self.certs.binder_owners.contains_key(&w) {
                    out.push((j, w));
                }
            }
        }
        out
    }

    /// Whether `t` names abstract type `w`, itself or in the variants of a
    /// module's datatype it names, which a word given a `t` takes apart.
    fn names_type(&self, t: TyId, w: crate::ast::DVar) -> bool {
        let (mut seen, mut left) = (Vec::new(), vec![t]);
        while let Some(t) = left.pop() {
            if self.c.mentions_free_var(t, w) {
                return true;
            }
            for (v, rep) in &self.certs.datatypes {
                if !seen.contains(v) && self.c.mentions_free_var(t, *v) {
                    seen.push(*v);
                    left.push(*rep);
                }
            }
        }
        false
    }

    /// Whether value `v` is the module whose abstract type `w` is, as a
    /// member read from it keeps `w` (`unpack`): certified so (`owns`), or
    /// made here at `w` itself (`witnesses`).
    fn keeps(&self, v: &V, w: crate::ast::DVar) -> bool {
        let term = self.canonical(&v.term);
        self.owns(&term, w) || self.witnesses.iter().any(|(x, y)| *x == term && *y == w)
    }

    /// Free value `j` of a closure being made, `v`, shown to be each module
    /// the word's certificate claims it is (`free_claims`).
    fn shown_free(&mut self, v: &V, j: usize, owed: &[(usize, crate::ast::DVar)], at: &str) {
        for (_, w) in owed.iter().filter(|(k, _)| *k == j) {
            if !self.keeps(v, *w) {
                let name = self.c.interner.name(self.c.arena.dvar_name(*w)).to_string();
                self.out.failed.push(format!("{at}: free value {j} is not shown to be the module whose abstract type `{name}` the word names"));
            }
        }
    }

    /// Value `term` as made: a field read from frozen data made here, the
    /// value it was made of there (`made_of`).
    fn canonical(&self, term: &Term) -> Term {
        if let Term::App("field", f) = term
            && let [Term::Lit(k), base] = &f[..]
            && k.is_fixnum()
        {
            let base = self.canonical(base);
            let at = (k.as_fixnum() as usize).checked_sub(2);
            if let Some(v) = self.made_of.iter().find(|(m, _)| *m == base).and_then(|(_, vs)| at.and_then(|i| vs.get(i))) {
                return self.canonical(v);
            }
            return Term::App("field", vec![Term::Lit(*k), base]);
        }
        term.clone()
    }

    /// Whether `term` is one value wherever it is read in this word.
    fn is_stable(&self, term: &Term) -> bool {
        match term {
            Term::Slot(_) | Term::Free(_) | Term::Made(_) | Term::Lit(_) => true,
            Term::App("global", g) => matches!(&g[..], [Term::Lit(cell)] if !self.certs.rewritten.contains(&cell.raw())),
            t => self.stable.contains(t),
        }
    }

    /// If `o` is a module binding's, or a path's from one (`paths_from`),
    /// its anchor and the members from it to its field `k`.
    fn member_path(&self, o: &V, k: usize) -> Option<(crate::ast::DVar, Vec<Sym>)> {
        let (_, anchor, steps) = self.paths_from.iter().find(|(t, ..)| *t == o.term)?;
        let Ty::Module { vals, .. } = self.c.arena.get(self.c.arena.resolve(o.ty?)) else { return None };
        let (x, _) = vals.get(k.checked_sub(2)?)?;
        let mut steps = steps.clone();
        steps.push(*x);
        Some((*anchor, steps))
    }

    /// Module type `t`, the module the path `steps` from the binding of
    /// `anchor` reaches, as the checkers have it (`Checker::path_opened`):
    /// each abstract type the path's variable, transparent, and so in its
    /// values' types; each member a later one names (`Ty::MemberSel`) the
    /// member's path's; and each member that is a module with a path's
    /// types, opened so too. A path from one binding is one module, so its
    /// types are one, wherever it is read (`TODO.md` §307).
    fn open_path(&mut self, anchor: crate::ast::DVar, steps: &[Sym], t: TyId) -> TyId {
        let Ty::Module { abs, descs, vals } = self.c.arena.get(self.c.arena.resolve(t)).clone() else { return t };
        let mut map: HashMap<crate::ast::DVar, crate::ast::D> = HashMap::default();
        let (mut kept, mut shown) = (Vec::new(), Vec::new());
        for (a, w) in &abs {
            match self.certs.path_vars.get(&(anchor, steps.to_vec(), *a)).copied() {
                Some(v) => {
                    let var = self.c.arena.ty(Ty::Var(v));
                    let d = if self.c.arena.dvar_kind(*w) == crate::ast::Kind::Type { crate::ast::D::Type(var) } else { crate::ast::D::Fun(var) };
                    map.insert(*w, d);
                    shown.push((*a, var));
                }
                None => kept.push((*a, *w)),
            }
        }
        let mut members: HashMap<(usize, Sym), TyId> = HashMap::default();
        let mut deeper_of = Vec::new();
        for (k, (x, _)) in vals.iter().enumerate() {
            let mut deeper = steps.to_vec();
            deeper.push(*x);
            for ((an, st, n), v) in &self.certs.path_vars {
                if *an == anchor && *st == deeper {
                    members.insert((k, *n), self.c.arena.ty(Ty::Var(*v)));
                }
            }
            deeper_of.push(deeper);
        }
        if map.is_empty() && members.is_empty() {
            return t;
        }
        shown.extend(descs.iter().map(|(d, y)| (*d, self.c.subst(*y, &map))));
        let mut out = Vec::with_capacity(vals.len());
        for ((y, z), deeper) in vals.iter().zip(deeper_of) {
            let z = self.c.subst(*z, &map);
            let z = self.c.instantiate_members(z, &members);
            out.push((*y, self.open_path(anchor, &deeper, z)));
        }
        self.c.arena.ty(Ty::Module { abs: kept, descs: shown, vals: out })
    }

    /// Path `term`, read from `base` (through region `own`, a pair's) at
    /// type `ty`: noted a path if `base` is a value read from a slot, or a
    /// path; its type as a test there narrowed it, if one did.
    fn read_path(&mut self, s: &State, base: &V, term: &Term, ty: Option<TyId>, own: Option<crate::ast::Region>) -> Option<TyId> {
        let mut regions = match &base.term {
            Term::Slot(_) => Vec::new(),
            t => match self.path_reads.iter().find(|(p, ..)| p == t) {
                Some((_, regions, _)) => regions.clone(),
                None => return ty,
            },
        };
        regions.extend(own);
        if let Some(t) = ty
            && !self.path_reads.iter().any(|(p, ..)| p == term)
        {
            self.path_reads.push((term.clone(), regions, t));
        }
        s.paths.iter().find(|(p, _)| p == term).map(|(_, t)| *t).or(ty)
    }

    /// Path `term`'s fact in `s`, if it is a path, narrowed by `f`.
    fn narrow_path(&mut self, s: &mut State, term: &Term, f: impl Fn(&mut Checker, TyId) -> Option<TyId>) {
        let Some((_, _, made)) = self.path_reads.iter().find(|(p, ..)| p == term).cloned() else { return };
        let k = s.paths.iter().position(|(p, _)| p == term);
        let now = k.map_or(made, |k| s.paths[k].1);
        let Some(t) = f(self.c, now) else { return };
        match k {
            Some(k) => s.paths[k].1 = t,
            None => s.paths.push((term.clone(), t)),
        }
    }

    /// The size facts the relations among `props` are, of `args`' sizes
    /// (`sizes::rel_fact`): a natural's, a `nlist`'s length, a literal.
    fn latent_sizes_of(&self, props: &[crate::ast::Prop], args: &[V]) -> Vec<crate::sizes::SizeFact> {
        use crate::ast::{Prop, Term as T};
        let size = |t: &T| -> Option<Size> {
            let s = match t {
                T::Param(i) => self.size_of(args.get(*i)?)?,
                T::Lit(k) => Size::lit(*k),
                T::Length(i) => match self.ty_of(args.get(*i)?)? {
                    Ty::NList { size, .. } => size,
                    _ => return None,
                },
            };
            matches!(s, Size::Lin { .. }).then_some(s)
        };
        props
            .iter()
            .filter_map(|p| match p {
                Prop::Rel { op, a, b } => crate::sizes::rel_fact(*op, &size(a)?, &size(b)?),
                _ => None,
            })
            .collect()
    }

    /// Standard operation `op`'s specification, if it has one.
    fn op_spec(&mut self, op: &str) -> Option<std::rc::Rc<crate::ast::Spec>> {
        let sym = self.c.interner.intern(op);
        let t = self.c.standard_type(sym)?;
        let (_, inner) = self.c.binders_of(t);
        self.c.spec_of(inner)
    }

    fn op_type(&mut self, op: &str, inst: &[crate::ast::D], n: usize, own: bool) -> Option<(Vec<TyId>, TyId, Effect)> {
        match (op, inst) {
            // A value materialized (`TODO.md` §360): of its datum, at the
            // type it was made at, which only the checker makes.
            ("%materialize", [crate::ast::D::Type(t)]) => {
                return Some((vec![self.c.standard_datum()?], *t, Effect::pure()));
            }
            _ => {}
        }
        self.op_type_of(op, inst, n, own)
    }

    /// Standard operation `op`'s type, at `inst`, as `op_type` but for a
    /// value materialized.
    fn op_type_of(&mut self, op: &str, inst: &[crate::ast::D], n: usize, own: bool) -> Option<(Vec<TyId>, TyId, Effect)> {
        let sym = self.c.interner.intern(op);
        let t = self.c.standard_type(sym)?;
        let (kinds, inner) = self.c.binders_of(t);
        // At its own binders, abstract (a standard operation's word as a
        // value, verified generically).
        let inner = match kinds.len() {
            _ if own => inner,
            k if k == inst.len() => {
                let map: HashMap<crate::ast::DVar, crate::ast::D> = kinds.iter().zip(inst.iter().cloned()).map(|((v, k), d)| (*v, self.c.d_as_kind(d, *k))).collect();
                let t = self.c.subst(inner, &map);
                self.c.spin_for_cyclic(inner, t, &map)
            }
            _ => return None,
        };
        match self.c.arena.get(self.c.arena.resolve(inner)).clone() {
            // A `vsubr` (`list`): as many parameters as values, each its
            // element type.
            Ty::Named { which: 0, args } => match &args[..] {
                [crate::ast::D::Effect(e), crate::ast::D::Type(elem), crate::ast::D::Type(r)] => Some((vec![*elem; n], *r, e.clone())),
                _ => None,
            },
            t => t.as_subr().map(|(e, p, r)| (p, r, e)),
        }
    }

    /// A bloblet made, of type `t`, from `vals`: `make-bloblet`'s, its
    /// suffix's bytes then its fields; `rmake-bloblet`'s, a place first,
    /// whose region is the bloblet's.
    fn bloblet_made(&mut self, vals: &[V], t: TyId, at: &str) -> Result<(), ()> {
        let Ty::Bloblet { fields, region } = self.c.arena.get(self.c.arena.resolve(t)).clone() else {
            self.out.failed.push(format!("{at}: a bloblet made frozen"));
            return Err(());
        };
        if region.is_frozen() {
            self.out.failed.push(format!("{at}: a bloblet made frozen"));
            return Err(());
        };
        let rest = match vals.len().checked_sub(fields.len()) {
            Some(1) => vals,
            Some(2) => {
                match self.ty_of(&vals[0]) {
                    Some(Ty::Place(r)) if r == region => {}
                    _ => {
                        self.out.failed.push(format!("{at}: a bloblet made in a place not its region's"));
                        return Err(());
                    }
                }
                &vals[1..]
            }
            _ => {
                let msg = format!("{at}: {} values made a {}", vals.len(), self.show(t));
                self.out.failed.push(msg);
                return Err(());
            }
        };
        let int = self.c.int;
        self.holds(&rest[0], int, at);
        for (v, f) in rest[1..].iter().zip(&fields) {
            self.holds(v, *f, at);
        }
        self.effect = self.effect.union(&Effect::atom(crate::ast::Atom::Alloc(region)));
        Ok(())
    }

    /// Field `k` of `o`'s value: its type, by `o`'s.
    fn field_type(&mut self, o: &V, k: usize, at: &str) -> Result<Option<TyId>, ()> {
        let Some(t) = self.ty_of(o) else {
            self.out.open.push(format!("{at}: field {k} of a value of no known type"));
            return Ok(None);
        };
        let fail = |me: &mut Self| {
            let msg = format!("{at}: field {k} of {}", me.show(o.ty.expect("known")));
            me.out.failed.push(msg);
        };
        // A union of sums: their one sum (`Checker::sum_head`). A generative
        // datatype: its variants.
        let t = match o.ty.and_then(|x| self.c.sum_head(x).or_else(|| self.c.datatype_view(x))) {
            Some(h) => self.c.arena.get(self.c.arena.resolve(h)).clone(),
            None => t,
        };
        match t {
            Ty::Sum(arms, _) if k == 2 => {
                let _ = arms;
                Ok(Some(self.c.symbol))
            }
            Ty::Sum(arms, _) if k == 3 && arms.len() == 1 => Ok(Some(arms[0].1)),
            Ty::Sum(..) if k == 3 => {
                self.out.failed.push(format!("{at}: a sum's value, with its tag not known"));
                Err(())
            }
            Ty::Product(labels, _) if k >= 2 && k - 2 < labels.len() => Ok(Some(labels[k - 2].1)),
            Ty::Ref(t, r) if k == 2 => {
                self.reads(r);
                Ok(Some(t))
            }
            Ty::Bloblet { fields, region } if k >= 2 && k - 2 < fields.len() => {
                self.reads(region);
                Ok(Some(fields[k - 2]))
            }
            Ty::Module { vals, .. } if k >= 2 && k - 2 < vals.len() => Ok(Some(vals[k - 2].1)),
            // A `vsubr`, `§vlambda`'s closure: its free value the procedure
            // of one list it applies (`apply`'s idiom).
            Ty::Named { which: 0, .. } if k == CLOSURE_FREE0 => Ok(unfolded(self.c, o.ty.expect("known"))),
            _ => {
                fail(self);
                Err(())
            }
        }
    }

    /// What a branch on `flag` tells the way where it is true (`yes`) or
    /// false: narrowing, from what the flag's term says it tested.
    /// A call of an `allof` of members `ms` with `args` that no member fits
    /// whole (rule 5): the first argument of a union each of whose members,
    /// taken for it, makes the call fit a member; the parameters to hold
    /// (the argument's own, the union, where it is), the union of each
    /// one's result (the first fitting member's), and their latent effects
    /// together.
    fn allof_split(&mut self, ms: &[TyId], args: &[V]) -> Option<(Vec<TyId>, TyId, Effect)> {
        for (i, a) in args.iter().enumerate() {
            let Some(t) = a.ty else { continue };
            let Ty::Union(us) = self.c.arena.get(self.c.arena.resolve(t)).clone() else { continue };
            let (mut results, mut effect, mut params) = (Vec::new(), Effect::pure(), None);
            let mut all = true;
            for u in &us {
                let mut one = args.to_vec();
                one[i].ty = Some(*u);
                let fit = ms.iter().find_map(|m| {
                    let (latent, ps, r) = self.c.arena.get(*m).as_subr()?;
                    (ps.len() == one.len() && one.iter().zip(&ps).all(|(a, p)| self.fits(a, *p) == Some(true))).then_some((ps, r, latent))
                });
                let Some((mut ps, r, latent)) = fit else {
                    all = false;
                    break;
                };
                ps[i] = t;
                params.get_or_insert(ps);
                results.push(r);
                effect = effect.union(&latent);
            }
            if all {
                let result = self.c.anyof_of(&results, fixpt_read::Span::new(fixpt_read::FileId(0), 0, 0)).ok()?;
                return Some((params?, result, effect));
            }
        }
        None
    }

    /// Whether no run reaches `s`: a value there is of `void`, which has
    /// none.
    ///
    /// By a test alone, not as what gave it cannot return: ghost code that
    /// fails is passed over (`verified-specs.md`, §4).
    fn unreached(&self, s: &State) -> bool {
        let void = |t: TyId| self.c.arena.resolve(t) == self.c.arena.resolve(self.c.void);
        s.stack.iter().any(|v| v.ty.is_some_and(void) && !v.made.is_some_and(void))
    }

    /// The type of a value at `s` that is not known to have one
    /// (`Checker::inhabited`), if there is one: what follows is proved of
    /// some value of each type, which there must be. `void` itself, of what
    /// has failed, says nothing of what follows (`unreached`).
    fn no_value(&mut self, s: &State) -> Option<TyId> {
        for v in &s.stack {
            let Some(t) = v.made.or(v.ty).map(|t| self.c.arena.resolve(t)) else { continue };
            if self.certs.valued.borrow().contains(&t) || t == self.c.arena.resolve(self.c.void) {
                continue;
            }
            let outer = std::mem::replace(&mut self.c.size_facts, s.facts.clone());
            let (has, sized) = self.c.inhabited(t);
            self.c.size_facts = outer;
            if !has {
                return Some(t);
            }
            if !sized {
                self.certs.valued.borrow_mut().insert(t);
            }
        }
        None
    }

    fn narrow(&mut self, flag: &Term, yes: bool, s: &mut State) {
        // A value the ways joined to make: what every way that may have made
        // it true (`yes`), or false, learned of it there.
        if let Some((_, ways)) = self.joined.iter().find(|(t, _)| t == flag).cloned() {
            let mut learned = Vec::new();
            for (mut w, v) in ways {
                if matches!(v, Term::Lit(x) if x.is_false() == yes) {
                    continue;
                }
                self.narrow(&v, yes, &mut w);
                learned.push(w);
            }
            let Some(first) = learned.first() else { return };
            let has = |w: &State, f: &crate::sizes::SizeFact| w.facts.iter().any(|g| g.eq == f.eq && g.lin == f.lin);
            let facts: Vec<crate::sizes::SizeFact> = first.facts.iter().filter(|f| learned.iter().all(|w| has(w, f)) && !has(s, f)).cloned().collect();
            s.facts.extend(facts);
            for v in s.stack.iter_mut() {
                let tys: Option<Vec<TyId>> = learned.iter().map(|w| w.stack.iter().find(|x| x.term == v.term).and_then(|x| x.ty)).collect();
                if let (Some(tys), Some(now)) = (tys, v.ty)
                    && tys.iter().all(|t| *t == tys[0])
                    && tys[0] != now
                    && self.c.subtype(tys[0], now)
                {
                    v.ty = Some(tys[0]);
                }
            }
            return;
        }
        // An integer test of sizes: what it holding, or not, says of them,
        // as the checkers' facts (`sizes.rs`'s `rel_facts`).
        if let Some((_, rel, a, b)) = self.relations.iter().find(|(t, ..)| t == flag).cloned() {
            use crate::ast::Rel;
            let ge = |lin: Size| crate::sizes::SizeFact { lin, eq: false };
            let learned: Vec<crate::sizes::SizeFact> = match (rel, yes) {
                (Rel::Eq, true) => vec![crate::sizes::SizeFact { lin: a.add_scaled(&b, -1), eq: true }],
                // Not equal, a natural and 0: the natural at least 1.
                (Rel::Eq, false) if b == Size::lit(0) => vec![ge(a.plus(-1))],
                (Rel::Eq, false) if a == Size::lit(0) => vec![ge(b.plus(-1))],
                (Rel::Eq, false) => Vec::new(),
                (Rel::Lt, true) => vec![ge(b.add_scaled(&a, -1).plus(-1))],
                (Rel::Lt, false) => vec![ge(a.add_scaled(&b, -1))],
                (Rel::Le, true) => vec![ge(b.add_scaled(&a, -1))],
                (Rel::Le, false) => vec![ge(a.add_scaled(&b, -1).plus(-1))],
                // (The verifier's tests make no `≠`; `int-eq` false is it.)
                (Rel::Ne, _) => Vec::new(),
            };
            s.facts.extend(learned.into_iter().filter(|f| !matches!(f.lin, Size::Finite)));
            return;
        }
        // A test's result: the size facts its relations are.
        if let Some((_, t, e)) = self.latent_sizes.iter().find(|(t, ..)| t == flag).cloned() {
            s.facts.extend(if yes { t } else { e });
        }
        // A predicate's result: what it proves of its arguments, where true
        // and where false, as its type says (the call rule's `ensures`).
        if let Some((_, then, els, args)) = self.proving.iter().find(|(t, ..)| t == flag).cloned() {
            for p in if yes { then } else { els } {
                // `(length i j)`: argument `i`, a list, is as long as `j`
                // says, an `nlist` (what `certify-length` of it then says);
                // `(nat i)`: argument `i` is a natural.
                if let crate::ast::Prop::Length(i, j) = p
                    && let (Some(list), Some(len)) = (args.get(i).cloned(), args.get(j).cloned())
                {
                    let size = match &len {
                        Term::Lit(k) if k.is_fixnum() && k.as_fixnum() >= 0 => Size::lit(k.as_fixnum()),
                        _ => s.stack.iter().find(|v| v.term == len).and_then(|v| self.ty_of(v)).and_then(|t| match t {
                            Ty::Nat(n) => Some(n),
                            _ => None,
                        }).unwrap_or(Size::Finite),
                    };
                    for v in s.stack.iter_mut().filter(|v| v.term == list) {
                        let Some(ty) = v.ty else { continue };
                        if let Ty::Pair(elem, _, region, true) = self.c.arena.get(self.c.arena.resolve(ty)).clone() {
                            v.ty = Some(self.c.arena.ty(Ty::NList { elem, size: size.clone(), region }));
                        }
                    }
                    continue;
                }
                // `(acyclic i)`: argument `i`'s frozen data has no cycle, its
                // regions acyclic (what `certify-acyclic` then says).
                if let crate::ast::Prop::Acyclic(i) = p
                    && let Some(x) = args.get(i).cloned()
                {
                    for v in s.stack.iter_mut().filter(|v| v.term == x) {
                        if let Some(t) = v.ty {
                            v.ty = Some(self.c.finitized(t));
                        }
                    }
                    continue;
                }
                if let crate::ast::Prop::Nat(i) = p
                    && let Some(x) = args.get(i).cloned()
                {
                    let nat = self.c.arena.ty(Ty::Nat(Size::Finite));
                    for v in s.stack.iter_mut().filter(|v| v.term == x) {
                        v.ty = Some(nat);
                    }
                    continue;
                }
                let crate::ast::Prop::Shape { param, shape, negated } = p else { continue };
                let Some(arg) = args.get(param) else { continue };
                self.narrow_path(s, arg, |c, t| {
                    let (y, n) = c.narrowed_by(t, 1u32 << shape);
                    if negated { n } else { y }
                });
                let void = self.c.void;
                for v in s.stack.iter_mut().filter(|v| v.term == *arg) {
                    let Some(ty) = v.ty else { continue };
                    let (y, n) = self.c.narrowed_by(ty, 1u32 << shape);
                    match if negated { n } else { y } {
                        Some(t) => v.ty = Some(t),
                        // A test its type cannot pass (or fail): no value
                        // here, the way never taken (`unreached`), as the
                        // checkers skip it under an `allof`'s member.
                        None => match self.c.shape(ty) {
                            Some(m) if m != 0 && !negated && m & (1u32 << shape) == 0 => v.ty = Some(void),
                            Some(m) if m != 0 && negated && m & !(1u32 << shape) == 0 => v.ty = Some(void),
                            _ => {}
                        },
                    }
                }
            }
            return;
        }
        // A value tested itself: not `#f`, where true.
        if !matches!(flag, Term::App("eq", _)) {
            for v in s.stack.iter_mut().filter(|v| v.term == *flag) {
                let Some(ty) = v.ty else { continue };
                if let Ty::Union(ms) = self.c.arena.get(self.c.arena.resolve(ty)).clone() {
                    let is_false = |me: &Self, m: &TyId| matches!(me.c.arena.get(me.c.arena.resolve(*m)), Ty::False);
                    let (f, rest): (Vec<TyId>, Vec<TyId>) = ms.into_iter().partition(|m| is_false(self, m));
                    let narrowed = match (yes, &rest[..], f.is_empty()) {
                        (true, [one], _) => Some(*one),
                        (true, _, _) => Some(self.c.arena.ty(Ty::Union(rest.clone()))),
                        (false, _, false) => Some(self.c.arena.ty(Ty::False)),
                        _ => None,
                    };
                    if let Some(n) = narrowed {
                        v.ty = Some(n);
                    }
                }
            }
            return;
        }
        let Term::App("eq", args) = flag else { return };
        let [a, b] = &args[..] else { return };
        match (a, b) {
            // `not`, and the tests that end in one.
            (t, Term::Lit(f)) if f.is_false() => self.narrow(t, !yes, s),
            // `null?`: `nil` where true, and what else it may be where false,
            // by shape, as the checkers narrow (`narrowed_by`); of a `nlist`,
            // its size 0, or at least 1, as `null?`'s type says.
            (t, Term::Lit(n)) if n.is_null() => {
                if let (Some(spec), Some(v)) = (self.op_spec("null?"), s.stack.iter().find(|v| v.term == *t).cloned()) {
                    let props = crate::specs::latent_facts(&spec.ensures, yes);
                    s.facts.extend(self.latent_sizes_of(&props, &[v]));
                }
                let nil = crate::check::SHAPES.iter().position(|(n, _)| *n == "nil").map_or(0, |i| 1u32 << i);
                self.narrow_path(s, t, |c, ty| {
                    let (y, n) = c.narrowed_by(ty, nil);
                    if yes { y } else { n }
                });
                let void = self.c.void;
                for v in s.stack.iter_mut().filter(|v| v.term == *t) {
                    let Some(ty) = v.ty else { continue };
                    let (y, n) = self.c.narrowed_by(ty, nil);
                    match if yes { y } else { n } {
                        Some(t) => v.ty = Some(t),
                        // Never `nil` (or always): the way never taken.
                        None => match self.c.shape(ty) {
                            Some(m) if m != 0 && yes && m & nil == 0 => v.ty = Some(void),
                            Some(m) if m != 0 && !yes && m & !nil == 0 => v.ty = Some(void),
                            _ => {}
                        },
                    }
                }
            }
            // A flat sum's tag: the variant named, where true.
            (Term::App("flat-tag", r), Term::Lit(l)) if yes => {
                let label = match *l {
                    l if l.is_fixnum() => l.as_fixnum().to_string(),
                    l if self.heap.is_a(l, ObjType::Symbol) => self.heap.symbol_name(l).to_string(),
                    _ => return,
                };
                let label = self.c.interner.intern(&label);
                s.variants.push((r[0].clone(), label));
            }
            // A sum's tag: that arm, where true; the others, where false.
            (Term::App("field", f), Term::Lit(tag)) if f.first() == Some(&Term::Lit(Value::fixnum(2))) && self.heap.is_a(*tag, ObjType::Symbol) => {
                let scrutinee = &f[1];
                let name = self.heap.symbol_name(*tag);
                for v in s.stack.iter_mut().filter(|v| v.term == *scrutinee) {
                    let Some(ty) = v.ty else { continue };
                    let ty = self.c.sum_head(ty).or_else(|| self.c.datatype_view(ty)).unwrap_or(ty);
                    if let Ty::Sum(arms, r) = self.c.arena.get(self.c.arena.resolve(ty)).clone() {
                        let arm: Vec<_> = arms.into_iter().filter(|(l, _)| (self.c.interner.name(*l) == name) == yes).collect();
                        v.ty = Some(self.c.arena.ty(Ty::Sum(arm, r)));
                    }
                }
            }
            _ => {}
        }
    }
}
