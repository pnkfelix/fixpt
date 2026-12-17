//! FX-26 compiled to cellular words, in Rust (PLAN.md, M13 step 13a): the
//! compiler written in FX-26 (`compile.fx`), decision for decision, over
//! the Rust checker's trees, so that the two make the same words and each
//! optimization can be written here first and checked end to end.
//!
//! The machine is `fixpt_engine::cellular`'s: a lambda's arguments are its
//! frame on the data stack, a `let`'s values are pushed onto the frame,
//! closures are flat, globals are cells, and a call in tail position is a
//! `tailcall`. A variable is resolved once: to a slot, a free value, a
//! global's cell, or, for `letrec`'s, a box in a slot or free value.

use crate::ast::{ArmBind, BlobletOp, Conv, Exp, ExpId, ModItem, Region, Ty, TyId};
use fixpt_hash::HashMap;
use crate::check::{Checker, Datum};
use crate::top::Top;
use fixpt_heap::layout::kind;
use fixpt_heap::layout::cellular::{routine, CLOSURE_FREE0, GLOBAL_FIELDS, GLOBAL_NAME, GLOBAL_VALUE, GLOBAL_WRITES, ROUTINES, WORD_TWIN};

mod procs;
mod regcode;
use fixpt_heap::{Heap, Value};
use fixpt_read::Sym;

/// Which of checking's facts of an expression a note or operation was made
/// of (`Compiler::fact_of`): its type (as a note, or as the first of an
/// operation's: of data made), its instantiations (a `list-copy`'s first
/// three), or those of a polymorphic value used.
#[derive(Clone, Copy)]
enum Fact {
    Type,
    Made,
    Insts,
    Copied,
    ValueInsts,
    ProjArgs,
}

/// One item of a word being built: a cell, a label, or a branch to one;
/// or, for typed cellular code, an assertion before the next cell (by its
/// number in `Compiler::notes`).
#[derive(Clone, Copy)]
enum Item {
    Cell(Value),
    Label(usize),
    Branch(usize),
    ZBranch(usize),
    Note(usize),
    /// For typed cellular code: the next cell runs standard operation
    /// `Compiler::ops[k]`, instantiated as it says.
    Op(usize),
    /// For typed cellular code: before the next cell, slot `Compiler::opens[k]`
    /// is opened as checking bound it.
    Open(usize),
    /// For typed cellular code: a region's scope, `Compiler::regions[k]`'s
    /// form and variable, starts here (`true`) or has just ended.
    Region(usize, bool),
    /// For typed cellular code: the data the next cell makes packs abstract
    /// types with witnesses, `Compiler::packs[k]`.
    Pack(usize),
    /// For typed cellular code: a `plambda`'s body, `Compiler::gens[k]`'s
    /// binders, starts here (`true`) or has just ended, its value made.
    Gen(usize, bool),
    /// For typed cellular code: the cells of an expression whose effect
    /// checking masked (`Facts::masked`), the `k`th, start here (`true`)
    /// or have just ended.
    Mask(usize, bool),
    /// For typed cellular code: the cells of the expression whose span is
    /// `Compiler::sources[k]` start here (`true`) or have just ended.
    Source(usize, bool),
}

/// Where a variable is.
#[derive(Clone, Copy, PartialEq)]
enum Loc {
    Slot(usize),
    Free(usize),
    Global(Value),
    /// A `letrec` sibling not made yet, to be in slot `i`: a closure that
    /// captures it holds a placeholder, patched once every sibling is made.
    Pending(usize),
    /// A `letrec`-bound procedure, in its own body, where it is only
    /// called in tail position: each call is a jump back to its start.
    Loop,
    /// A `letrec`-bound procedure lambda-lifted (`Lift`, `lifts`'s index):
    /// only called, by a closure over nothing made once, with the names
    /// it would have captured passed first.
    Lifted(usize),
}

/// A `letrec`-bound procedure lambda-lifted, as Twobit's pass 2 lifts
/// (`pass2p2.sch`): its closure, over nothing, made while compiling; the
/// names it would have captured, each passed as an argument before its
/// own; its own parameters' count.
struct Lift {
    closure: Value,
    added: Vec<Sym>,
}

/// A lambda's word, made by the stack code of the body it is in: where
/// its body is, its parameters and its own name, and the names it captures.
#[derive(Clone)]
struct Made {
    /// Its body: the expression, not its span, which a module's `up-` and
    /// `down-` conversions share (`docs/research/loads-and-places.md`).
    body: ExpId,
    params: Vec<Sym>,
    own: Option<Sym>,
    word: Value,
    fv: Vec<Sym>,
}

/// The word being compiled, when it is a `letrec`-bound procedure's: a
/// tail call of `name`, still bound at `loc`, is a loop (13e).
#[derive(Clone, Copy)]
struct This {
    name: Sym,
    loc: Loc,
    params: usize,
    start: usize,
    /// How many of the parameters, first, were added by lifting it: a
    /// loop passes them on as they are.
    added: usize,
}

type Env = Vec<(Sym, Loc)>;

/// A word whose register code, its twin, is made once its form's words all
/// are (step 4): a lambda's, with what its stack code knew and made (and,
/// a specialized copy's, what it is specialized at, where in the plan, and
/// the globals its procedure saw); or a standard operation's as a value.
enum Twin {
    Lambda { params: Vec<Sym>, body: ExpId, inner: Env, this: Option<This>, own: Option<(Sym, Value)>, name: String, w: Value, made: Vec<Made>, copy: Option<(Spec, procs::Step, usize)> },
    Standard { w: Value, name: String, op: String, n: usize },
}

/// The innermost binding of `n` in `e`.
fn find(e: &[(Sym, Loc)], n: Sym) -> Option<Loc> {
    e.iter().rev().find(|(m, _)| *m == n).map(|(_, l)| *l)
}

pub struct Compiler<'a> {
    heap: &'a mut Heap,
    c: &'a Checker,
    /// Each expression's parent (`ids::parents`), made when first wanted:
    /// what lambdas are around one, for its certificate.
    parents: std::cell::OnceCell<crate::ast::IdMap<ExpId, ExpId>>,
    /// How many characters the program's text has: a lambda is named by
    /// where its body starts in it, in characters (as spans are,
    /// `crate::chars`), as the compiler written in FX-26 names it.
    chars: u32,
    labels: usize,
    /// The globals, as compiling has reached them.
    genv: Env,
    /// The same by name: each name's globals, newest last, with each one's
    /// place in `genv`, so that finding a global is not a search of them all.
    genv_index: fixpt_hash::HashMap<Sym, Vec<(usize, Loc)>>,
    this: Option<This>,
    /// Whether each lambda also gets register code (PLAN.md 13h′), as its
    /// word's twin.
    pub registers: bool,
    /// For each lambda given register code or declined: its name, and why
    /// it was declined (the first form the register compiler does not do).
    pub register_report: Vec<(String, Option<String>)>,
    /// The words of the lambdas the body being compiled makes, as its stack
    /// code made them; and those of the body whose register code is being
    /// made, which uses them rather than making each again (and each of
    /// theirs, twice as many at every depth).
    made: Vec<Made>,
    reuse: Vec<Made>,
    /// Every word the stack code of the form being compiled made (not
    /// register code's): where register code compiles a body other than
    /// the lambda's own, a join point's, it finds the words made in it here.
    form_made: Vec<Made>,
    /// The procedures lambda-lifted; and, by where each `letrec` is, its
    /// members' (none if it is not lifted), so that its register code
    /// lifts it as its stack code did, with the same words.
    lifts: Vec<Lift>,
    lifted: HashMap<ExpId, Option<Vec<usize>>>,
    /// The parameters added to the lambda about to be compiled.
    lifting_added: usize,
    declined: Option<String>,
    /// The global procedures a call in register code may inline, as
    /// `inline_room` allows:
    /// each one's name, word, parameters, body, and how many globals there
    /// were when its body was compiled, which are those its names see.
    inlines: Vec<Inline>,
    /// Small global procedures that call themselves: unrolled where called
    /// with a constant list (`regcode::r_unroll`, `TODO.md` §44).
    unrolls: Vec<Inline>,
    /// While an inlined body is compiled: how many globals it sees.
    genv_limit: Option<usize>,
    /// The globals whose bodies are being inlined, which are not again.
    inlining: Vec<Sym>,
    /// The calls of a module's members that another member makes, each
    /// inlined as `inlines`'s member it names (`TODO.md` §326): by the
    /// call, so a name bound again on the way is not taken for the member.
    /// Noted as the form's plan is made (`plan_module`), for that form.
    member_calls: HashMap<ExpId, usize>,
    /// The word of the lambda compiled last.
    last_word: Value,
    /// Each top-level module's members a re-export `(define f (with m f))`
    /// may inline where it is called (`TODO.md` §38, §326), each with its
    /// parameters and body, by its global, with how many globals their
    /// bodies see: a module's (`procs::member_inlines`), or, of `(define m
    /// g)`, `g`'s (so `(define m (load-module …))`, the file's module its
    /// hidden global's).
    modules: Vec<(Sym, usize, Vec<(Sym, Vec<Sym>, ExpId)>)>,
    /// The global procedures a call in register code may specialize at a
    /// lambda argument (`regcode::r_specialize`).
    specials: Vec<Special>,
    /// With `FIXPT_PLAN_CHECK` set: each top-level form's procedures as the
    /// middle phase decides them (`procs`), the stack code's decisions
    /// checked against them, and where they differ.
    plan_check: bool,
    plan: Option<procs::Plan>,
    pub plan_mismatches: Vec<String>,
    plan_checks: usize,
    /// How deep in register code the compile is: a lambda compiled there is
    /// not in the plan (its context is not the tree's).
    twin_depth: usize,
    /// Whether the register code being made is a planned lambda's, of the
    /// form being compiled (step 3): its call sites are the plan's.
    r_in_plan: bool,
    /// While the plan is made: the names whose bodies it is inlining, on the
    /// way to where it is (3b).
    plan_inlining: Vec<Sym>,
    /// The path through the plan to where register code is: the bodies it
    /// is inlining and the copy it is making (3b).
    plan_path: Vec<procs::Step>,
    /// The specialized copies made, by the procedure's word, the lambda's
    /// span, what it captures and the globals it sees (`r_specialize`).
    spec_copies: HashMap<(u64, ExpId, Vec<Sym>, Option<usize>), Value>,
    /// While a procedure specialized at a lambda is compiled: which.
    spec: Option<Spec>,
    /// The globals defined as constants (`TODO.md` §42), by their cells: a
    /// literal, a re-export of a module's literal member, or another such
    /// global; and each module's literal members, by the module's global. A
    /// fast version folds
    /// those it names, behind a `global-guard` each (`register_code`).
    const_globals: HashMap<u64, Value>,
    module_consts: HashMap<u64, Vec<(Sym, Value)>>,
    /// While a fast version is compiled: the constant globals it folds,
    /// each cell and value (`r_where`).
    consts_now: Vec<(Value, Value)>,
    /// Each standard operation's word as a value, made once (step 4): the
    /// stack code's, which register code uses too.
    standard_words: HashMap<String, Value>,
    /// The words of the form being compiled whose twins are to be made,
    /// in the order their stack code was finished (step 4).
    twins: Vec<Twin>,
    /// The name the next lambda's word gets, if not where its body starts.
    word_name: Option<String>,
    /// With certificates wanted (`docs/research/typed-cellular-code.md`):
    /// each word's, and each global cell's type, made as compiling goes.
    /// The checker must have kept its types (`Checker::record_types`).
    pub certs: Option<crate::typed_cells::Certs>,
    /// The assertions `Item::Note`s name; and those of the word assembled
    /// last, by cell.
    notes: Vec<Vec<crate::typed_cells::Prop>>,
    last_notes: Vec<(usize, Vec<crate::typed_cells::Prop>)>,
    ops: Vec<(String, Vec<crate::ast::D>)>,
    last_ops: Vec<(usize, String, Vec<crate::ast::D>)>,
    /// Of the notes and operations made of what checking found of an
    /// expression, by index: the expression, and which fact. Of those of
    /// the word assembled last, as `last_notes` and `last_ops` are: an
    /// `allof`'s word is certified at each member with them made of that
    /// member's facts (`Compiler::at_member`).
    fact_of: HashMap<(bool, usize), (ExpId, Fact)>,
    last_facts: (Vec<Option<(ExpId, Fact)>>, Vec<Option<(ExpId, Fact)>>),
    gens: Vec<Vec<(crate::ast::DVar, crate::ast::Kind)>>,
    packs: Vec<Vec<(crate::ast::DVar, TyId)>>,
    last_packs: Vec<(usize, Vec<(crate::ast::DVar, TyId)>)>,
    regions: Vec<(crate::ast::RegionForm, crate::ast::DVar)>,
    opens: Vec<(usize, TyId, Vec<crate::ast::DVar>)>,
    last_opens: Vec<(usize, usize, TyId, Vec<crate::ast::DVar>)>,
    last_regions: Vec<(usize, usize, crate::ast::RegionForm, crate::ast::DVar)>,
    /// The masked expressions' cells of the word last assembled, each from
    /// where to where (`Item::Mask`); and how many have been marked.
    last_masks: Vec<(usize, usize)>,
    masks_made: usize,
    /// Each expression compiled with certificates, its span; and the
    /// cells of each of the word last assembled, from where to where
    /// (`Item::Source`).
    sources: Vec<fixpt_read::Span>,
    last_sources: Vec<(usize, usize, fixpt_read::Span)>,
    last_gens: Vec<(usize, usize, Vec<(crate::ast::DVar, crate::ast::Kind)>, usize)>,
    /// The name of the lambda whose body is compiled, without where it
    /// starts: an inner lambda's word is named within it, `outer/inner@N`.
    scope_name: Option<String>,
    /// While a `let`'s binding's init is compiled, the binding's name: the
    /// first lambda compiled in it is named for it.
    bind_name: Option<Sym>,
    /// The top-level definition whose lambda is compiled next: its name.
    defining: Option<Sym>,
    /// The type of the binding a definition's global is made for
    /// (`global_defined`), while it is.
    binding_ty: Option<TyId>,
    /// While a body's fast version is compiled (`regcode::register_code`):
    /// the globals it assumes hold what they held, by their cells, each
    /// once; what its `global-guard`s test, each that the cell has not been
    /// written since (`writes_expected`).
    assume: Option<Vec<Value>>,
    /// How many times each global this program writes has been written
    /// once the `global!`s emitted so far have run, by its cell; and the
    /// cells the form being compiled writes (`writes_expected`).
    writes: HashMap<u64, i64>,
    form_writes: Vec<Value>,
    /// Tests a branch has decided, by what they compare (`regcode::r_test_key`):
    /// the keys of the environment's `RLoc::Test`s.
    test_keys: Vec<(String, Vec<(u8, u64)>)>,
    /// Each expression's effect summary, by span, once asked.
    summaries: Option<fixpt_hash::HashMap<ExpId, u8>>,
    /// The top-level definition whose body is being compiled: its name and
    /// arity.
    own_now: Option<(Sym, usize)>,
    /// While deciding whether a body is a leaf: a plain call in tail
    /// position, its arguments collecting nothing, counts as no call
    /// (`regcode::r_leaf_tail_call`).
    tail_calls_leave: bool,
    /// The `(with %include …)`s of modules' items whose names the module
    /// binds once, where it is made (`included_names`): they bind nothing.
    included_withs: fixpt_hash::HashSet<ExpId>,
}

/// A global procedure whose parameter `param` is only called (with
/// `arity` arguments) or passed as itself to a call of the procedure: a
/// call with a lambda there may run a copy of the procedure made for that
/// lambda, the lambda's body inlined where the parameter is called.
struct Special {
    name: Sym,
    word: Value,
    params: Vec<Sym>,
    body: ExpId,
    genv_len: usize,
    param: usize,
    arity: usize,
}

/// A procedure being specialized: its global's name, cell and word, the
/// parameter, and the lambda (its parameters, body, the names its closure
/// captures in order, and the globals it sees).
#[derive(Clone)]
struct Spec {
    name: Sym,
    cell: Value,
    param: usize,
    param_name: Sym,
    n: usize,
    arity: usize,
    lam_params: Vec<Sym>,
    lam_body: ExpId,
    lam_fv: Vec<Sym>,
    lam_genv: Option<usize>,
}

/// A small global procedure a call may inline, guarded, in register code
/// (`regcode::r_inline`); or a module's member (`member`), inlined where
/// another member calls it (`member_calls`): unguarded, or, a member
/// imported from a loaded file's module, behind the guard of the global
/// holding that module (`guard`, `TODO.md` §326, stage 2).
struct Inline {
    name: Sym,
    params: Vec<Sym>,
    body: ExpId,
    genv_len: usize,
    member: bool,
    guard: Option<Value>,
}

/// The most parser-tree nodes a body may have to be inlined.
const INLINE_LIMIT: i64 = 20;
/// The most a procedure's body may have to be specialized at a lambda.
const SPECIAL_LIMIT: i64 = 60;
/// The most a procedure is unrolled within itself over a constant list
/// (`regcode::r_unroll`): the longest list it unrolls is one shorter.
const UNROLL_LIMIT: usize = 16;

type R<T> = Result<T, String>;

impl<'a> Compiler<'a> {
    /// The expression `x` is, as the compilers read it: a `(with #%fx n)`
    /// the checker found plain (`fx_plain`, the fact -502) is its `n`, the
    /// variable of its body, as the FX-26 compiler makes it (`c-plain-fx`,
    /// `TODO.md` §46). Every read of the tree here is through this.
    pub(crate) fn exp_at(&self, x: ExpId) -> &'a Exp {
        match self.c.facts.fx_plain.get(&x) {
            Some(body) => self.c.arena.exp_at(*body),
            None => self.c.arena.exp_at(x),
        }
    }

    pub fn new(heap: &'a mut Heap, c: &'a Checker, text: &str) -> Compiler<'a> {
        let chars = text.chars().count() as u32;
        Compiler { heap, c, parents: Default::default(), chars, labels: 0, genv: Vec::new(), genv_index: Default::default(), this: None, registers: false,
            register_report: Vec::new(),
            made: Vec::new(),
            reuse: Vec::new(),
            form_made: Vec::new(),
            lifts: Vec::new(),
            lifted: HashMap::default(),
            lifting_added: 0,
            declined: None,
            inlines: Vec::new(),
            member_calls: HashMap::default(),
            unrolls: Vec::new(),
            genv_limit: None,
            inlining: Vec::new(),
            last_word: Value::FALSE,
            modules: Vec::new(),
            specials: Vec::new(),
            spec_copies: HashMap::default(),
            plan_check: std::env::var_os("FIXPT_PLAN_CHECK").is_some(),
            plan: None,
            plan_mismatches: Vec::new(),
            plan_checks: 0,
            twin_depth: 0,
            r_in_plan: false,
            plan_inlining: Vec::new(),
            plan_path: Vec::new(),
            spec: None,
            twins: Vec::new(),
            standard_words: HashMap::default(),
            const_globals: HashMap::default(),
            module_consts: HashMap::default(),
            consts_now: Vec::new(),
            word_name: None,
            certs: None,
            notes: Vec::new(),
            last_notes: Vec::new(),
            ops: Vec::new(),
            last_ops: Vec::new(),
            fact_of: HashMap::default(),
            last_facts: (Vec::new(), Vec::new()),
            gens: Vec::new(),
            last_gens: Vec::new(),
            packs: Vec::new(),
            last_packs: Vec::new(),
            regions: Vec::new(),
            last_regions: Vec::new(),
            last_masks: Vec::new(),
            masks_made: 0,
            sources: Vec::new(),
            last_sources: Vec::new(),
            opens: Vec::new(),
            last_opens: Vec::new(),
            scope_name: None,
            bind_name: None,
            defining: None,
            binding_ty: None,
            assume: None,
            writes: HashMap::default(),
            form_writes: Vec::new(),
            test_keys: Vec::new(),
            summaries: None,
            own_now: None,
            tail_calls_leave: false,
            included_withs: fixpt_hash::HashSet::default(),
        }
    }

    fn name(&self, s: Sym) -> &str {
        self.c.interner.name(s)
    }

    fn fresh(&mut self) -> usize {
        self.labels += 1;
        self.labels - 1
    }

    // ------------------------------------------------------------ code

    fn op(&self, code: &mut Vec<Item>, name: &str) {
        code.push(Item::Cell(Value::fixnum(routine(name) as i64)));
    }
    fn op1(&self, code: &mut Vec<Item>, name: &str, x: Value) {
        self.op(code, name);
        code.push(Item::Cell(x));
    }
    fn lit(&self, code: &mut Vec<Item>, x: Value) {
        self.op1(code, "lit", x);
    }
    fn int(&self, code: &mut Vec<Item>, n: i64) {
        self.lit(code, Value::fixnum(n));
    }
    /// Field `k` of a bloblet whose type says it has one.
    fn field(&self, code: &mut Vec<Item>, k: i64) {
        self.op1(code, "field", Value::fixnum(k));
    }
    fn unit(&mut self) -> Value {
        self.heap.intern("#u")
    }
    fn prim(&self, code: &mut Vec<Item>, name: &str, n: usize) -> R<()> {
        let p = fixpt_engine::cellular::runtime_primitive(name).ok_or_else(|| format!("no runtime primitive {name}"))?;
        self.op1(code, "prim", Value::fixnum(p as i64));
        code.push(Item::Cell(Value::fixnum(n as i64)));
        Ok(())
    }
    fn unit_after(&mut self, code: &mut Vec<Item>) {
        self.op(code, "drop");
        let u = self.unit();
        self.lit(code, u);
    }
    fn done(&self, code: &mut Vec<Item>, tail: bool) {
        if tail {
            self.op(code, "return");
        }
    }

    /// The items as a word: labels placed, branches resolved (an offset
    /// counts from the cell after it).
    fn assemble(&mut self, items: &[Item], name: &str) -> R<Value> {
        let size = |i: &Item| match i {
            Item::Cell(_) => 1,
            Item::Label(_) | Item::Note(_) | Item::Op(_) | Item::Gen(..) | Item::Pack(_) | Item::Region(..) | Item::Open(_) | Item::Mask(..) | Item::Source(..) => 0,
            Item::Branch(_) | Item::ZBranch(_) => 2,
        };
        let mut at = vec![0i64; self.labels];
        let mut pos = 0;
        for i in items {
            if let Item::Label(n) = i {
                at[*n] = pos;
            }
            pos += size(i);
        }
        let mut cells = Vec::new();
        let mut pos = 0;
        self.last_notes.clear();
        self.last_ops.clear();
        self.last_facts = (Vec::new(), Vec::new());
        self.last_gens.clear();
        self.last_packs.clear();
        self.last_regions.clear();
        self.last_opens.clear();
        self.last_masks.clear();
        self.last_sources.clear();
        let mut mask_starts: HashMap<usize, usize> = HashMap::default();
        let mut source_starts: HashMap<usize, usize> = HashMap::default();
        let mut gen_starts: HashMap<usize, usize> = HashMap::default();
        let mut region_starts: HashMap<usize, usize> = HashMap::default();
        for i in items {
            match i {
                Item::Cell(x) => cells.push(*x),
                Item::Label(_) => {}
                Item::Note(k) => {
                    self.last_notes.push((pos as usize, self.notes[*k].clone()));
                    self.last_facts.0.push(self.fact_of.get(&(false, *k)).copied());
                }
                Item::Op(k) => {
                    let (name, inst) = self.ops[*k].clone();
                    self.last_ops.push((pos as usize, name, inst));
                    self.last_facts.1.push(self.fact_of.get(&(true, *k)).copied());
                }
                Item::Pack(k) => self.last_packs.push((pos as usize, self.packs[*k].clone())),
                Item::Open(k) => {
                    let (slot, t, vars) = self.opens[*k].clone();
                    self.last_opens.push((pos as usize, slot, t, vars));
                }
                Item::Region(k, true) => {
                    region_starts.insert(*k, pos as usize);
                }
                Item::Region(k, false) => {
                    if let Some(start) = region_starts.remove(k) {
                        let (form, r) = self.regions[*k];
                        self.last_regions.push((start, pos as usize, form, r));
                    }
                }
                Item::Mask(k, true) => {
                    mask_starts.insert(*k, pos as usize);
                }
                Item::Mask(k, false) => {
                    if let Some(start) = mask_starts.remove(k) {
                        self.last_masks.push((start, pos as usize));
                    }
                }
                Item::Source(k, true) => {
                    source_starts.insert(*k, pos as usize);
                }
                Item::Source(k, false) => {
                    if let Some(start) = source_starts.remove(k) {
                        self.last_sources.push((start, pos as usize, self.sources[*k]));
                    }
                }
                Item::Gen(k, true) => {
                    gen_starts.insert(*k, pos as usize);
                }
                Item::Gen(k, false) => {
                    if let Some(start) = gen_starts.remove(k) {
                        self.last_gens.push((start, pos as usize, self.gens[*k].clone(), self.last_ops.len()));
                    }
                }
                Item::Branch(n) | Item::ZBranch(n) => {
                    let r = if matches!(i, Item::Branch(_)) { "branch" } else { "0branch" };
                    cells.push(Value::fixnum(routine(r) as i64));
                    cells.push(Value::fixnum(at[*n] - (pos + 2)));
                }
            }
            pos += size(i);
        }
        let sym = self.heap.intern(name);
        self.heap.make_cellular_word(sym, &cells)
    }

    // ------------------------------------------------------- variables

    /// `n`'s newest global of the first `limit`.
    fn global(&self, n: Sym, limit: usize) -> Option<Loc> {
        self.genv_index.get(&n)?.iter().rev().find(|(i, _)| *i < limit).map(|(_, l)| *l)
    }

    /// The standard name `f` names here, if it names one: a name bound
    /// nowhere here, or `(with #%fx n)` (`c-standard-name`).
    fn standard_name(&self, f: ExpId, e: &Env) -> Option<String> {
        match *self.exp_at(f) {
            Exp::Var(n) if self.where_is(e, n).is_none() => Some(self.name(n).to_string()),
            Exp::With { module, body } if self.c.is_fx_module(module) || (self.c.is_toplevel_module(module) && self.toplevel(body).is_none()) => {
                match *self.exp_at(body) {
                    Exp::Var(n) => Some(self.name(n).to_string()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `f` without the instantiations and annotations around it (`c-bare-op`).
    fn bare_op(&self, mut f: ExpId) -> ExpId {
        loop {
            match *self.exp_at(f) {
                Exp::Proj { body, .. } => f = body,
                Exp::The { exp, .. } => f = exp,
                _ => return f,
            }
        }
    }

    fn where_is(&self, e: &Env, n: Sym) -> Option<Loc> {
        find(e, n).or_else(|| self.global(n, self.genv_limit.unwrap_or(self.genv.len())))
    }

    /// Where `(with #%toplevel n)`'s `n`, `body`, is: the program's global of
    /// that name, whatever binds it here; none, the standard binding.
    fn toplevel(&self, body: ExpId) -> Option<Loc> {
        let Exp::Var(n) = *self.exp_at(body) else { return None };
        self.global(n, self.genv_limit.unwrap_or(self.genv.len()))
    }

    fn load(&self, code: &mut Vec<Item>, l: Loc) {
        match l {
            Loc::Slot(i) => self.op1(code, "slot", Value::fixnum(i as i64)),
            Loc::Free(i) => self.op1(code, "free", Value::fixnum(i as i64)),
            Loc::Global(g) => self.op1(code, "global", g),
            Loc::Loop => unreachable!("a loop is only ever called, in tail position"),
            Loc::Pending(_) => unreachable!("a letrec sibling not made yet is only captured"),
            Loc::Lifted(_) => unreachable!("a lifted procedure is only called"),
        }
    }

    // ------------------------------------------------------ free names
    // In `compile.fx`'s order: each new name goes in front, and the parts
    // of a form are visited as it visits them.

    fn free(&self, x: ExpId, bound: &[Sym], acc: &mut Vec<Sym>) {
        let adjoin = |acc: &mut Vec<Sym>, n: Sym| {
            if !acc.contains(&n) {
                acc.insert(0, n);
            }
        };
        let with = |bound: &[Sym], ns: &[Sym]| -> Vec<Sym> {
            let mut b: Vec<Sym> = ns.iter().rev().copied().collect();
            b.extend_from_slice(bound);
            b
        };
        match self.exp_at(x).clone() {
            // A module's items see all of them, as a `letrec*`'s.
            Exp::Module(items) => {
                let mut names = Vec::new();
                for item in &items {
                    match item {
                        crate::ast::ModItem::Desc { .. } => {}
                        crate::ast::ModItem::Abs { up, down, .. } => names.extend([*up, *down]),
                        crate::ast::ModItem::Val { name, .. } => names.push(*name),
                        crate::ast::ModItem::Rec(group) => names.extend(group.iter().map(|(n, _, _)| *n)),
                    }
                }
                let inner = with(bound, &names);
                for item in items {
                    match item {
                        crate::ast::ModItem::Desc { .. } => {}
                        crate::ast::ModItem::Abs { up_fn, down_fn, .. } => {
                            self.free(up_fn, &inner, acc);
                            self.free(down_fn, &inner, acc);
                        }
                        crate::ast::ModItem::Val { init, .. } => self.free(init, &inner, acc),
                        crate::ast::ModItem::Rec(group) => {
                            for (_, _, init) in &group {
                                self.free(*init, &inner, acc);
                            }
                        }
                    }
                }
            }
            // `(with #%fx n)`, the standard `n`, and `(with #%toplevel n)`,
            // the top level's: nothing free.
            Exp::With { module, .. } if self.c.is_named_module(module) => {}
            // A module's included names, bound where it is made, from inside
            // the item (outside, `%include` is bound, and the names bound in
            // it are as good).
            Exp::With { module, body } if self.included_withs.contains(&x) && !bound.contains(&module) => self.free(body, bound, acc),
            // The module, then the body, the module's values bound in it.
            Exp::With { module, body } => {
                if !bound.contains(&module) {
                    adjoin(acc, module);
                }
                let names: Vec<Sym> = self.c.facts.with_vals.get(&x).into_iter().flatten().map(|(n, _)| *n).collect();
                self.free(body, &with(bound, &names), acc);
            }
            Exp::Var(n) => {
                if !bound.contains(&n) {
                    adjoin(acc, n);
                }
            }
            Exp::Lambda { params, body } => {
                let ps: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                self.free(body, &with(bound, &ps), acc);
            }
            Exp::App { fun, args } => {
                for a in &args {
                    self.free(*a, bound, acc);
                }
                self.free(fun, bound, acc);
            }
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => self.free(body, bound, acc),
            Exp::LetRegion { region, body, .. } => self.free(body, &with(bound, &[self.c.arena.dvar_name(region)]), acc),
            Exp::RLambda { region, lambda } => {
                self.free(lambda, bound, acc);
                self.free(region, bound, acc);
            }
            Exp::If { test, then, els } => {
                self.free(els, bound, acc);
                self.free(then, bound, acc);
                self.free(test, bound, acc);
            }
            Exp::Letrec { bindings, body } => {
                let ns: Vec<Sym> = bindings.iter().map(|(n, _, _)| *n).collect();
                let inner = with(bound, &ns);
                for (_, _, init) in &bindings {
                    self.free(*init, &inner, acc);
                }
                self.free(body, &inner, acc);
            }
            Exp::Let { bindings, body } => {
                for (_, init) in &bindings {
                    self.free(*init, bound, acc);
                }
                let ns: Vec<Sym> = bindings.iter().map(|(n, _)| *n).collect();
                self.free(body, &with(bound, &ns), acc);
            }
            Exp::Begin(items) => {
                for i in items {
                    self.free(i, bound, acc);
                }
            }
            Exp::Prompt { tag, body, handler } => {
                self.free(handler, bound, acc);
                self.free(body, bound, acc);
                self.free(tag, bound, acc);
            }
            Exp::Bloblet { args, .. } => {
                for a in args {
                    self.free(a, bound, acc);
                }
            }
            Exp::Product(fields) => {
                for (_, x) in fields {
                    self.free(x, bound, acc);
                }
            }
            Exp::Extract(x, _) | Exp::Sum(_, x) => self.free(x, bound, acc),
            Exp::TagCase { scrutinee, arms, els } => {
                if let Some((y, body)) = els {
                    self.free(body, &with(bound, &[y]), acc);
                }
                for arm in &arms {
                    self.free(arm.body, &with(bound, &arm.names()), acc);
                }
                self.free(scrutinee, bound, acc);
            }
            Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => {}
        }
    }

    // ----------------------------------------------------- expressions
    // `depth` is how many values are on the frame above its start, so the
    // next value pushed is slot `depth`. In tail position, code ends the
    // word: with a `tailcall`, or with `return` after the value.

    fn exps(&mut self, xs: &[ExpId], e: &Env, depth: usize, code: &mut Vec<Item>) -> R<usize> {
        for (i, x) in xs.iter().enumerate() {
            self.exp(*x, e, depth + i, code, false)?;
        }
        Ok(xs.len())
    }

    /// After a body whose value is on top of `n` values bound from `slot`
    /// up: the value into `slot`, the others dropped. Nothing in tail
    /// position, where `return` drops the whole frame.
    fn unbind(&self, code: &mut Vec<Item>, slot: usize, n: usize, tail: bool) {
        if tail || n == 0 {
            return;
        }
        self.op1(code, "slot!", Value::fixnum(slot as i64));
        for _ in 1..n {
            self.op(code, "drop");
        }
    }

    fn exp(&mut self, x: ExpId, e: &Env, depth: usize, code: &mut Vec<Item>, tail: bool) -> R<()> {
        // An expression whose effect checking masked: its cells marked.
        let mask = (self.certs.is_some() && self.c.facts.masked.contains(&x)).then(|| {
            self.masks_made += 1;
            code.push(Item::Mask(self.masks_made, true));
            self.masks_made
        });
        // Its cells, by its span, for what the verifier says of them.
        let source = self.certs.is_some().then(|| {
            self.sources.push(self.c.arena.span_of(x));
            code.push(Item::Source(self.sources.len() - 1, true));
            self.sources.len() - 1
        });
        // A value generalized over binders, made instantiated at them
        // (`NodeFacts::gen_values`): where, said for the verifier, as a
        // `plambda`'s.
        let mut gens = Vec::new();
        if self.certs.is_some()
            && !tail
            && let Some(levels) = self.c.facts.gen_values.get(&x).cloned()
        {
            for binders in levels {
                self.gens.push(binders);
                gens.push(self.gens.len() - 1);
                code.push(Item::Gen(self.gens.len() - 1, true));
            }
        }
        self.exp_noted(x, e, depth, code, tail)?;
        for k in gens.into_iter().rev() {
            code.push(Item::Gen(k, false));
        }
        if let Some(k) = source {
            code.push(Item::Source(k, false));
        }
        if let Some(k) = mask {
            code.push(Item::Mask(k, false));
        }
        Ok(())
    }

    fn exp_noted(&mut self, x: ExpId, e: &Env, depth: usize, code: &mut Vec<Item>, tail: bool) -> R<()> {
        let start = code.len();
        self.exp_unnoted(x, e, depth, code, tail)?;
        // A procedure of the built-in scheduler, through its form
        // (`library_type`): at the form's type, which says nothing of the
        // scheduler's private regions. Trusted, not proved: an assumption
        // the verifier names.
        if self.certs.is_some()
            && !tail
            && let Exp::With { module, body } = *self.exp_at(x)
            && let Some(t) = self.c.library_type(module, body)
        {
            self.ops.push(("%trust".to_string(), vec![crate::ast::D::Type(t)]));
            code.push(Item::Op(self.ops.len() - 1));
        }
        // A polymorphic value used at an instance (not called): what
        // checking instantiated it at, applied to it where it is made.
        if self.certs.is_some()
            && !tail
            && let Some(inst) = self.c.facts.value_insts.get(&x).cloned()
        {
            self.ops.push(("%inst".to_string(), inst));
            self.fact_of.insert((true, self.ops.len() - 1), (x, Fact::ValueInsts));
            code.push(Item::Op(self.ops.len() - 1));
        }
        // Where ways join inside it, its value's type, asserted where it
        // ends: what the verifier's join rule cannot give.
        if self.certs.is_some()
            && !tail
            && code[start..].iter().any(|i| matches!(i, Item::Label(_)))
            && let Some(&t) = self.c.facts.types.get(&x)
        {
            self.notes.push(vec![crate::typed_cells::Prop::Has(crate::typed_cells::Term::Slot(depth), t)]);
            self.fact_of.insert((false, self.notes.len() - 1), (x, Fact::Type));
            code.push(Item::Note(self.notes.len() - 1));
        }
        Ok(())
    }

    fn exp_unnoted(&mut self, x: ExpId, e: &Env, depth: usize, code: &mut Vec<Item>, tail: bool) -> R<()> {
        // A procedure converted to a convention: made, then given to
        // `%fx26-convert` with what it is converted to.
        if let Some(k) = self.c.facts.conversion_code(x) {
            self.exp_as_is(x, e, depth, code, false)?;
            self.int(code, k);
            self.prim(code, "%fx26-convert", 2)?;
            self.done(code, tail);
            return Ok(());
        }
        // A module reshaped (`Checker::reshape`): made, then a product of
        // the values the type wanted has, by position.
        if let Some(at) = self.c.facts.reshaped.get(&x).cloned() {
            self.exp_as_is(x, e, depth, code, false)?;
            self.int(code, 37);
            for i in &at {
                self.op1(code, "slot", Value::fixnum(depth as i64));
                // A path: a value of the module that is one of its values.
                let (k, j) = i.steps();
                self.field(code, k as i64 + 2);
                if let Some(j) = j {
                    self.field(code, j as i64 + 2);
                }
            }
            self.note_made(x, code);
            self.prim(code, "%make-frozen", 1 + at.len())?;
            self.unbind(code, depth, 1, false);
            self.done(code, tail);
            return Ok(());
        }
        self.exp_as_is(x, e, depth, code, tail)
    }

    fn exp_as_is(&mut self, x: ExpId, e: &Env, depth: usize, code: &mut Vec<Item>, tail: bool) -> R<()> {
        match self.exp_at(x).clone() {
            // `(with #%fx n)` where `n` is shadowed (where it is not, the
            // checker made it the plain `n`): the standard `n`.
            // `(with #%toplevel n)` where `n` is shadowed: the top level's
            // `n`, the program's global, else the standard binding
            // (`typed-macros.md`, item 5).
            Exp::With { module, body } if self.c.is_toplevel_module(module) && self.toplevel(body).is_some() => {
                let l = self.toplevel(body).expect("matched");
                self.load(code, l);
                self.done(code, tail);
            }
            Exp::With { module, body } if self.c.is_named_module(module) => {
                let Exp::Var(n) = *self.exp_at(body) else { return Err("`(with #%fx name)`".into()) };
                match self.name(n) {
                    "nil" | "no-pair" => self.lit(code, Value::NULL),
                    name => {
                        let name = name.to_string();
                        self.standard_value(&name, code)?;
                    }
                }
                self.done(code, tail);
            }
            Exp::Var(n) => {
                match self.where_is(e, n) {
                    Some(l) => self.load(code, l),
                    None if matches!(self.name(n), "nil" | "no-pair") => self.lit(code, Value::NULL),
                    None => {
                        let name = self.name(n).to_string();
                        self.standard_value(&name, code)?;
                    }
                }
                self.done(code, tail);
            }
            Exp::Int(n) => {
                self.int(code, n);
                self.done(code, tail);
            }
            Exp::Bool(b) => {
                self.lit(code, Value::boolean(b));
                self.done(code, tail);
            }
            Exp::Str(s) => {
                let v = self.heap.make_string(&s);
                self.lit(code, v);
                self.done(code, tail);
            }
            Exp::Char(ch) => {
                self.lit(code, Value::char(ch));
                self.done(code, tail);
            }
            Exp::Float(x) => {
                let v = self.heap.make_flonum(x);
                self.lit(code, v);
                self.done(code, tail);
            }
            Exp::Symbol(s) => {
                let v = self.heap.intern(self.c.interner.name(s));
                self.lit(code, v);
                self.done(code, tail);
            }
            Exp::Quote { datum, .. } => {
                let v = self.quote_at(x, &datum);
                self.lit(code, v);
                self.done(code, tail);
            }
            // A value made where it was checked (`TODO.md` §360): its
            // datum, noted at it, as `%identity-of` gives it, which the
            // verifier takes at the node's type (`note_op`).
            Exp::Materialize { .. } => {
                let (_, q) = self.c.facts.shown.get(&x).ok_or("a materialized value with nothing noted")?;
                let q = *q;
                self.standard(x, "%identity-of", &[q], e, depth, code)?;
                self.done(code, tail);
            }
            Exp::Unit => {
                let u = self.unit();
                self.lit(code, u);
                self.done(code, tail);
            }
            Exp::Lambda { params, body } => {
                let ps: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                self.lambda(&ps, body, e, depth, code, None, None)?;
                self.done(code, tail);
            }
            Exp::RLambda { region, lambda } => {
                let Exp::Lambda { params, body } = self.exp_at(lambda).clone() else { unreachable!("parsed") };
                let ps: Vec<Sym> = params.iter().map(|(n, _)| *n).collect();
                self.lambda(&ps, body, e, depth, code, None, Some(region))?;
                self.done(code, tail);
            }
            // A lambda applied at once, to as many arguments as it has
            // parameters: a `let`, with no closure made and no call.
            Exp::App { fun, args } if let Some((ps, lbody)) = self.applied_lambda(fun, args.len()) => {
                let bindings: Vec<(Sym, ExpId)> = ps.into_iter().zip(args.iter().copied()).collect();
                self.let_(&bindings, lbody, e, depth, code, tail)?;
            }
            Exp::App { fun, args } => self.app(x, fun, &args, e, depth, code, tail)?,
            // A `plambda`'s value, made purely, is polymorphic: where it is
            // made, said for the verifier.
            Exp::PLambda { body, binders } if self.certs.is_some() && !tail => {
                self.gens.push(binders);
                let k = self.gens.len() - 1;
                code.push(Item::Gen(k, true));
                self.exp(body, e, depth, code, tail)?;
                code.push(Item::Gen(k, false));
            }
            // A `proj`, its value's outermost binders instantiated at its
            // arguments: said for the verifier.
            // In tail position too, of a value, not a call: the value, the
            // note, then the return.
            Exp::Proj { body, args } if self.certs.is_some() && (!tail || !matches!(self.exp_at(body), Exp::App { .. })) => {
                self.exp(body, e, depth, code, false)?;
                // As checking took them (`NodeFacts::proj_args`), else as
                // written.
                let args = self.c.facts.proj_args.get(&x).cloned().unwrap_or(args);
                self.ops.push(("%proj".to_string(), args));
                self.fact_of.insert((true, self.ops.len() - 1), (x, Fact::ProjArgs));
                code.push(Item::Op(self.ops.len() - 1));
                self.done(code, tail);
            }
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => {
                self.exp(body, e, depth, code, tail)?
            }
            // The region's name bound in a slot, as a `let`'s, to a region
            // entered (an arena, or a reap), and left with the body's value,
            // which is so not in tail position.
            Exp::LetRegion { form, region, body } => {
                // Where its scope is, for the verifier.
                let k = self.certs.is_some().then(|| {
                    self.regions.push((form, region));
                    self.regions.len() - 1
                });
                if let Some(k) = k {
                    code.push(Item::Region(k, true));
                }
                let Some(enter) = form.enter() else {
                    // A region for analysis only: nothing at run time.
                    self.exp(body, e, depth, code, tail)?;
                    if let Some(k) = k {
                        code.push(Item::Region(k, false));
                    }
                    return Ok(());
                };
                let mut inner = e.clone();
                inner.push((self.c.arena.dvar_name(region), Loc::Slot(depth)));
                self.prim(code, enter, 0)?;
                self.exp(body, &inner, depth + 1, code, false)?;
                self.prim(code, "%region-exit", 2)?;
                if let Some(k) = k {
                    code.push(Item::Region(k, false));
                }
                self.done(code, tail);
            }
            Exp::If { test, then, els } => {
                let (no, end) = (self.fresh(), self.fresh());
                self.exp(test, e, depth, code, false)?;
                code.push(Item::ZBranch(no));
                self.exp(then, e, depth, code, tail)?;
                if !tail {
                    code.push(Item::Branch(end));
                }
                code.push(Item::Label(no));
                self.exp(els, e, depth, code, tail)?;
                code.push(Item::Label(end));
            }
            Exp::Let { bindings, body } => self.let_(&bindings, body, e, depth, code, tail)?,
            Exp::Letrec { bindings, body } if self.lift(x, &bindings, body, e, tail)?.is_some() => {
                let ks = self.lift(x, &bindings, body, e, tail)?.expect("lifted");
                let mut inner = e.clone();
                inner.extend(bindings.iter().zip(&ks).map(|((g, _, _), k)| (*g, Loc::Lifted(*k))));
                self.exp(body, &inner, depth, code, tail)?;
            }
            Exp::Letrec { bindings, body } => {
                let inner = self.letrec_group(&bindings, e, depth, code)?;
                let n = bindings.len();
                self.exp(body, &inner, depth + n, code, tail)?;
                self.unbind(code, depth, n, tail);
            }
            // A module: its items made in slots in order, as a `letrec*`'s
            // (`crate::modorder`): a lambda naming an item not made yet
            // captures it once it is made, as a `letrec`'s siblings are
            // (`module_closure`); then the product of its values
            // (`docs/research/first-class-modules.md`).
            Exp::Module(items) => {
                let lambdas = self.c.module_lambdas(&items);
                let is_lambda = |n: Sym, i: usize| lambdas.iter().any(|(m, _, _, at)| *m == n && *at == i);
                // The included names, in slots after `%include`'s.
                let pre = self.note_included(&items);
                // Each name's slot, in written order.
                let mut slots: Vec<(Sym, usize)> = Vec::new();
                for (i, item) in items.iter().enumerate() {
                    let d = depth + slots.len();
                    match item {
                        crate::ast::ModItem::Desc { .. } => {}
                        crate::ast::ModItem::Abs { up, down, .. } => slots.extend([(*up, d), (*down, d + 1)]),
                        crate::ast::ModItem::Val { name, .. } => slots.push((*name, d)),
                        crate::ast::ModItem::Rec(group) => slots.extend(group.iter().enumerate().map(|(k, (n, _, _))| (*n, d + k))),
                    }
                    if i == 0 {
                        slots.extend(pre.iter().enumerate().map(|(k, (n, _))| (*n, d + 1 + k)));
                    }
                }
                let (mut inner, mut made, mut vals) = (e.clone(), 0, Vec::new());
                // Closures to finish: (closure's slot, free value, slot it waits for).
                let mut waiting: Vec<(usize, usize, usize)> = Vec::new();
                for (i, item) in items.iter().enumerate() {
                    let made_here: Vec<(Sym, ExpId)> = match item {
                        crate::ast::ModItem::Desc { .. } => Vec::new(),
                        crate::ast::ModItem::Abs { up, down, up_fn, down_fn, .. } => vec![(*up, *up_fn), (*down, *down_fn)],
                        crate::ast::ModItem::Val { name, init, .. } => vec![(*name, *init)],
                        crate::ast::ModItem::Rec(group) => group.iter().map(|(n, _, x)| (*n, *x)).collect(),
                    };
                    for (n, x) in made_here {
                        let d = depth + made;
                        let later: Vec<(Sym, usize)> = slots[made..].to_vec();
                        if is_lambda(n, i) && self.names_any(x, &later) {
                            let ps = self.module_closure(n, x, &inner, &later, d, code)?;
                            waiting.extend(ps.into_iter().map(|(j, s)| (d, j, s)));
                        } else {
                            // Its word named for the member, as a `let`'s
                            // for what it binds (the Mac team's, `TODO.md`
                            // §255), not `lambda`.
                            self.bind_name = Some(n);
                            let r = self.exp(x, &inner, d, code, false);
                            self.bind_name = None;
                            r?;
                        }
                        inner.push((n, Loc::Slot(d)));
                        // Opened as checking bound it, as a `let`'s is.
                        if self.certs.is_some()
                            && matches!(item, crate::ast::ModItem::Val { .. })
                            && let Some((t, vars)) = self.c.facts.let_opened.get(&x).cloned()
                        {
                            self.opens.push((d, t, vars));
                            code.push(Item::Open(self.opens.len() - 1));
                        }
                        if !matches!(item, crate::ast::ModItem::Abs { .. }) {
                            vals.push(d);
                        }
                        made += 1;
                        // Each closure that waited for this one, given it.
                        for (c, j, _) in waiting.iter().filter(|(_, _, s)| *s == d) {
                            self.op1(code, "slot", Value::fixnum(d as i64));
                            self.op1(code, "slot", Value::fixnum(*c as i64));
                            self.adapted(code)?;
                            self.int(code, (CLOSURE_FREE0 + j) as i64);
                            self.op(code, "field!");
                        }
                    }
                    if i == 0 {
                        for (n, k) in &pre {
                            self.op1(code, "slot", Value::fixnum(depth as i64));
                            self.field(code, *k as i64 + 2);
                            inner.push((*n, Loc::Slot(depth + made)));
                            made += 1;
                        }
                    }
                }
                self.int(code, 37);
                for s in &vals {
                    self.op1(code, "slot", Value::fixnum(*s as i64));
                }
                // The items' product, of the type checking gave it; the
                // module's own, picked from it, follows (`reshaped`).
                if self.certs.is_some()
                    && let Some(&raw) = self.c.facts.module_raw.get(&x)
                {
                    self.ops.push(("%make".to_string(), vec![crate::ast::D::Type(raw)]));
                    code.push(Item::Op(self.ops.len() - 1));
                }
                self.prim(code, "%make-frozen", 1 + vals.len())?;
                self.done(code, tail);
                self.unbind(code, depth, made, tail);
            }
            // `with`: the module's values the body names, by position, in
            // slots.
            Exp::With { body, .. } if self.included_withs.contains(&x) => self.exp(body, e, depth, code, tail)?,
            Exp::With { module, body } => {
                let names = self.c.facts.with_vals.get(&x).cloned().ok_or("a `with` the checker did not see")?;
                let m = self.where_is(e, module).ok_or("a `with` of an unbound module")?;
                let mut inner = e.clone();
                for (k, (n, i)) in names.iter().enumerate() {
                    self.load(code, m);
                    self.field(code, *i as i64 + 2);
                    inner.push((*n, Loc::Slot(depth + k)));
                }
                // Each member module opened as checking bound it, as a
                // `let`'s is (`Facts::with_opened`).
                if self.certs.is_some() {
                    for (k, t, vars) in self.c.facts.with_opened.get(&x).cloned().unwrap_or_default() {
                        self.opens.push((depth + k, t, vars));
                        code.push(Item::Open(self.opens.len() - 1));
                    }
                }
                self.exp(body, &inner, depth + names.len(), code, tail)?;
                self.unbind(code, depth, names.len(), tail);
            }
            Exp::Begin(items) => self.begin(&items, e, depth, code, tail)?,
            Exp::Prompt { tag, body, handler } => {
                self.exp(tag, e, depth, code, false)?;
                self.exp(handler, e, depth + 1, code, false)?;
                self.lambda(&[], body, e, depth + 2, code, None, None)?;
                self.op(code, "prompt");
                self.done(code, tail);
            }
            Exp::Bloblet { op, args } => {
                self.bloblet(x, op, &args, e, depth, code)?;
                self.done(code, tail);
            }
            Exp::Product(fields) => {
                self.int(code, 37);
                for (i, (_, f)) in fields.iter().enumerate() {
                    self.exp(*f, e, depth + 1 + i, code, false)?;
                }
                self.note_made(x, code);
                self.prim(code, "%make-frozen", 1 + fields.len())?;
                self.done(code, tail);
            }
            Exp::Extract(p, _) => {
                let d = *self.c.facts.datum.get(&x).ok_or("an extract the checker did not see")?;
                self.exp(p, e, depth, code, false)?;
                match d {
                    // A blobref's field: one at its offset.
                    Datum::BlobrefField(at) => {
                        self.int(code, at as i64);
                        self.prim(code, "%suffix-ref+", 2)?;
                    }
                    Datum::Field(i) => self.field(code, i as i64 + 2),
                    _ => return Err("an extract's datum is a field".into()),
                }
                self.done(code, tail);
            }
            Exp::Sum(t, v) => {
                self.int(code, 36);
                let sym = self.heap.intern(self.c.interner.name(t));
                self.lit(code, sym);
                self.exp(v, e, depth + 2, code, false)?;
                self.note_made(x, code);
                self.prim(code, "%make-frozen", 3)?;
                self.done(code, tail);
            }
            // A blobref to a flat sum (`TODO.md` §77): its tag read once, as
            // a label, into the slot after it.
            Exp::TagCase { scrutinee, arms, els } if let Some(&Datum::Layout(k)) = self.c.facts.datum.get(&x) => {
                let end = self.fresh();
                self.exp(scrutinee, e, depth, code, false)?;
                self.op1(code, "slot", Value::fixnum(depth as i64));
                self.int(code, k as i64);
                self.prim(code, "%fx26-flat-tag", 2)?;
                self.flat_arms(&arms, &els, k, e, depth, code, tail, end)?;
                code.push(Item::Label(end));
            }
            // On the standard `mapping-lookup`'s call (`TODO.md` §324): the
            // entry it would make a sum of, or `#f`, in the sum's slot, so
            // that it allocates nothing (`c-tagcase`).
            Exp::TagCase { scrutinee, arms, els } => {
                let end = self.fresh();
                let name = self.standard_name(self.bare_op(app_op(&self.c.arena, scrutinee)), e);
                let entry = mapping_lookup_args(&self.c.arena, scrutinee, &arms, name.as_deref());
                match &entry {
                    Some(args) => {
                        self.exps(args, e, depth, code)?;
                        // The verifier takes the entry as the sum the lookup
                        // gives (`typed_cells`).
                        self.note_op(scrutinee, "mapping-lookup", code);
                        self.prim(code, "%fx26-mapping-entry", 2)?;
                    }
                    None => self.exp(scrutinee, e, depth, code, false)?,
                }
                self.arms(&arms, &els, e, depth, code, tail, end, entry.is_some())?;
                code.push(Item::Label(end));
            }
        }
        Ok(())
    }

    fn begin(&mut self, es: &[ExpId], e: &Env, depth: usize, code: &mut Vec<Item>, tail: bool) -> R<()> {
        match es {
            [] => {
                let u = self.unit();
                self.lit(code, u);
                self.done(code, tail);
            }
            [last] => self.exp(*last, e, depth, code, tail)?,
            [first, rest @ ..] => {
                self.exp(*first, e, depth, code, false)?;
                self.op(code, "drop");
                self.begin(rest, e, depth, code, tail)?;
            }
        }
        Ok(())
    }

    /// A lambda: its free values pushed, then its word closed over them;
    /// or, with a `region` (an `rlambda`'s), that region first, and the
    /// closure made there by `%region-closure h fv … w`. `own` is the
    /// `letrec` name it is bound to, whose tail calls in its body are loops.
    /// What it gives: for each `letrec` sibling it captured before the
    /// sibling was made, its free value's index and the slot the sibling
    /// will be in.
    #[allow(clippy::too_many_arguments)]
    fn lambda(
        &mut self,
        params: &[Sym],
        body: ExpId,
        e: &Env,
        depth: usize,
        code: &mut Vec<Item>,
        own: Option<Sym>,
        region: Option<ExpId>,
    ) -> R<Vec<(usize, usize)>> {
        if let Some(r) = region {
            self.exp(r, e, depth, code, false)?;
        }
        let (w, fv) = self.lambda_word(params, body, e, own)?;
        self.last_word = w;
        // Each captured value, as the closure will hold it.
        let mut patches = Vec::new();
        for (j, n) in fv.iter().enumerate() {
            match find(e, *n).expect("found") {
                Loc::Slot(i) => self.op1(code, "slot", Value::fixnum(i as i64)),
                Loc::Free(i) => self.op1(code, "free", Value::fixnum(i as i64)),
                Loc::Pending(sibling) => {
                    self.lit(code, Value::FALSE);
                    patches.push((j, sibling));
                }
                Loc::Global(_) | Loc::Loop | Loc::Lifted(_) => return Err("a global is not captured".into()),
            }
        }
        if region.is_some() {
            self.lit(code, w);
            self.prim(code, self.region_closure_prim(), fv.len() + 2)?;
        } else {
            self.op1(code, self.closure_routine(), w);
            code.push(Item::Cell(Value::fixnum(fv.len() as i64)));
        }
        Ok(patches)
    }

    /// Whether the program's convention is native: then every `lambda` of
    /// it, and every standard operation as a value, is typed `native`
    /// (each takes the program's convention), so every closure cellular
    /// code makes is made so (`nclosure`, `TODO.md` §97), its own thunks'
    /// too, for one rule; a place's in that place (`%region-nclosure`).
    fn native_program(&self) -> bool {
        self.c.conv_default == Conv::Native
    }

    /// The stack routine that makes a closure: `nclosure` in a program
    /// whose convention is native, else `closure`.
    fn closure_routine(&self) -> &'static str {
        if self.native_program() { "nclosure" } else { "closure" }
    }

    /// The primitive that makes a closure in a place (an `rlambda`'s):
    /// `%region-nclosure` in a program whose convention is native, its
    /// adapter in the same place; else `%region-closure`.
    fn region_closure_prim(&self) -> &'static str {
        if self.native_program() { "%region-nclosure" } else { "%region-closure" }
    }

    /// Of the closure on top, made by `lambda` for a `letrec`'s patch: in
    /// a program whose convention is native, the cellular closure its
    /// adapter calls (`%fx26-adapted`), which the patch writes into.
    fn adapted(&mut self, code: &mut Vec<Item>) -> R<()> {
        if self.native_program() {
            self.prim(code, "%fx26-adapted", 1)?;
        }
        Ok(())
    }

    /// A lambda's word, and the names its closure captures, in order; with
    /// its register code as its twin when this compiler makes register code.
    /// The names a closure of a lambda made in `e` captures, in order: its
    /// free names that are locals there, not globals or standard ones, nor
    /// a loop, which is not a value. (A definition's own global, in its
    /// body's names, is still a global.)
    fn captured(&self, params: &[Sym], body: ExpId, e: &Env) -> Vec<Sym> {
        let mut free = Vec::new();
        self.free(body, &params.iter().rev().copied().collect::<Vec<_>>(), &mut free);
        self.with_lifted_names(&mut free, params, e);
        free.into_iter().filter(|n| matches!(find(e, *n), Some(l) if l != Loc::Loop && !matches!(l, Loc::Global(_) | Loc::Lifted(_)))).collect()
    }

    /// `free` with, for each lifted procedure in it, the names its calls
    /// pass (not `params`), after: code that calls one needs them too.
    fn with_lifted_names(&self, free: &mut Vec<Sym>, params: &[Sym], e: &Env) {
        let lifted: Vec<usize> = free.iter().filter_map(|n| match find(e, *n) {
            Some(Loc::Lifted(k)) => Some(k),
            _ => None,
        }).collect();
        for k in lifted {
            for a in &self.lifts[k].added {
                if !free.contains(a) && !params.contains(a) {
                    free.push(*a);
                }
            }
        }
    }

    fn lambda_word(&mut self, params: &[Sym], body: ExpId, e: &Env, own: Option<Sym>) -> R<(Value, Vec<Sym>)> {
        let outer_made = std::mem::take(&mut self.made);
        let made = self.lambda_word_in(params, body, e, own);
        self.made = outer_made;
        let (w, fv) = made?;
        let own = own.filter(|f| !params.contains(f));
        let made = Made { body, params: params.to_vec(), own, word: w, fv: fv.clone() };
        if self.spec.is_none() {
            self.form_made.push(made.clone());
        }
        self.made.push(made);
        Ok((w, fv))
    }

    /// The word the stack code of the body being compiled made for this
    /// lambda, if it made one here.
    fn made_word(&self, params: &[Sym], body: ExpId, e: &Env, own: Option<Sym>) -> Option<(Value, Vec<Sym>)> {
        let fv = self.captured(params, body, e);
        let own = own.filter(|f| !params.contains(f));
        // This body's own, first; then any the form's stack code made (a join
        // point's body, compiled in its letrec's procedure's register code).
        let same = |m: &&Made| m.body == body && m.params == params && m.own == own && m.fv == fv;
        self.reuse.iter().find(same).or_else(|| self.form_made.iter().find(same)).map(|m| (m.word, fv))
    }

    fn lambda_word_in(&mut self, params: &[Sym], body: ExpId, e: &Env, own: Option<Sym>) -> R<(Value, Vec<Sym>)> {
        let named = self.word_name.take();
        let bound = self.bind_name.take();
        // Named for the definition it is in, and the name it is bound to
        // there (`letrec`'s or `let`'s), or `lambda`: `k-check/walk`. Its
        // inner lambdas are named within it.
        let base = named.clone().unwrap_or_else(|| {
            let inner = own.or(bound).map_or("lambda", |f| self.c.interner.name(f));
            self.scope_name.as_ref().map_or_else(|| inner.to_string(), |s| format!("{s}/{inner}"))
        });
        let outer_scope = self.scope_name.replace(base.clone());
        let r = self.lambda_word_named(params, body, e, own, named, base);
        self.scope_name = outer_scope;
        r
    }

    fn lambda_word_named(&mut self, params: &[Sym], body: ExpId, e: &Env, own: Option<Sym>, named: Option<String>, base: String) -> R<(Value, Vec<Sym>)> {
        let defining = self.defining.take();
        // What it captures, as the middle phase decided (`procs`); decided
        // here only where it did not, in register code's own lambdas.
        let fv = match self.planned_fv(params, body) {
            Some(fv) => {
                if self.plan_check {
                    let found = self.captured(params, body, e);
                    self.plan_check_lambda(params, body, own, &found);
                }
                fv
            }
            None => self.captured(params, body, e),
        };
        // A parameter of the same name hides the procedure.
        let own = own.filter(|f| !params.contains(f));
        let added = std::mem::take(&mut self.lifting_added);
        // Lifted procedures are known everywhere inside: they are constants.
        let mut inner: Env = e.iter().filter(|(_, l)| matches!(l, Loc::Lifted(_))).copied().collect();
        // A `letrec`-bound procedure's own name: a loop, where it is only
        // called so. (A top-level definition's own name is its global, as
        // any use of it is: a redefinition may change what it holds.)
        if let Some(f) = own.filter(|f| !fv.contains(f)) {
            inner.push((f, Loc::Loop));
        }
        inner.extend(params.iter().enumerate().map(|(i, p)| (*p, Loc::Slot(i))));
        inner.extend(fv.iter().enumerate().map(|(i, n)| (*n, Loc::Free(i))));
        let this = match own {
            Some(f) => Some(This { name: f, loc: find(&inner, f).expect("bound"), params: params.len(), start: self.fresh(), added }),
            None => None,
        };
        let mut body_code = Vec::new();
        if let Some(t) = this {
            body_code.push(Item::Label(t.start));
        }
        let outer = std::mem::replace(&mut self.this, this);
        let compiled = self.exp(body, &inner, params.len(), &mut body_code, true);
        self.this = outer;
        compiled?;
        // Unless a global's, named for where its body starts too, so that a
        // profile can say which. (A body read from another file, a
        // module's, `load-module`: named for that file and where in it.)
        let span = self.c.arena.span_of(body);
        let start = self.char_at(span).filter(|_| span.file.0 == 0).unwrap_or(u32::MAX);
        let name = named.unwrap_or_else(|| match self.char_at(span) {
            Some(start) if span.file.0 == 0 => format!("{base}@{start}"),
            _ => format!("{base}@{}:{}", span.file.0, self.loaded_char_at(span)),
        });
        let w = self.assemble(&body_code, &name)?;
        self.certify_lambda(w, params, body, &fv);
        // For bisecting a fault: with `FIXPT_REG_RANGE=lo-hi,…`, only the
        // lambdas whose bodies start in those character ranges get register
        // code; a body in a module's file (`load-module`) at its file number
        // times 10,000,000 and its character there.
        let at = if span.file.0 == 0 { start as u64 } else { span.file.0 as u64 * 10_000_000 + self.loaded_char_at(span) as u64 };
        let in_range = std::env::var("FIXPT_REG_RANGE").ok().map(|r| {
            r.split(',').any(|part| {
                part.split_once('-')
                    .and_then(|(lo, hi)| Some((lo.parse::<u64>().ok()?..hi.parse::<u64>().ok()?).contains(&at)))
                    .unwrap_or(false)
            })
        });
        if self.registers && in_range != Some(false) {
            let made = std::mem::take(&mut self.made);
            self.twins.push(Twin::Lambda { params: params.to_vec(), body, inner, this, own: defining.map(|n| (n, w)), name, w, made, copy: None });
        }
        Ok((w, fv))
    }

    // ------------------------------------------------- known procedures

    /// The parameters and body of `x`, when it is a lambda under any type
    /// abstractions, ascriptions and conversions, which compile to nothing; and its
    /// region, when it is an `rlambda`.
    /// Where `span` starts in its module's file (`load-module`), in
    /// characters, as the FX-26 compiler places it.
    fn loaded_char_at(&self, span: fixpt_read::Span) -> u32 {
        span.start
    }

    /// Where `span` starts in the program's text, in characters; none if
    /// past its end.
    fn char_at(&self, span: fixpt_read::Span) -> Option<u32> {
        (span.start <= self.chars).then_some(span.start)
    }

    /// `(define name (with m f))`, `m` a top-level module whose member `f`
    /// is small and names no other member: `name` inlined where called as
    /// `f` is, behind the same guard, the global holding `f`'s closure
    /// (`TODO.md` §38). Members that name others are called.
    fn reexport_inline(&mut self, name: Sym, exp: ExpId) {
        let Exp::With { module, body } = *self.exp_at(exp) else { return };
        let Exp::Var(f) = *self.exp_at(body) else { return };
        let Some((_, genv_len, ms)) = self.modules.iter().find(|(m, _, _)| *m == module) else { return };
        let Some((_, params, body)) = ms.iter().find(|(n, _, _)| *n == f) else { return };
        let (params, body, genv_len) = (params.clone(), *body, *genv_len);
        let stays = self.c.interner.get("stay-cellular").is_some_and(|s| self.mentions(body, s));
        if !stays && self.inline_room(body, INLINE_LIMIT) >= 0 && !self.mentions(body, f) {
            self.inlines.push(Inline { name, params, body, genv_len, member: false, guard: None });
        }
    }

    /// Definition `(define m exp)`: the members a re-export of `m` may
    /// inline kept by `m` (`modules`), if `exp` is a module, or a global
    /// kept so, whose value `m` is. As `compile-programs.fx`'s
    /// `c-keep-members!`.
    fn keep_members(&mut self, m: Sym, exp: ExpId) {
        let genv_len = self.genv.len();
        let found = match self.exp_at(exp).clone() {
            Exp::Module(items) => (genv_len, self.member_inlines(&items, &Vec::new(), &self.included_names(&items).0.iter().map(|(n, _)| *n).collect::<Vec<_>>())),
            Exp::Var(g) => match self.modules.iter().find(|(n, _, _)| *n == g) {
                Some((_, len, ms)) => (*len, ms.clone()),
                None => return,
            },
            _ => return,
        };
        if !found.1.is_empty() {
            self.modules.push((m, found.0, found.1));
        }
    }

    /// With `FIXPT_PLAN_CHECK`: top-level form `x`'s plan, for its compile to
    /// be checked against.
    fn plan_for(&mut self, x: ExpId) {
        self.plan = Some(self.plan_top(x));
        self.form_made.clear();
        // None of a form whose compile failed.
        self.twins.clear();
    }

    /// The next lambda's word named for global `name`, whose definition it
    /// is, rather than for where its body starts: so that a profile, a
    /// disassembly or a fault says which procedure (`fixpt_native::symbols`).
    fn name_word_for(&mut self, name: Sym) {
        self.word_name = Some(self.c.interner.name(name).to_string());
    }

    fn lambda_of(&self, mut x: ExpId) -> Option<(Vec<Sym>, ExpId, Option<ExpId>)> {
        let mut region = None;
        loop {
            match self.exp_at(x) {
                Exp::PLambda { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => x = *body,
                Exp::RLambda { region: r, lambda } => {
                    region = Some(*r);
                    x = *lambda;
                }
                Exp::Lambda { params, body } => return Some((params.iter().map(|(n, _)| *n).collect(), *body, region)),
                _ => return None,
            }
        }
    }

    fn mentions(&self, x: ExpId, n: Sym) -> bool {
        let mut acc = Vec::new();
        self.free(x, &[], &mut acc);
        acc.contains(&n)
    }

    /// How many of `n` parser-tree nodes are left once `x`'s are counted,
    /// as `compile.fx`'s `c-inline-room` counts them: negative, and counted
    /// no further, once they run out, or at a form that makes a closure,
    /// which an inlined body would have to capture its slots in; or at an
    /// expression whose value is changed as it is given (converted to a
    /// convention, a module reshaped) or a `stage`'s code, which its form's
    /// facts say how to make: a driver that compiles form by form (the REPL
    /// in the native convention, `compile-note-inline!`) keeps a body to
    /// inline into later forms, whose facts are theirs (`TODO.md` §352).
    fn inline_room(&self, x: ExpId, n: i64) -> i64 {
        self.room(x, n, false)
    }

    /// The same, a `with` counted as its body (`withs`): what a fast
    /// version asks, since a `with` makes no closure (`TODO.md` §42: its
    /// module's constants folded).
    fn room(&self, x: ExpId, n: i64, withs: bool) -> i64 {
        let n = n - 1;
        if n < 0 {
            return n;
        }
        let all = |xs: &[ExpId], n: i64| xs.iter().fold(n, |n, a| if n < 0 { n } else { self.room(*a, n, withs) });
        // A `display`'s or `write`'s description is its form's fact too
        // (`NodeFacts::shown`, `TODO.md` §357).
        if self.c.facts.changed(x) || self.c.facts.staged.contains_key(&x) || self.c.facts.shown.contains_key(&x) {
            return -1;
        }
        match self.exp_at(x).clone() {
            Exp::With { body, .. } if withs => self.room(body, n, withs),
            Exp::Lambda { .. } | Exp::RLambda { .. } | Exp::Letrec { .. } | Exp::Prompt { .. } | Exp::Module(_) | Exp::With { .. } => -1,
            // A standard operation called is a node; as a value it is a
            // closure of a word that the stack code of a form inlining
            // the body would not have made (`standard_word`), so none.
            Exp::App { fun, args } => all(&args, if matches!(*self.exp_at(fun), Exp::Var(_)) { n - 1 } else { self.room(fun, n, withs) }),
            Exp::Var(v) if Self::has_standard_value(self.c.interner.name(v)) => -1,
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => self.room(body, n, withs),
            Exp::LetRegion { body, .. } => self.room(body, n, withs),
            Exp::If { test, then, els } => all(&[then, els], self.room(test, n, withs)),
            Exp::Let { bindings, body } => all(&[body], all(&bindings.iter().map(|(_, i)| *i).collect::<Vec<_>>(), n)),
            Exp::Begin(items) => all(&items, n),
            Exp::Bloblet { args, .. } => all(&args, n),
            Exp::Product(fields) => all(&fields.iter().map(|(_, x)| *x).collect::<Vec<_>>(), n),
            Exp::Extract(x, _) | Exp::Sum(_, x) => self.room(x, n, withs),
            Exp::TagCase { scrutinee, arms, els } => {
                let n = all(&arms.iter().map(|a| a.body).collect::<Vec<_>>(), self.room(scrutinee, n, withs));
                all(&els.map(|(_, b)| b).into_iter().collect::<Vec<_>>(), n)
            }
            Exp::Var(_) | Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => n,
        }
    }

    /// Whether `p` is, in `x`, only called, or passed as itself as argument
    /// `k` of `n` to a call of `f`; nothing binding either name again. The
    /// arity it is called with (every call the same), or none.
    fn call_only(&self, x: ExpId, p: Sym, f: Sym, k: usize, n: usize, arity: &mut Option<usize>) -> bool {
        let all = |xs: &[ExpId], arity: &mut Option<usize>| xs.iter().all(|a| self.call_only(*a, p, f, k, n, arity));
        match self.exp_at(x).clone() {
            // Not compiled yet (M3): said of no module.
            Exp::Module(_) | Exp::With { .. } => false,
            Exp::Var(m) => m != p,
            Exp::App { fun, args } => match *self.exp_at(fun) {
                Exp::Var(m) if m == p => {
                    let same = arity.is_none_or(|a| a == args.len());
                    *arity = Some(args.len());
                    same && all(&args, arity)
                }
                Exp::Var(m) if m == f && args.len() == n && matches!(*self.exp_at(args[k]), Exp::Var(q) if q == p) => {
                    args.iter().enumerate().all(|(i, a)| i == k || self.call_only(*a, p, f, k, n, arity))
                }
                _ => self.call_only(fun, p, f, k, n, arity) && all(&args, arity),
            },
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => {
                self.call_only(body, p, f, k, n, arity)
            }
            Exp::LetRegion { region, body, .. } => {
                let r = self.c.arena.dvar_name(region);
                r != p && r != f && self.call_only(body, p, f, k, n, arity)
            }
            Exp::If { test, then, els } => all(&[test, then, els], arity),
            Exp::Let { bindings, body } => {
                bindings.iter().all(|(m, i)| *m != p && *m != f && self.call_only(*i, p, f, k, n, arity)) && self.call_only(body, p, f, k, n, arity)
            }
            Exp::Begin(items) => all(&items, arity),
            Exp::Bloblet { args, .. } => all(&args, arity),
            Exp::Product(fields) => fields.iter().all(|(_, x)| self.call_only(*x, p, f, k, n, arity)),
            Exp::Extract(x, _) | Exp::Sum(_, x) => self.call_only(x, p, f, k, n, arity),
            Exp::TagCase { scrutinee, arms, els } => {
                self.call_only(scrutinee, p, f, k, n, arity)
                    && arms.iter().all(|a| !a.names().iter().any(|m| *m == p || *m == f) && self.call_only(a.body, p, f, k, n, arity))
                    && els.is_none_or(|(y, b)| y != p && y != f && self.call_only(b, p, f, k, n, arity))
            }
            Exp::Lambda { .. } | Exp::RLambda { .. } | Exp::Letrec { .. } | Exp::Prompt { .. } => false,
            Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => true,
        }
    }

    /// Whether every use of `f` in `x` is a call with `n` arguments, in
    /// any position and in lambdas inside too: so it is never a value.
    fn called_only(&self, x: ExpId, f: Sym, n: usize) -> bool {
        let all = |xs: &[ExpId]| xs.iter().all(|a| self.called_only(*a, f, n));
        match self.exp_at(x).clone() {
            // Not compiled yet (M3): said of no module.
            Exp::Module(_) | Exp::With { .. } => false,
            Exp::Var(m) => m != f,
            Exp::App { fun, args } => {
                all(&args)
                    && match self.exp_at(fun) {
                        Exp::Var(m) if *m == f => args.len() == n,
                        _ => self.called_only(fun, f, n),
                    }
            }
            Exp::Lambda { params, body } => params.iter().any(|(p, _)| *p == f) || self.called_only(body, f, n),
            Exp::RLambda { region, lambda } => all(&[region, lambda]),
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => self.called_only(body, f, n),
            Exp::LetRegion { region, body, .. } => self.c.arena.dvar_name(region) == f || self.called_only(body, f, n),
            Exp::If { test, then, els } => all(&[test, then, els]),
            Exp::Letrec { bindings, body } => {
                bindings.iter().any(|(m, _, _)| *m == f)
                    || (bindings.iter().all(|(_, _, i)| self.called_only(*i, f, n)) && self.called_only(body, f, n))
            }
            Exp::Let { bindings, body } => {
                bindings.iter().all(|(_, i)| self.called_only(*i, f, n)) && (bindings.iter().any(|(m, _)| *m == f) || self.called_only(body, f, n))
            }
            Exp::Begin(items) => all(&items),
            Exp::Prompt { tag, body, handler } => all(&[tag, body, handler]),
            Exp::Bloblet { args, .. } => all(&args),
            Exp::Product(fields) => fields.iter().all(|(_, x)| self.called_only(*x, f, n)),
            Exp::Extract(x, _) | Exp::Sum(_, x) => self.called_only(x, f, n),
            Exp::TagCase { scrutinee, arms, els } => {
                self.called_only(scrutinee, f, n)
                    && arms.iter().all(|a| a.names().contains(&f) || self.called_only(a.body, f, n))
                    && els.is_none_or(|(y, b)| y == f || self.called_only(b, f, n))
            }
            Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => true,
        }
    }

    /// Whether the `letrec` `x` (these `bindings` and `body`, in `e`) is
    /// lambda-lifted, deciding the first time it is asked (by its stack
    /// code: its register code asks again, and has the same answer and
    /// words): its members' `lifts` if so, each member's word made, with
    /// the names it takes first.
    fn lift(&mut self, x: ExpId, bindings: &[(Sym, crate::ast::TyId, ExpId)], body: ExpId, e: &Env, tail: bool) -> R<Option<Vec<usize>>> {
        let key = x;
        if let Some(done) = self.lifted.get(&key) {
            return Ok(done.clone());
        }
        // As the middle phase decided, where it did (`procs`).
        let planned = match self.planned_lift(x) {
            Some(added) => {
                if self.plan_check {
                    let found = self.lift_plan(bindings, body, e, tail);
                    self.plan_check_lift(x, found.as_ref().map(|(_, a)| a));
                }
                added.map(|added| (self.lift_lambdas(bindings), added))
            }
            None => self.lift_plan(bindings, body, e, tail),
        };
        let Some((lams, added)) = planned else {
            self.lifted.insert(key, None);
            return Ok(None);
        };
        // Each closure first, over nothing, its word to come: members call
        // each other.
        let mut ks = Vec::new();
        for a in &added {
            let closure = self.heap.closure_over_nothing();
            self.lifts.push(Lift { closure, added: a.clone() });
            ks.push(self.lifts.len() - 1);
        }
        self.lifted.insert(key, Some(ks.clone()));
        let mut known: Env = e.iter().filter(|(_, l)| matches!(l, Loc::Lifted(_))).copied().collect();
        known.extend(bindings.iter().zip(&ks).map(|((g, _, _), k)| (*g, Loc::Lifted(*k))));
        for (i, (name, _, _)) in bindings.iter().enumerate() {
            let (ps, lbody) = &lams[i];
            let mut all = added[i].clone();
            all.extend(ps.iter().copied());
            // Its own calls in tail position are loops, as a closure's are.
            let own = self.loops_only(*lbody, *name, ps.len(), true).then_some(*name);
            self.lifting_added = added[i].len();
            let (w, fv) = self.lambda_word(&all, *lbody, &known, own)?;
            if !fv.is_empty() {
                return Err(format!("a lifted procedure captures {} name(s)", fv.len()));
            }
            self.heap.set_bloblet_slot(self.lifts[ks[i]].closure, fixpt_heap::layout::cellular::CLOSURE_WORD, w);
        }
        Ok(Some(ks))
    }

    /// Whether to lift a `letrec` (`lift`), and if so each member's
    /// parameters and body, and the names it takes before them. Lifted
    /// where every member is a plain lambda only ever called, with its
    /// arity; where the group is not join points (register code's jumps,
    /// better still); and where each member takes fewer than 6 names more
    /// (Twobit's bound, `POLICY:LIFT?`) and no more than `REGS` arguments
    /// in all. The names a member takes: the locals it would capture, and
    /// those of each sibling it calls (Twobit's flow equations,
    /// `compute-added-arguments`); outermost first.
    #[allow(clippy::type_complexity)]
    fn lift_plan(&self, bindings: &[(Sym, crate::ast::TyId, ExpId)], body: ExpId, e: &Env, tail: bool) -> Option<(Vec<(Vec<Sym>, ExpId)>, Vec<Vec<Sym>>)> {
        if tail && (0..bindings.len()).all(|i| self.r_join_ok(bindings, body, i)) {
            return None;
        }
        let mut lams = Vec::new();
        for (_, _, init) in bindings {
            let (ps, lbody, region) = self.lambda_of(*init)?;
            if region.is_some() {
                return None;
            }
            lams.push((ps, lbody));
        }
        for (k, (name, _, _)) in bindings.iter().enumerate() {
            let n = lams[k].0.len();
            if !self.called_only(body, *name, n) || !bindings.iter().all(|(_, _, i)| self.called_only(*i, *name, n)) {
                return None;
            }
        }
        let names: Vec<Sym> = bindings.iter().map(|(n, _, _)| *n).collect();
        let (mut added, mut calls) = (Vec::new(), Vec::new());
        for (ps, lbody) in &lams {
            let mut free = Vec::new();
            self.free(*lbody, &ps.iter().rev().copied().collect::<Vec<_>>(), &mut free);
            self.with_lifted_names(&mut free, ps, e);
            let (mut mine, mut cs) = (Vec::new(), Vec::new());
            for n in free {
                if let Some(k) = names.iter().position(|m| *m == n) {
                    cs.push(k);
                    continue;
                }
                match find(e, n) {
                    Some(Loc::Slot(_) | Loc::Free(_)) => mine.push(n),
                    Some(Loc::Pending(_) | Loc::Loop) => return None,
                    _ => {}
                }
            }
            added.push(mine);
            calls.push(cs);
        }
        loop {
            let mut more = false;
            for i in 0..added.len() {
                for j in calls[i].clone() {
                    for v in added[j].clone() {
                        if !added[i].contains(&v) {
                            added[i].push(v);
                            more = true;
                        }
                    }
                }
            }
            if !more {
                break;
            }
        }
        let at = |n: &Sym| e.iter().rposition(|(m, _)| m == n);
        for a in &mut added {
            a.sort_by_key(at);
        }
        let regs = fixpt_heap::layout::regcode::REGS;
        if added.iter().zip(&lams).any(|(a, (ps, _))| a.len() >= 6 || a.len() + ps.len() > regs) {
            return None;
        }
        Some((lams, added))
    }

    /// Whether every use of `f` in `x` is a call with `n` arguments in tail
    /// position, which the compiler makes a loop.
    fn loops_only(&self, x: ExpId, f: Sym, n: usize, tail: bool) -> bool {
        let all = |xs: &[ExpId]| xs.iter().all(|a| self.loops_only(*a, f, n, false));
        match self.exp_at(x).clone() {
            // Not compiled yet (M3): said of no module.
            Exp::Module(_) | Exp::With { .. } => false,
            Exp::Var(m) => m != f,
            Exp::Lambda { params, body } => params.iter().any(|(p, _)| *p == f) || !self.mentions(body, f),
            Exp::App { fun, args } => {
                all(&args)
                    && match self.exp_at(fun) {
                        Exp::Var(m) if *m == f => tail && args.len() == n,
                        _ => self.loops_only(fun, f, n, false),
                    }
            }
            Exp::PLambda { body, .. } | Exp::Proj { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => self.loops_only(body, f, n, tail),
            Exp::LetRegion { region, body, .. } => self.c.arena.dvar_name(region) == f || self.loops_only(body, f, n, false),
            Exp::RLambda { region, lambda } => self.loops_only(region, f, n, false) && self.loops_only(lambda, f, n, false),
            Exp::If { test, then, els } => {
                self.loops_only(test, f, n, false) && self.loops_only(then, f, n, tail) && self.loops_only(els, f, n, tail)
            }
            Exp::Letrec { bindings, body } => {
                bindings.iter().any(|(m, _, _)| *m == f)
                    || (bindings.iter().all(|(_, _, i)| self.loops_only(*i, f, n, false)) && self.loops_only(body, f, n, tail))
            }
            Exp::Let { bindings, body } => {
                bindings.iter().all(|(_, i)| self.loops_only(*i, f, n, false))
                    && (bindings.iter().any(|(m, _)| *m == f) || self.loops_only(body, f, n, tail))
            }
            Exp::Begin(items) => match items.split_last() {
                Some((last, rest)) => all(rest) && self.loops_only(*last, f, n, tail),
                None => true,
            },
            Exp::Prompt { tag, body, handler } => all(&[tag, handler]) && !self.mentions(body, f),
            Exp::Bloblet { args, .. } => all(&args),
            Exp::Product(fields) => fields.iter().all(|(_, x)| self.loops_only(*x, f, n, false)),
            Exp::Extract(x, _) | Exp::Sum(_, x) => self.loops_only(x, f, n, false),
            Exp::TagCase { scrutinee, arms, els } => {
                self.loops_only(scrutinee, f, n, false)
                    && arms.iter().all(|a| a.names().contains(&f) || self.loops_only(a.body, f, n, tail))
                    && els.is_none_or(|(y, b)| y == f || self.loops_only(b, f, n, tail))
            }
            Exp::Int(_) | Exp::Bool(_) | Exp::Str(_) | Exp::Char(_) | Exp::Float(_) | Exp::Symbol(_) | Exp::Quote { .. } | Exp::Materialize { .. } | Exp::Unit => true,
        }
    }

    // ---------------------------------------------------- applications

    /// A `let`: each value pushed, in the scope outside; the names are the
    /// slots.
    /// A `letrec`'s group, its closures made in slots from `depth`: the
    /// environment with them bound. Every binding is a lambda (the checker
    /// says so). Each closure is made in its slot, with a placeholder for a
    /// sibling not made yet; then each placeholder is patched with its
    /// sibling. Nothing runs in between, so no one sees the knot tied. A
    /// name used only in calls of itself that are loops is not captured at
    /// all.
    fn letrec_group(&mut self, bindings: &[(Sym, TyId, ExpId)], e: &Env, depth: usize, code: &mut Vec<Item>) -> R<Env> {
        let mut patches = Vec::new();
        for (i, (name, _, init)) in bindings.iter().enumerate() {
            let (ps, lbody, region) = self.lambda_of(*init).ok_or("a letrec binds only lambdas")?;
            let mut own = e.clone();
            for (k, (g, _, _)) in bindings.iter().enumerate() {
                let loops = k == i && self.loops_only(lbody, *g, ps.len(), true);
                own.push((*g, if loops { Loc::Loop } else { Loc::Pending(depth + k) }));
            }
            patches.push(self.lambda(&ps, lbody, &own, depth + i, code, Some(*name), region)?);
        }
        for (i, ps) in patches.iter().enumerate() {
            for &(j, sibling) in ps {
                self.op1(code, "slot", Value::fixnum(sibling as i64));
                self.op1(code, "slot", Value::fixnum((depth + i) as i64));
                self.adapted(code)?;
                self.int(code, (CLOSURE_FREE0 + j) as i64);
                self.op(code, "field!");
            }
        }
        let mut inner = e.clone();
        inner.extend(bindings.iter().enumerate().map(|(k, (g, _, _))| (*g, Loc::Slot(depth + k))));
        Ok(inner)
    }

    /// Whether `x` names any of `later` (a module's items not made yet).
    pub(crate) fn names_any(&self, x: ExpId, later: &[(Sym, usize)]) -> bool {
        let mut free = Vec::new();
        self.free(x, &[], &mut free);
        free.iter().any(|m| later.iter().any(|(l, _)| l == m))
    }

    /// A module's included values (`TODO.md` §69): the names its items'
    /// `(with %include …)`s use (`Checker::with_includes`), each with its
    /// position in `%include`, to be bound once where the module is made,
    /// after `%include`, as an import line's were; and those `with`s, which
    /// then bind nothing, so that a lambda captures the names it uses rather
    /// than loading each from `%include` at every call. A parameter of the
    /// item's lambda shadows them, and its `with` binds none of its names
    /// (`Checker::with_as`).
    fn included_names(&self, items: &[ModItem]) -> (Vec<(Sym, usize)>, Vec<ExpId>) {
        let (mut names, mut withs): (Vec<(Sym, usize)>, Vec<ExpId>) = (Vec::new(), Vec::new());
        let Some(ModItem::Val { name: inc, .. }) = items.first() else { return (names, withs) };
        if self.name(*inc) != "%include" {
            return (names, withs);
        }
        for item in &items[1..] {
            let inits: Vec<ExpId> = match item {
                ModItem::Val { init, .. } => vec![*init],
                ModItem::Rec(group) => group.iter().map(|(_, _, x)| *x).collect(),
                ModItem::Abs { .. } | ModItem::Desc { .. } => Vec::new(),
            };
            for x in inits {
                let Some(w) = self.include_with(x, *inc) else { continue };
                let Some(used) = self.c.facts.with_vals.get(&w) else { continue };
                for u in used {
                    if !names.iter().any(|(n, _)| *n == u.0) {
                        names.push(*u);
                    }
                }
                withs.push(w);
            }
        }
        (names, withs)
    }

    /// The `(with inc …)` `with_includes` put in item value `x`.
    fn include_with(&self, x: ExpId, inc: Sym) -> Option<ExpId> {
        match *self.exp_at(x) {
            Exp::With { module, .. } if module == inc => Some(x),
            Exp::Lambda { body, .. } | Exp::PLambda { body, .. } | Exp::The { exp: body, .. } | Exp::RLambda { lambda: body, .. } => {
                self.include_with(body, inc)
            }
            _ => None,
        }
    }

    /// `included_names`, its `with`s noted as binding nothing.
    pub(crate) fn note_included(&mut self, items: &[ModItem]) -> Vec<(Sym, usize)> {
        let (names, withs) = self.included_names(items);
        self.included_withs.extend(withs);
        names
    }

    /// Module item `n`'s lambda `x`, made at `depth` in `e`, naming items
    /// of `later` (with their slots), not made yet, itself among them: those
    /// captured as a `letrec`'s siblings are, to be given once made. What
    /// it gives: as `lambda`'s.
    fn module_closure(&mut self, n: Sym, x: ExpId, e: &Env, later: &[(Sym, usize)], depth: usize, code: &mut Vec<Item>) -> R<Vec<(usize, usize)>> {
        let (ps, lbody, region) = self.lambda_of(x).ok_or("a module's typed lambda is a lambda")?;
        let mut own = e.clone();
        for (m, s) in later {
            let loops = *m == n && self.loops_only(lbody, n, ps.len(), true);
            own.push((*m, if loops { Loc::Loop } else { Loc::Pending(*s) }));
        }
        self.lambda(&ps, lbody, &own, depth, code, Some(n), region)
    }

    fn let_(&mut self, bindings: &[(Sym, ExpId)], body: ExpId, e: &Env, depth: usize, code: &mut Vec<Item>, tail: bool) -> R<()> {
        let mut inner = e.clone();
        for (i, (n, init)) in bindings.iter().enumerate() {
            self.bind_name = Some(*n);
            let r = self.exp(*init, e, depth + i, code, false);
            self.bind_name = None;
            r?;
            inner.push((*n, Loc::Slot(depth + i)));
        }
        let n = bindings.len();
        // Each binding opened as checking bound it, said for the verifier.
        if self.certs.is_some() {
            for (i, (_, init)) in bindings.iter().enumerate() {
                if let Some((t, vars)) = self.c.facts.let_opened.get(init).cloned() {
                    self.opens.push((depth + i, t, vars));
                    code.push(Item::Open(self.opens.len() - 1));
                }
            }
        }
        self.exp(body, &inner, depth + n, code, tail)?;
        self.unbind(code, depth, n, tail);
        Ok(())
    }

    /// The parameters and body of `f`, when it is a plain lambda (under
    /// forms that compile to nothing) of `n` parameters: applied to `n`
    /// arguments, it is a `let` of them.
    pub(crate) fn applied_lambda(&self, f: ExpId, n: usize) -> Option<(Vec<Sym>, ExpId)> {
        match self.lambda_of(f)? {
            (ps, body, None) if ps.len() == n && !self.dependent_lambda(f) => Some((ps, body)),
            _ => None,
        }
    }

    /// Whether lambda `f` (under forms that compile to nothing) is a
    /// dependent procedure: a parameter's type, as written, selects from an
    /// earlier parameter, or from a path from one (`(select o t)`,
    /// `(select (with o m) t)`). Applied at once, it is called, not made a
    /// `let`: its body is of the earlier parameter's types as opened, which
    /// only a call instantiates from its arguments for the cells' verifier
    /// (`TODO.md` §220). As the compiler written in FX-26's
    /// `c-dependent-params?`.
    fn dependent_lambda(&self, mut f: ExpId) -> bool {
        let params = loop {
            match self.exp_at(f) {
                Exp::PLambda { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => f = *body,
                Exp::RLambda { lambda, .. } => f = *lambda,
                Exp::Lambda { params, .. } => break params.clone(),
                _ => return false,
            }
        };
        params.iter().enumerate().any(|(i, (_, t))| {
            let Some(t) = t else { return false };
            let mut found = Vec::new();
            self.c.selects_in(*t, &mut crate::ast::TySet::default(), &mut found);
            found.iter().any(|(m, _, _)| {
                let mut base = *m;
                while let Some(&(within, _)) = self.c.arena.withs.paths.get(&base) {
                    base = within;
                }
                params[..i].iter().any(|(n, _)| *n == base)
            })
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn app(&mut self, x: ExpId, f: ExpId, args: &[ExpId], e: &Env, depth: usize, code: &mut Vec<Item>, tail: bool) -> R<()> {
        if let (true, Some(t), Exp::Var(n)) = (tail, self.this, self.exp_at(f)) {
            if *n == t.name && find(e, *n) == Some(t.loc) && t.added + args.len() == t.params {
                // A loop: the arguments into the parameters' slots (those a
                // lifting added passed on as they are), the rest of the
                // frame dropped, and back to the start.
                self.exps(args, e, depth, code)?;
                for i in (t.added..t.params).rev() {
                    self.op1(code, "slot!", Value::fixnum(i as i64));
                }
                for _ in t.params..depth {
                    self.op(code, "drop");
                }
                code.push(Item::Branch(t.start));
                return Ok(());
            }
        }
        // A lifted procedure's call: the names it would have captured, then
        // the arguments, then its closure.
        if let Exp::Var(n) = *self.exp_at(f)
            && let Some(Loc::Lifted(k)) = self.where_is(e, n)
        {
            let added = self.lifts[k].added.clone();
            for a in &added {
                let l = self.where_is(e, *a).ok_or("a lifted procedure's added name is not bound")?;
                self.load(code, l);
            }
            let n = self.exps(args, e, depth + added.len(), code)?;
            self.op1(code, "lit", self.lifts[k].closure);
            self.op1(code, if tail { "ttailcall" } else { "tcall" }, Value::fixnum((added.len() + n) as i64));
            return Ok(());
        }
        // `(rep-of T)`, `((proj %rep-of T))`: as `run_as` says, though
        // under its instantiation.
        let name = self.standard_name(f, e).or_else(|| match *self.exp_at(f) {
            Exp::Proj { body, .. } if self.c.facts.shown.contains_key(&x) => self.standard_name(body, e),
            _ => None,
        });
        let (standard, ran) = match name.map(|s| run_as(self.c, x, s, args)) {
            Some((s, ran)) => (Some(s), ran),
            None => (None, std::borrow::Cow::Borrowed(args)),
        };
        let args = &*ran;
        // `(string->symbol "name")`: the quote `'name`.
        if let Some(t) = standard.as_deref().and_then(|s| symbol_literal(self.c, s, args)) {
            let v = self.heap.intern(&t);
            self.lit(code, v);
            self.done(code, tail);
            return Ok(());
        }
        match standard {
            None => {
                let n = self.exps(args, e, depth, code)?;
                self.exp(f, e, depth + n, code, false)?;
                // A polymorphic callee: what checking instantiated it at.
                if self.certs.is_some()
                    && let Some(inst) = self.c.facts.insts.get(&x).cloned()
                {
                    self.ops.push(("%call".to_string(), inst));
                    self.fact_of.insert((true, self.ops.len() - 1), (x, Fact::Insts));
                    code.push(Item::Op(self.ops.len() - 1));
                }
                // In the callee's convention, as its type says
                // (`NodeFacts::call_conv`): a cellular closure, called as one;
                // anything else, by the call that looks at the callee's kind.
                let op = match (self.c.facts.call_conv(f), tail) {
                    (Conv::Cellular, false) => "tcall",
                    (Conv::Cellular, true) => "ttailcall",
                    (_, false) => "call",
                    (_, true) => "tailcall",
                };
                self.op1(code, op, Value::fixnum(n as i64));
            }
            // In tail position, the mark replaces this frame's: a loop that
            // marks each iteration runs in constant space.
            Some(s) if tail && s == "with-mark" => {
                self.exps(args, e, depth, code)?;
                self.note_op(x, "with-mark", code);
                self.op(code, "withmark-tail");
            }
            // `apply` copies its list, unless the checker found it at
            // `acyclic` (`apply_shares`): the variadic procedure's rest list
            // must be one nothing else can write.
            Some(s) if s == "apply" && !self.c.facts.apply_shares.contains(&x) => {
                self.exps(args, e, depth, code)?;
                // With certificates wanted: the copy is the list the
                // procedure takes, `(listof t acyclic)`, as its `vsubr`
                // type, `(vsubr e t r)`, says: `apply` instantiated at `e`,
                // `t`, `r` (and the list's region).
                if self.certs.is_some()
                    && let Some(inst) = self.c.facts.insts.get(&x)
                    && inst.len() == 4
                {
                    self.ops.push(("%copy".to_string(), inst[..3].to_vec()));
                    self.fact_of.insert((true, self.ops.len() - 1), (x, Fact::Copied));
                    code.push(Item::Op(self.ops.len() - 1));
                }
                self.prim(code, "%fx26-list-copy", 1)?;
                self.standard_on("apply", 2, code)?;
                self.done(code, tail);
            }
            Some(s) => {
                self.standard(x, &s, args, e, depth, code)?;
                self.done(code, tail);
            }
        }
        Ok(())
    }

    /// How many arguments a standard operation takes, as a value.
    fn arity(n: &str) -> Option<usize> {
        match n {
            "make-continuation-prompt-tag" | "make-escape-tag" | "make-continuation-mark-key" => Some(0),
            "car" | "cdr" | "null?" | "not" | "new" | "get" | "char->integer" | "integer->char" | "string-length"
            | "symbol->string" | "string->symbol" | "char->string" | "array-length" | "current-marks" | "cwcc" => Some(1),
            "with-mark" | "array-set!" | "substring" => Some(3),
            "+" | "-" | "*" | "<" | ">" | "<=" | ">=" | "=" | "modulo" | "quotient" | "cons" | "set-car!" | "set-cdr!"
            | "set" | "char=?" | "string=?" | "symbol=?" | "wglobal=?" | "eq?" | "bool=?" | "array-ref" | "string-ref" | "make-array"
            | "abort-current-continuation" | "escape" | "call-with-composable-continuation" | "call-with-oneshot-continuation" | "first-mark" | "marks-of" => Some(2),
            // The rest: the arity of the runtime primitive it runs as, if
            // that takes a fixed number (`char-downcase`).
            _ => standard_primitive(n).filter(|p| *p != "%fx26-identity").and_then(|p| {
                let d = &fixpt_runtime::PRIMITIVES[fixpt_engine::cellular::runtime_primitive(p)?];
                (d.max == Some(d.min)).then_some(d.min)
            }),
        }
    }

    /// Whether a standard name has a value: an operation of an arity, or a
    /// `vsubr` (`vsubr_list_op`).
    pub(crate) fn has_standard_value(name: &str) -> bool {
        Self::vsubr_list_op(name).is_some() || Self::arity(name).is_some()
    }

    /// The standard `vsubr`s, `list`, `append` and `string-append`, each
    /// with the operation of one list that its value applies: a call is
    /// the runtime's primitive of any count (`list` made in line in
    /// register code), and its value `%vlambda`'s closure over a procedure
    /// of the list of arguments (`standard_value`).
    pub(crate) fn vsubr_list_op(name: &str) -> Option<&'static str> {
        match name {
            "list" => Some("datum-list"),
            "append" => Some("%append-list"),
            "string-append" => Some("%string-append-list"),
            _ => None,
        }
    }

    /// A standard operation as a value: a closure of its arity whose body
    /// applies it to its parameters. A `vsubr` is `%vlambda`'s closure over
    /// a procedure of one list, its operation's on that list
    /// (`vsubr_list_op`), whose register code is that operation's. `list`'s
    /// copies it, as `datum-list` does: a copy, not the list itself, as
    /// `apply` gives a list at `acyclic` as it is (F11), and `list` may give
    /// it at any region, one that can be written. Its word made once, the
    /// first time (`standard_word`).
    fn standard_value(&mut self, name: &str, code: &mut Vec<Item>) -> R<()> {
        let w = self.standard_word(name)?;
        self.op1(code, self.closure_routine(), w);
        code.push(Item::Cell(Value::fixnum(0)));
        if Self::vsubr_list_op(name).is_some() {
            return self.prim(code, "%fx26-vlambda", 1);
        }
        Ok(())
    }

    /// The word of standard operation `name` as a value: made, with its
    /// twin to be, unless it is made already.
    fn standard_word(&mut self, name: &str) -> R<Value> {
        if let Some(w) = self.standard_words.get(name) {
            return Ok(*w);
        }
        let w = self.standard_word_made(name)?;
        self.standard_words.insert(name.to_string(), w);
        Ok(w)
    }

    fn standard_word_made(&mut self, name: &str) -> R<Value> {
        if let Some(op) = Self::vsubr_list_op(name) {
            let mut body = Vec::new();
            self.op1(&mut body, "slot", Value::fixnum(0));
            // Its signature its type's, the `vsubr` unfolded; `list`'s copy
            // is the list it gives.
            let signed = self.standard_vsubr(name);
            if let Some(cert) = signed.as_ref().filter(|_| name == "list")
                && let Some(crate::ast::Ty::Named { args, .. }) = cert.vsubr.map(|t| self.c.arena.get(self.c.arena.resolve(t)))
                && let [_, _, crate::ast::D::Type(r)] = args[..]
            {
                self.note_copy(r, &mut body);
            }
            self.standard_on(op, 1, &mut body)?;
            self.op(&mut body, "return");
            let w = self.assemble(&body, name)?;
            if let (Some(cert), Some(certs)) = (signed, &mut self.certs) {
                let cert = crate::typed_cells::Cert { ops: self.last_ops.clone(), ..cert };
                certs.words.insert(w.raw(), cert);
            }
            self.register_twin(w, name, op, 1)?;
            return Ok(w);
        }
        let n = Self::arity(name).ok_or_else(|| format!("not yet compiled as a value: {name}"))?;
        let mut body = Vec::new();
        if name == "make-array" {
            self.int(&mut body, 0);
        }
        for i in 0..n {
            self.op1(&mut body, "slot", Value::fixnum(i as i64));
        }
        // The operation, at its own binders (an instantiation of none).
        if self.certs.is_some() {
            self.ops.push((name.to_string(), Vec::new()));
            body.push(Item::Op(self.ops.len() - 1));
        }
        if name == "make-array" {
            self.prim(&mut body, "%make-bloblet-filled", 3)?;
        } else {
            self.standard_on(name, n, &mut body)?;
        }
        self.op(&mut body, "return");
        let w = self.assemble(&body, name)?;
        self.certify_standard(w, name);
        self.register_twin(w, name, name, n)?;
        Ok(w)
    }

    /// With certificates wanted: a standard `vsubr`'s signature, under its
    /// type's binders: the procedure of one list its value applies, the
    /// `vsubr` unfolded (`Cert::vsubr`).
    fn standard_vsubr(&mut self, name: &str) -> Option<crate::typed_cells::Cert> {
        self.certs.as_ref()?;
        let t = self.c.interner.get(name).and_then(|s| self.c.standard_type(s))?;
        let (mut levels, mut inner) = (Vec::new(), self.c.arena.resolve(t));
        while let crate::ast::Ty::Poly { binders, body } = self.c.arena.get(inner) {
            levels.push(binders.clone());
            inner = self.c.arena.resolve(*body);
        }
        if !matches!(self.c.arena.get(inner), crate::ast::Ty::Named { which: 0, .. }) {
            return None;
        }
        Some(crate::typed_cells::Cert { poly: levels, vsubr: Some(inner), ..Default::default() })
    }

    /// With certificates wanted: that the next cell's list copied is of
    /// list type `t` (`%fx26-list-copy`).
    fn note_copy(&mut self, t: TyId, code: &mut Vec<Item>) {
        if self.certs.is_some() {
            self.ops.push(("%copy".to_string(), vec![crate::ast::D::Type(t)]));
            code.push(Item::Op(self.ops.len() - 1));
        }
    }

    /// With certificates wanted: a standard operation's word as a value,
    /// signed with the operation's own type, its binders one level.
    fn certify_standard(&mut self, w: Value, name: &str) {
        let Some(certs) = &mut self.certs else { return };
        let Some(t) = self.c.interner.get(name).and_then(|s| self.c.standard_type(s)) else { return };
        // Its levels of binders, as the type has them: a `proj` takes one.
        let (mut levels, mut inner) = (Vec::new(), self.c.arena.resolve(t));
        while let crate::ast::Ty::Poly { binders, body } = self.c.arena.get(inner) {
            levels.push(binders.clone());
            inner = self.c.arena.resolve(*body);
        }
        let Some((effect, params, result)) = self.c.arena.get(inner).as_subr() else { return };
        let spec = self.c.spec_of(inner);
        let cert = crate::typed_cells::Cert {
            poly: levels,
            params,
            result: Some(result),
            effect: Some(effect),
            spec,
            notes: self.last_notes.clone(),
            ops: self.last_ops.clone(),
            gens: self.last_gens.clone(),
            packs: self.last_packs.clone(),
            regions: self.last_regions.clone(), opens: self.last_opens.clone(), masks: self.last_masks.clone(), sources: self.last_sources.clone(),
            own_ops: self.last_ops.iter().map(|(k, _, _)| *k).collect(),
            ..Default::default()
        };
        certs.words.insert(w.raw(), cert);
    }

    /// Register code for word `w`, named `name`, as standard operation `op`
    /// of `n` arguments has it as a value, for the native compiler to start
    /// from: made with its form's other twins.
    fn register_twin(&mut self, w: Value, name: &str, op: &str, n: usize) -> R<()> {
        if self.registers {
            self.twins.push(Twin::Standard { w, name: name.to_string(), op: op.to_string(), n });
        }
        Ok(())
    }

    /// The form's specialized copies, as its plan says, after its words;
    /// then the twins of all of them, in order (step 4): register code, a
    /// phase after the stack code, which makes no word.
    fn form_twins(&mut self) -> R<()> {
        if self.registers
            && let Some(plan) = &self.plan
        {
            let copies: Vec<_> = plan.copy_order.iter().filter_map(|key| Some((key.0, key.1, plan.copies.get(key)?.made_at.clone()?))).collect();
            for (k, at, made_at) in copies {
                self.make_copy(k, at, made_at)?;
            }
        }
        for twin in std::mem::take(&mut self.twins) {
            self.make_twin(twin)?;
        }
        Ok(())
    }

    /// The copy of `specials[k]` made for the lambda at `at`, unless it is
    /// made already (`spec_copies`): its procedure's body compiled again, in
    /// the globals it saw, and named for the procedure and the lambda; its
    /// twin, made with the others, is the specialized one.
    fn make_copy(&mut self, k: usize, at: ExpId, c: procs::CopyAt) -> R<()> {
        let Exp::Lambda { params, body } = self.exp_at(c.lam).clone() else { return Ok(()) };
        let sp = &self.specials[k];
        let span = self.c.arena.span_of(body);
        let key = (sp.word.raw(), body, c.fv.clone(), c.genv);
        if self.spec_copies.contains_key(&key) {
            return Ok(());
        }
        let spec = Spec {
            name: sp.name,
            cell: c.cell,
            param: sp.param,
            param_name: sp.params[sp.param],
            n: sp.params.len(),
            arity: sp.arity,
            lam_params: params.iter().map(|(n, _)| *n).collect(),
            lam_body: body,
            lam_fv: c.fv,
            lam_genv: c.genv,
        };
        let (gparams, gbody, genv_len) = (sp.params.clone(), sp.body, sp.genv_len);
        let at_char = match self.char_at(span) {
            Some(at) if span.file.0 == 0 => at.to_string(),
            _ => format!("{}:{}", span.file.0, span.start),
        };
        self.word_name = Some(format!("{}@lambda@{at_char}", self.c.interner.name(sp.name)));
        let outer = (self.spec.replace(spec.clone()), self.genv_limit.replace(genv_len));
        let twins = self.twins.len();
        let made = self.lambda_word(&gparams, gbody, &Vec::new(), None);
        (self.spec, self.genv_limit) = outer;
        let (copy, _) = made?;
        // Its body makes no lambda (`inline_room`): its own twin is the last.
        if self.twins.len() == twins + 1
            && let Some(Twin::Lambda { copy, .. }) = self.twins.last_mut()
        {
            *copy = Some((spec, procs::Step::Copy(k, at), genv_len));
        }
        self.spec_copies.insert(key, copy);
        Ok(())
    }

    /// A word's twin made, or why not reported.
    fn make_twin(&mut self, twin: Twin) -> R<()> {
        match twin {
            Twin::Standard { w, name, op, n } => {
                if let Some(cells) = self.r_standard_word(&op, n) {
                    let sym = self.heap.intern(&name);
                    let twin = self.heap.make_register_word(sym, w, &cells, &[]).map_err(|e| format!("register code for {name}: {e}"))?;
                    self.heap.set_bloblet_slot(w, WORD_TWIN, twin);
                }
            }
            Twin::Lambda { params, body, inner, this, own, name, w, made, copy } => {
                self.declined = None;
                let outer_reuse = std::mem::replace(&mut self.reuse, made);
                // A planned lambda, or a copy: the plan's.
                let planned = copy.is_some() || self.planned_fv(&params, body).is_some();
                let in_plan = std::mem::replace(&mut self.r_in_plan, planned);
                // A copy's in its own context: what it is specialized at, and
                // the globals its procedure saw.
                let copying = copy.is_some();
                let outer = match copy {
                    Some((spec, step, genv_len)) => {
                        self.plan_path.push(step);
                        (self.spec.replace(spec), self.genv_limit.replace(genv_len))
                    }
                    None => (self.spec.take(), self.genv_limit.take()),
                };
                self.twin_depth += 1;
                let cells = self.register_code(&params, body, &inner, this, own);
                self.twin_depth -= 1;
                (self.spec, self.genv_limit) = outer;
                if copying {
                    self.plan_path.pop();
                }
                self.r_in_plan = in_plan;
                self.reuse = outer_reuse;
                match cells {
                    Some((cells, places)) => {
                        let sym = self.heap.intern(&name);
                        let twin = self.heap.make_register_word(sym, w, &cells, &places).map_err(|e| format!("register code for {name}: {e}"))?;
                        self.heap.set_bloblet_slot(w, WORD_TWIN, twin);
                        self.register_report.push((name, None));
                    }
                    None => {
                        let why = self.declined.take().unwrap_or_else(|| "?".into());
                        self.register_report.push((name, Some(why)));
                    }
                }
            }
        }
        Ok(())
    }

    fn standard(&mut self, x: ExpId, name: &str, args: &[ExpId], e: &Env, depth: usize, code: &mut Vec<Item>) -> R<()> {
        if name == "make-array" {
            // (%make-bloblet-filled 0 n fill): the 0 first, under the others.
            self.int(code, 0);
            self.exps(args, e, depth + 1, code)?;
            self.note_op(x, name, code);
            return self.prim(code, "%make-bloblet-filled", 3);
        }
        let n = self.exps(args, e, depth, code)?;
        self.note_op(x, name, code);
        self.standard_on(name, n, code)
    }

    /// With certificates wanted: that the next cell makes the data `x` is
    /// (a product, a sum, a module), of the type checking gave it, which
    /// the verifier checks the values against.
    fn note_made(&mut self, x: ExpId, code: &mut Vec<Item>) {
        if self.certs.is_some()
            && let Some(&t) = self.c.facts.types.get(&x)
        {
            // A module: made as its own type, and taken as the one it was
            // checked as.
            // Picked to a type wanted (`reshape`): made as the values picked
            // are; else a module: made as its own type.
            let made = match self.c.facts.reshape_chosen.get(&x).or(self.c.facts.module_own.get(&x)) {
                Some(&own) => vec![crate::ast::D::Type(t), crate::ast::D::Type(own)],
                None => vec![crate::ast::D::Type(t)],
            };
            self.ops.push(("%make".to_string(), made));
            self.fact_of.insert((true, self.ops.len() - 1), (x, Fact::Made));
            code.push(Item::Op(self.ops.len() - 1));
            if let Some(packs) = self.c.facts.packs.get(&x) {
                self.packs.push(packs.clone());
                code.push(Item::Pack(self.packs.len() - 1));
            }
        }
    }

    /// With certificates wanted: the flat new blobref `x` points to, as the
    /// type it was checked against said (`Checker::blobref_rule`).
    fn note_flat(&mut self, x: ExpId, code: &mut Vec<Item>) {
        if self.certs.is_some()
            && let Some(&t) = self.c.facts.types.get(&x)
        {
            self.ops.push(("%flat".to_string(), vec![crate::ast::D::Type(t)]));
            self.fact_of.insert((true, self.ops.len() - 1), (x, Fact::Made));
            code.push(Item::Op(self.ops.len() - 1));
        }
    }

    /// With certificates wanted: that the next cell runs standard operation
    /// `name`, at the instantiation application `x` was checked at.
    fn note_op(&mut self, x: ExpId, name: &str, code: &mut Vec<Item>) {
        // One that compiles to no cell (a certification, the identity at
        // run time) has none to note: what it says of its argument's type
        // the verifier has from the test that allowed it.
        if self.certs.is_some() && standard_primitive(name) != Some("%fx26-identity") {
            // Run as another operation than the one checked (`run_as`: an
            // `equal?` as `utf8=?`), one of no binders: at its own type.
            let own = self.c.interner.get(name).and_then(|s| self.c.standard_type(s)).is_some_and(|t| self.c.binders_of(t).0.is_empty());
            let inst = if own { Vec::new() } else { self.c.facts.insts.get(&x).cloned().unwrap_or_default() };
            let inst = self.eqv_run_inst(x, name).unwrap_or(inst);
            // A value materialized (`TODO.md` §360), run as `%identity-of`
            // on its datum: said as made, at the node's type.
            let (name, inst) = match (self.exp_at(x), self.c.facts.types.get(&x)) {
                (Exp::Materialize { .. }, Some(&t)) => ("%materialize", vec![crate::ast::D::Type(t)]),
                _ => (name, inst),
            };
            self.ops.push((name.to_string(), inst));
            self.fact_of.insert((true, self.ops.len() - 1), (x, Fact::Insts));
            code.push(Item::Op(self.ops.len() - 1));
        }
    }

    /// Of an `eqv?` `x`, instantiated at `(k)`, run as `string=?` or
    /// `bytevector=?` (`run_as`), of two regions: both `k`'s, a `string`'s
    /// `const` (`Checker::string_as_named`). (As `eq?`, `(t)` is `(k)`.)
    fn eqv_run_inst(&self, x: ExpId, name: &str) -> Option<Vec<crate::ast::D>> {
        use crate::ast::D;
        let checked = self.c.facts.standard_operator.get(&x)?;
        if self.c.interner.name(*checked) != "%eqv?" || !matches!(name, "string=?" | "bytevector=?") {
            return None;
        }
        let Some([D::Type(k)]) = self.c.facts.insts.get(&x).map(|v| &v[..]) else { return None };
        let r = match self.c.arena.get(*k) {
            Ty::Named { args, .. } => match args.first() {
                Some(D::Region(r)) => *r,
                _ => return None,
            },
            Ty::Base(_) => Region::Frozen(None, false),
            _ => return None,
        };
        Some(vec![D::Region(r), D::Region(r)])
    }

    /// A standard operation, open-coded: a routine, or a runtime primitive,
    /// with FX-26's conventions made plain (mutators give unit; arrays skip
    /// the trailer's field).
    fn standard_on(&mut self, name: &str, n: usize, code: &mut Vec<Item>) -> R<()> {
        let f = Value::FALSE;
        match name {
            // Typed routines: the checker has proved the operands' types.
            "+" => self.op(code, "int-add"),
            "-" => self.op(code, "int-sub"),
            "<" => self.op(code, "int-less"),
            ">" => {
                self.op(code, "swap");
                self.op(code, "int-less");
            }
            "<=" => {
                self.op(code, "swap");
                self.op(code, "int-less");
                self.lit(code, f);
                self.op(code, "eq");
            }
            ">=" => {
                self.op(code, "int-less");
                self.lit(code, f);
                self.op(code, "eq");
            }
            // Ints may be bignums, compared by value.
            "=" => self.op(code, "int-eq"),
            "symbol=?" | "wglobal=?" | "char=?" | "eq?" | "bool=?" => self.op(code, "eq"),
            "cons" => self.op(code, "cons"),
            "car" => self.op(code, "pair-car"),
            "cdr" => self.op(code, "pair-cdr"),
            "set-car!" | "set-cdr!" => {
                self.prim(code, name, 2)?;
                self.unit_after(code);
            }
            "new" => self.prim(code, "%make-box", 1)?,
            "get" => self.field(code, 2),
            "set" => {
                self.op(code, "swap");
                self.int(code, 2);
                self.op(code, "field!");
                let u = self.unit();
                self.lit(code, u);
            }
            "null?" => {
                self.lit(code, Value::NULL);
                self.op(code, "eq");
            }
            "not" => {
                self.lit(code, f);
                self.op(code, "eq");
            }
            "char->string" => self.prim(code, "string", 1)?,
            // An escape-only tag is a prompt tag at run time (`TODO.md` §89).
            "make-continuation-prompt-tag" | "make-escape-tag" | "make-continuation-mark-key" => {
                let u = self.unit();
                self.lit(code, u);
                self.prim(code, "%make-box", 1)?;
            }
            "abort-current-continuation" | "escape" => self.op(code, "abort"),
            // In the native convention, the continuation given in it.
            "call-with-composable-continuation" => self.op(code, if self.native_program() { "ncallcomp" } else { "callcomp" }),
            "call-with-oneshot-continuation" => self.op(code, if self.native_program() { "ncallone" } else { "callone" }),
            "cwcc" => self.op(code, if self.native_program() { "ncallcc" } else { "callcc" }),
            "with-mark" => self.op(code, "withmark"),
            "first-mark" => self.op(code, "firstmark"),
            "current-marks" => self.op(code, "currentmarks"),
            "marks-of" => self.op(code, "marksof"),
            "array-ref" => {
                self.int(code, 2);
                self.op(code, "int-add");
                self.op(code, "field@");
            }
            "array-set!" => {
                self.op(code, "swap");
                self.int(code, 2);
                self.op(code, "int-add");
                self.op(code, "swap");
                self.prim(code, "%bloblet-set!", 3)?;
                self.unit_after(code);
            }
            // `(apply f xs)`: `f` is a `vsubr`, a closure of `%vlambda`'s
            // over the procedure of one list, free value 0; that procedure,
            // called with `xs`, by the call that looks at its kind: a
            // `vsubr`'s type says no convention.
            "apply" => {
                self.op(code, "swap");
                self.op1(code, "field", Value::fixnum(fixpt_heap::layout::cellular::CLOSURE_FREE0 as i64));
                self.op1(code, "call", Value::fixnum(1));
            }
            "array-length" => {
                self.prim(code, "%bloblet-fields", 1)?;
                self.int(code, 1);
                self.op(code, "int-sub");
            }
            "modulo" | "char->integer" | "integer->char" | "string-append" | "string-length"
            | "string-ref" | "substring" | "string=?" | "string->symbol" | "symbol->string" => self.prim(code, name, n)?,
            // The rest, as the lowering runs them: a runtime primitive, or
            // nothing at all.
            _ => match standard_primitive(name) {
                Some("%fx26-identity") => {}
                Some(p) => self.prim(code, p, n)?,
                None => return Err(format!("not yet compiled: {name}")),
            },
        }
        Ok(())
    }

    fn bloblet(&mut self, x: ExpId, op: BlobletOp, args: &[ExpId], e: &Env, depth: usize, code: &mut Vec<Item>) -> R<()> {
        match op {
            BlobletOp::Make => {
                let n = self.exps(args, e, depth, code)?;
                self.note_made(x, code);
                self.prim(code, "%make-bloblet", n)?;
            }
            BlobletOp::RMake => {
                let n = self.exps(args, e, depth, code)?;
                self.note_made(x, code);
                self.prim(code, "%region-make-bloblet", n)?;
            }
            // A field made in the heap, as its type says: as any.
            BlobletOp::Placed | BlobletOp::PlacedField if self.c.facts.datum.get(&x) == Some(&Datum::InHeap) => {
                self.exp(args[1], e, depth, code, false)?;
            }
            // `( place kind v … -- d )`: the place, then the sum or product
            // as `%make-frozen`'s operands, made there.
            // A pair: `rcons`'s, as the checker instantiated it.
            BlobletOp::Placed | BlobletOp::PlacedField if let Exp::App { args: xs, .. } = self.exp_at(args[1]).clone() => {
                self.exp(args[0], e, depth, code, false)?;
                self.exp(xs[0], e, depth + 1, code, false)?;
                self.exp(xs[1], e, depth + 2, code, false)?;
                self.note_op(x, "rcons", code);
                self.standard_on("rcons", 3, code)?;
            }
            BlobletOp::Placed | BlobletOp::PlacedField => {
                self.exp(args[0], e, depth, code, false)?;
                let n = match self.exp_at(args[1]).clone() {
                    Exp::Sum(t, v) => {
                        self.int(code, 36);
                        let sym = self.heap.intern(self.c.interner.name(t));
                        self.lit(code, sym);
                        self.exp(v, e, depth + 3, code, false)?;
                        4
                    }
                    Exp::Product(fields) => {
                        self.int(code, 37);
                        for (i, (_, f)) in fields.iter().enumerate() {
                            self.exp(*f, e, depth + 2 + i, code, false)?;
                        }
                        2 + fields.len()
                    }
                    _ => return Err("a placed construction is a sum or a product".into()),
                };
                self.note_made(x, code);
                self.prim(code, "%region-make-frozen", n)?;
            }
            BlobletOp::Ref(i) => {
                self.exps(args, e, depth, code)?;
                self.field(code, i as i64 + 2);
            }
            BlobletOp::Set(i) => {
                self.exp(args[0], e, depth, code, false)?;
                self.int(code, i as i64 + 2);
                self.exp(args[1], e, depth + 2, code, false)?;
                self.prim(code, "%bloblet-set!", 3)?;
                self.unit_after(code);
            }
            BlobletOp::Freeze => {
                self.exps(args, e, depth, code)?;
                self.op(code, "dup");
                self.lit(code, Value::TRUE);
                self.lit(code, Value::FALSE);
                self.prim(code, "%bloblet-freeze!", 3)?;
                self.op(code, "drop");
            }
            BlobletOp::Byte => {
                let n = self.exps(args, e, depth, code)?;
                self.prim(code, "%bloblet-byte", n)?;
            }
            BlobletOp::SetByte => {
                let n = self.exps(args, e, depth, code)?;
                self.prim(code, "%bloblet-set-byte!", n)?;
                self.unit_after(code);
            }
            BlobletOp::Bytes => {
                let n = self.exps(args, e, depth, code)?;
                self.prim(code, "%bloblet-bytes", n)?;
            }
            BlobletOp::RefAt | BlobletOp::RefAdd | BlobletOp::RefOwner | BlobletOp::RefOffset => {
                let n = self.exps(args, e, depth, code)?;
                let name = match op {
                    BlobletOp::RefAt => "%suffix-ref",
                    BlobletOp::RefAdd => "%suffix-ref+",
                    BlobletOp::RefOwner => "%suffix-ref-owner",
                    _ => "%suffix-ref-offset",
                };
                if matches!(op, BlobletOp::RefAt | BlobletOp::RefAdd) {
                    self.note_flat(x, code);
                }
                self.prim(code, name, n)?;
                // A new blobref's flat's bytes checked in the suffix.
                if let Some(Datum::Fits(size)) = self.c.facts.datum.get(&x).copied()
                    && matches!(op, BlobletOp::RefAt | BlobletOp::RefAdd)
                    && size > 1
                {
                    self.int(code, size as i64);
                    self.prim(code, "%fx26-suffix-fits", 2)?;
                }
            }
            // The array's length and element's size, as the checker found
            // them, after the ref and the index.
            BlobletOp::RefIndex => {
                let k = self.c.facts.operand(x).ok_or("a blobref-index the checker did not see")?;
                let n = self.exps(args, e, depth, code)?;
                self.int(code, k as i64);
                self.prim(code, "%fx26-suffix-ref-index", n + 1)?;
            }
            // The flat sum's layout, as the checker found it, between the
            // ref and the label.
            BlobletOp::RefVariant => {
                let k = self.c.facts.operand(x).ok_or("a blobref-variant! the checker did not see")?;
                self.exp(args[0], e, depth, code, false)?;
                self.int(code, k as i64);
                self.exp(args[1], e, depth + 2, code, false)?;
                self.prim(code, "%fx26-flat-variant!", 3)?;
            }
            // The array's length and element's size, after the ref.
            BlobletOp::RefLength => {
                let k = self.c.facts.operand(x).ok_or("a blobref-length the checker did not see")?;
                self.exp(args[0], e, depth, code, false)?;
                self.int(code, k as i64);
                self.prim(code, "%fx26-suffix-ref-length", 2)?;
            }
            // The scalar's layout, as the checker found it, after the ref.
            BlobletOp::RefGet | BlobletOp::RefSet => {
                let k = self.c.facts.operand(x).ok_or("a blobref read the checker did not see")?;
                self.exp(args[0], e, depth, code, false)?;
                self.int(code, k as i64);
                if op == BlobletOp::RefSet {
                    self.exp(args[1], e, depth + 2, code, false)?;
                    self.prim(code, "%fx26-suffix-ref-set!", 3)?;
                } else {
                    self.prim(code, "%fx26-suffix-ref-get", 2)?;
                }
            }
        }
        Ok(())
    }

    // --------------------------------------------------------- tagcase

    #[allow(clippy::too_many_arguments)]
    /// A `tagcase`'s arms, the sum in slot `depth`; or, if `entry`, the
    /// entry `mapping-lookup` would make it of, its tag, payload and sum
    /// read by primitives (`TODO.md` §324).
    #[allow(clippy::too_many_arguments)]
    fn arms(
        &mut self,
        arms: &[crate::ast::Arm],
        els: &Option<(Sym, ExpId)>,
        e: &Env,
        depth: usize,
        code: &mut Vec<Item>,
        tail: bool,
        end: usize,
        entry: bool,
    ) -> R<()> {
        let Some((arm, rest)) = arms.split_first() else {
            match els {
                // A checked program covers every tag; this is never reached.
                None => {
                    self.lit(code, Value::FALSE);
                    self.int(code, 0);
                    self.op(code, "field@");
                    self.done(code, tail);
                }
                // The sum of the entry, for the name to have, in the slot after it.
                Some((y, body)) if entry => {
                    let mut inner = e.clone();
                    inner.push((*y, Loc::Slot(depth + 1)));
                    self.op1(code, "slot", Value::fixnum(depth as i64));
                    self.prim(code, "%fx26-mapping-entry-sum", 1)?;
                    self.exp(*body, &inner, depth + 2, code, tail)?;
                    self.unbind(code, depth, 2, tail);
                }
                Some((y, body)) => {
                    let mut inner = e.clone();
                    inner.push((*y, Loc::Slot(depth)));
                    self.exp(*body, &inner, depth + 1, code, tail)?;
                    self.unbind(code, depth, 1, tail);
                }
            }
            return Ok(());
        };
        let next = self.fresh();
        // Is the tag this arm's?
        self.op1(code, "slot", Value::fixnum(depth as i64));
        if entry {
            self.prim(code, "%fx26-mapping-entry-tag", 1)?;
        } else {
            self.field(code, 2);
        }
        let tag = self.heap.intern(self.c.interner.name(arm.tag));
        self.lit(code, tag);
        self.op(code, "eq");
        code.push(Item::ZBranch(next));
        // The value, or its product's members, as slots after the sum.
        self.op1(code, "slot", Value::fixnum(depth as i64));
        if entry {
            self.prim(code, "%fx26-mapping-entry-payload", 1)?;
        } else {
            self.field(code, 3);
        }
        let mut bound = e.clone();
        let n = match &arm.bind {
            ArmBind::Value(x) => {
                bound.push((*x, Loc::Slot(depth + 1)));
                1
            }
            ArmBind::Fields(xs) => {
                for (j, x) in xs.iter().enumerate() {
                    self.op1(code, "slot", Value::fixnum(depth as i64 + 1));
                    self.field(code, j as i64 + 2);
                    bound.push((*x, Loc::Slot(depth + 2 + j)));
                }
                1 + xs.len()
            }
        };
        self.exp(arm.body, &bound, depth + 1 + n, code, tail)?;
        self.unbind(code, depth, n + 1, tail);
        if !tail {
            code.push(Item::Branch(end));
        }
        code.push(Item::Label(next));
        self.arms(rest, els, e, depth, code, tail, end, entry)
    }

    /// A flat sum's arms: the blobref in slot `depth`, its tag, a label,
    /// in the next; each arm's name a blobref to its variant, `k >> 8`
    /// bytes along; no arm for the tag a failure at run time.
    #[allow(clippy::too_many_arguments)]
    fn flat_arms(
        &mut self,
        arms: &[crate::ast::Arm],
        els: &Option<(Sym, ExpId)>,
        k: usize,
        e: &Env,
        depth: usize,
        code: &mut Vec<Item>,
        tail: bool,
        end: usize,
    ) -> R<()> {
        for arm in arms {
            let ArmBind::Value(x) = &arm.bind else { return Err("an arm on a flat sum that takes its variant apart".into()) };
            let next = self.fresh();
            self.op1(code, "slot", Value::fixnum(depth as i64 + 1));
            let label = self.flat_label(self.c.interner.name(arm.tag), k);
            self.lit(code, label);
            self.op(code, "eq");
            code.push(Item::ZBranch(next));
            self.op1(code, "slot", Value::fixnum(depth as i64));
            self.int(code, (k >> 8) as i64);
            self.prim(code, "%suffix-ref+", 2)?;
            let mut bound = e.clone();
            bound.push((*x, Loc::Slot(depth + 2)));
            self.exp(arm.body, &bound, depth + 3, code, tail)?;
            self.unbind(code, depth, 3, tail);
            if !tail {
                code.push(Item::Branch(end));
            }
            code.push(Item::Label(next));
        }
        match els {
            Some((y, body)) => {
                let mut inner = e.clone();
                inner.push((*y, Loc::Slot(depth)));
                self.exp(*body, &inner, depth + 2, code, tail)?;
            }
            None => {
                self.op1(code, "slot", Value::fixnum(depth as i64 + 1));
                self.prim(code, "%fx26-flat-no-arm", 1)?;
                self.done(code, tail);
            }
        }
        self.unbind(code, depth, 2, tail);
        Ok(())
    }

    /// A flat sum's label as a value: a number as it is, where the key is
    /// numeric (`k`'s bit 3); else the symbol.
    fn flat_label(&mut self, name: &str, k: usize) -> Value {
        if k & 8 != 0 { Value::fixnum(name.parse().expect("checked")) } else { self.heap.intern(name) }
    }

    // -------------------------------------------------------- programs

    fn push_global(&mut self, n: Sym) -> Value {
        let undefined = self.heap.undefined_closure();
        let name = self.heap.intern(self.c.interner.name(n));
        let g = self.heap.make_bloblet(const { kind("bloblet") }, GLOBAL_FIELDS, 0, true);
        self.heap.set_bloblet_slot(g, GLOBAL_VALUE, undefined);
        self.heap.set_bloblet_slot(g, GLOBAL_NAME, name);
        // As a session planned it, for its definition's stamp.
        let first = self.heap.first_global_writes(self.c.interner.name(n));
        self.heap.set_bloblet_slot(g, GLOBAL_WRITES, Value::fixnum(first));
        self.genv_index.entry(n).or_default().push((self.genv.len(), Loc::Global(g)));
        self.genv.push((n, Loc::Global(g)));
        // At its binding's type, if a definition's (`Facts::defined`): a
        // name defined again at another type is another global, of a type
        // of its own.
        let t = self.binding_ty.take().or_else(|| self.c.global_type(n));
        if let Some(certs) = &mut self.certs
            && let Some(t) = t
        {
            certs.globals.insert(g.raw(), t);
        }
        g
    }

    /// With certificates wanted: word `w`'s, made from its lambda's
    /// signature, which the checker kept by its body; each parameter's and
    /// free value's type by name (a lifted procedure's added parameters are
    /// the free variables it would have captured).
    fn certify_lambda(&mut self, w: Value, params: &[Sym], body: ExpId, fv: &[Sym]) {
        if self.certs.is_none() {
            return;
        }
        // A `prompt`'s body, which the compiler makes a thunk: of the type
        // and effect checking found the body of.
        let thunk;
        let sig = match self.c.facts.lambdas.get(&body) {
            Some(sig) => sig,
            None if params.is_empty() => {
                let (Some(&result), Some(effect)) = (self.c.facts.types.get(&body), self.c.facts.effects.get(&body)) else { return };
                thunk = crate::check::LambdaSig { params: Vec::new(), frees: Vec::new(), result, effect: effect.clone(), inside: Vec::new(), spec: None };
                &thunk
            }
            None => return,
        };
        let Some(mut cert) = self.lambda_cert(params, body, fv, sig) else { return };
        // An `allof`'s lambda, and each inside one: verified at each
        // member's signature too (`NodeFacts::lambda_variants`), its
        // closures of their `allof`.
        if let Some(vs) = self.c.facts.lambda_variants.get(&body) {
            cert.variants = vs.iter().filter_map(|(v, m)| self.lambda_cert(params, body, fv, v).map(|c| self.at_member(c, m))).collect();
        }
        if let Some(certs) = &mut self.certs {
            certs.words.insert(w.raw(), cert);
        }
    }

    /// Certificate `cert` of the word assembled last, its notes and
    /// operations made of what checking found at member `m` where they are
    /// made of what checking found (`fact_of`): one where `m` found nothing
    /// kept as the last member's check left it.
    fn at_member(&self, mut cert: crate::typed_cells::Cert, m: &crate::check::MemberFacts) -> crate::typed_cells::Cert {
        use crate::typed_cells::{Prop, Term};
        for (note, fact) in cert.notes.iter_mut().zip(&self.last_facts.0) {
            if let (Some((x, Fact::Type)), [Prop::Has(Term::Slot(d), _)]) = (fact, &note.1[..])
                && let Some(&t) = m.types.get(x)
            {
                note.1 = vec![Prop::Has(Term::Slot(*d), t)];
            }
        }
        for (op, fact) in cert.ops.iter_mut().zip(&self.last_facts.1) {
            let found = match fact {
                Some((x, Fact::Insts)) => m.insts.get(x).cloned(),
                Some((x, Fact::ValueInsts)) => m.value_insts.get(x).cloned(),
                Some((x, Fact::ProjArgs)) => m.proj_args.get(x).cloned(),
                Some((x, Fact::Copied)) => m.insts.get(x).filter(|i| i.len() == 4).map(|i| i[..3].to_vec()),
                _ => None,
            };
            if let Some(inst) = found {
                op.2 = inst;
            }
            if let Some((x, Fact::Made)) = fact
                && let Some(&t) = m.types.get(x)
            {
                op.2[0] = crate::ast::D::Type(t);
            }
        }
        cert
    }

    /// Word `w`'s certificate (`certify_lambda`), from signature `sig`.
    fn lambda_cert(&self, params: &[Sym], body: ExpId, fv: &[Sym], sig: &crate::check::LambdaSig) -> Option<crate::typed_cells::Cert> {
        // A name its lambda does not bind or see: a lifted procedure's added
        // parameter (free in a sibling), or a module's member (seen through
        // `%include`); its type as another lambda saw it, or a global's.
        // The certificate is not trusted, so a wrong guess only fails.
        let c = self.c;
        // A name a module's item uses from what the module includes: the
        // lambda's body is `(with %include …)`, its free variable
        // `%include`, whose module type has the name among its values
        // (`Compiler::included_names` captures them).
        let included = |n: &Sym| {
            sig.frees.iter().filter(|(m, _)| c.interner.name(*m) == "%include").find_map(|(_, t)| match c.arena.get(c.arena.resolve(*t)) {
                crate::ast::Ty::Module { vals, .. } => vals.iter().find(|(v, _)| v == n).map(|(_, t)| *t),
                _ => None,
            })
        };
        // Else as a reference to it in the body was checked: the binding the
        // body saw (a parameter that hides it is found first, above). In the
        // body by the trees' structure, not by where it is written
        // (`ids::subtrees`).
        let inside = crate::ids::subtrees(c, &[body]);
        // The first such reference, by where it is: the facts are a map, and
        // two references may have been checked at types that differ.
        let referred = |n: &Sym| {
            inside
                .iter()
                .filter(|e| matches!(c.arena.exp_at(**e), Exp::Var(m) if m == n))
                .filter_map(|e| c.facts.types.get(e).map(|t| ((c.arena.span_of(*e).start, e.0), *t)))
                .min_by_key(|(k, _)| *k)
                .map(|(_, t)| t)
        };
        // Else as the innermost lambda around this one that binds it has it:
        // another lambda's of the name (another `tag`, say) is not this one's.
        let parents = self.parents.get_or_init(|| crate::ids::parents(c));
        let around = |n: &Sym| {
            std::iter::successors(Some(body), |x| parents.get(x).copied())
                .filter_map(|e| c.facts.lambdas.get(&e))
                .find_map(|s| s.params.iter().chain(&s.frees).find(|(m, _)| m == n).map(|(_, t)| *t))
        };
        let elsewhere = |n: &Sym| referred(n).or_else(|| around(n)).or_else(|| c.global_type(*n));
        let by_name = |n: &Sym| sig.params.iter().rev().chain(sig.frees.iter()).find(|(m, _)| m == n).map(|(_, t)| *t).or_else(|| included(n)).or_else(|| elsewhere(n));
        let (Some(ps), Some(fs)) = (params.iter().map(by_name).collect::<Option<Vec<_>>>(), fv.iter().map(by_name).collect::<Option<Vec<_>>>()) else { return None };
        let poly = self.c.facts.generalized.get(&body).cloned().unwrap_or_default();
        let conversion = self.c.facts.conversions.get(&body).copied();
        // Each of the lambda's own parameters as bound inside it; an added
        // one's, as declared.
        let inside: Vec<Option<(TyId, Vec<crate::ast::DVar>)>> =
            params.iter().map(|p| sig.params.iter().position(|(m, _)| m == p).and_then(|k| sig.inside.get(k).cloned())).collect();
        // Its specification, each parameter it names by its slot in the
        // word (a lifted procedure's added parameters among them).
        use crate::logic::{Expr, Formula};
        let spec = sig.spec.as_ref().and_then(|spec| {
            let slots: Option<Vec<usize>> = sig.params.iter().map(|(n, _)| params.iter().position(|p| p == n)).collect();
            let slots = slots?;
            let at = |n: &crate::ast::Named| n.renumbered(&|i| slots[i]);
            let mut names = vec![None; params.len()];
            for (i, k) in slots.iter().enumerate() {
                names[*k] = spec.params.get(i).copied().flatten();
            }
            let (requires, ensures) = (spec.requires.subst(&|n| Expr::Atom(at(n)), &|n| Formula::Holds(at(n))), spec.ensures.subst(&|n| Expr::Atom(at(n)), &|n| Formula::Holds(at(n))));
            Some(std::rc::Rc::new(crate::ast::Spec { params: names, result: spec.result, requires, ensures }))
        });
        let cert = crate::typed_cells::Cert {
            poly,
            inside,
            params: ps,
            frees: fs,
            result: Some(sig.result),
            effect: Some(sig.effect.clone()),
            notes: self.last_notes.clone(),
            ops: self.last_ops.clone(),
            gens: self.last_gens.clone(),
            packs: self.last_packs.clone(),
            regions: self.last_regions.clone(), opens: self.last_opens.clone(), masks: self.last_masks.clone(), sources: self.last_sources.clone(),
            conversion,
            own_ops: Vec::new(),
            vsubr: None,
            spec,
            variants: Vec::new(),
        };
        Some(cert)
    }

    /// A literal, under ascriptions: what a module's member may be to be
    /// folded.
    fn literal_of(&self, x: ExpId) -> Option<Value> {
        match self.exp_at(x).clone() {
            Exp::Int(k) => Some(Value::fixnum(k)),
            Exp::Bool(b) => Some(Value::boolean(b)),
            Exp::Char(c) => Some(Value::char(c)),
            Exp::The { exp: body, .. } | Exp::PLambda { body, .. } | Exp::Proj { body, .. } => self.literal_of(body),
            _ => None,
        }
    }

    /// The constant a top-level definition's expression is, if it is one: a
    /// literal; a constant global; a re-export of a module's literal member.
    fn const_of(&mut self, x: ExpId) -> Option<Value> {
        if let Some(v) = self.literal_of(x) {
            return Some(v);
        }
        // A list nothing writes, of literals: made once, here.
        if self.c.facts.frozen_defines.contains(&x) {
            return self.const_list(x);
        }
        match self.exp_at(x).clone() {
            Exp::Var(n) => match self.where_is(&Vec::new(), n) {
                Some(Loc::Global(g)) => self.const_globals.get(&g.raw()).copied(),
                _ => None,
            },
            Exp::With { module, body } => {
                let Exp::Var(f) = *self.exp_at(body) else { return None };
                let Some(Loc::Global(g)) = self.where_is(&Vec::new(), module) else { return None };
                self.module_consts.get(&g.raw())?.iter().find(|(n, _)| *n == f).map(|(_, v)| *v)
            }
            _ => None,
        }
    }

    /// The list `x` makes, if it is one of literals (integers, booleans,
    /// characters, symbols): `nil`, `(list e …)`, `(cons e l)`, a global
    /// that is such a list, or a call of a small procedure noted to be
    /// inlined (`inlines`) whose body makes one from its arguments, so that
    /// a helper that builds a list is seen through as register code sees
    /// through it. Made in the heap now, as constant data (it is at a
    /// region nothing writes: `frozen_defines`).
    fn const_list(&mut self, x: ExpId) -> Option<Value> {
        let v = self.const_value(x, &[], 0)?;
        (v.is_pair() || v == Value::NULL).then_some(v)
    }

    /// Constant `x`, a quote's (`Exp::Quote`), made now and interned
    /// (`Heap::intern_datum`): the one object equal to it, at every copy of
    /// the quote and every quote of it. As `c-quote-cell`.
    /// The constant quote `e`, of datum `x`, makes: `eqv?`'s witness (an
    /// `eqv_plans` fact), a key description no program sees, made its plan,
    /// a datum, now, once (`fixpt_runtime::eqtable::plan_of`, `TODO.md`
    /// §325), so that no call compiles it; else the datum.
    pub(crate) fn quote_at(&mut self, e: ExpId, x: &crate::heap_syn::Form) -> Value {
        let v = self.quote_value(x);
        if !self.c.facts.eqv_plans.contains(&e) {
            return v;
        }
        let plan = fixpt_runtime::eqtable::plan_of(self.heap, v);
        self.heap.intern_datum(plan)
    }

    pub(crate) fn quote_value(&mut self, x: &crate::heap_syn::Form) -> Value {
        let sx = self.c.syn_in(self.heap, |c| crate::sx::datum_sx(x.get(), &c.interner));
        let v = self.datum_value(&sx);
        self.heap.intern_datum(v)
    }

    /// Datum `x` in the heap, as a reader makes it: its atoms those the
    /// parser lets a constant have (`Checker::constant_atoms`).
    fn datum_value(&mut self, x: &crate::sx::Sx) -> Value {
        use crate::sx::Sx;
        match x {
            Sx::Bool(b) => Value::boolean(*b),
            Sx::Char(c) => Value::char(*c),
            Sx::Int(n) => Value::fixnum(i64::try_from(*n).expect("a reader's integer")),
            Sx::Float(f) => self.heap.make_flonum(*f),
            Sx::Str(t) => self.heap.make_string(t),
            Sx::Sym(name) => self.heap.intern(name),
            Sx::Keyword(n) => {
                let s = self.heap.intern(n);
                self.heap.make_keyword(s)
            }
            Sx::Utf8(t) => self.heap.make_utf8(t),
            Sx::Bytes(b) => self.heap.make_bytevector(b),
            Sx::List(items) => self.list_value(items, Value::NULL),
            Sx::Dotted(items, tail) => {
                let t = self.datum_value(tail);
                self.list_value(items, t)
            }
            Sx::Vector(items) => {
                let vs: Vec<Value> = items.iter().map(|i| self.datum_value(i)).collect();
                self.heap.vector_from(&vs)
            }
        }
    }

    /// `items`, consed onto `tail`.
    fn list_value(&mut self, items: &[crate::sx::Sx], tail: Value) -> Value {
        items.iter().rev().fold(tail, |acc, item| {
            let v = self.datum_value(item);
            self.heap.cons(v, acc)
        })
    }

    /// What `x` is, as constant data, where its names are `env`'s values:
    /// a literal, a symbol, a list of such, or a call of a procedure of
    /// `inlines` on such, at most `UNROLL_LIMIT` calls deep.
    fn const_value(&mut self, x: ExpId, env: &[(Sym, Value)], depth: usize) -> Option<Value> {
        if let Some(v) = self.literal_of(x) {
            return Some(v);
        }
        match self.exp_at(x).clone() {
            Exp::Symbol(s) => {
                let name = self.c.interner.name(s).to_string();
                Some(self.heap.intern(&name))
            }
            Exp::The { exp: body, .. } | Exp::PLambda { body, .. } | Exp::Proj { body, .. } => self.const_value(body, env, depth),
            Exp::Var(n) => {
                if let Some((_, v)) = env.iter().rev().find(|(m, _)| *m == n) {
                    return Some(*v);
                }
                match self.where_is(&Vec::new(), n) {
                    None if self.name(n) == "nil" => Some(Value::NULL),
                    Some(Loc::Global(g)) => self.const_globals.get(&g.raw()).copied(),
                    _ => None,
                }
            }
            Exp::App { fun, args } => {
                let Exp::Var(f) = *self.exp_at(fun) else { return None };
                if env.iter().any(|(m, _)| *m == f) {
                    return None;
                }
                let vs: Vec<Value> = args.iter().map(|a| self.const_value(*a, env, depth)).collect::<Option<_>>()?;
                if self.where_is(&Vec::new(), f).is_none() {
                    return match (self.name(f), &vs[..]) {
                        ("list", _) => Some(vs.iter().rev().fold(Value::NULL, |d, a| self.heap.cons(*a, d))),
                        ("cons", [a, d]) if d.is_pair() || *d == Value::NULL => Some(self.heap.cons(*a, *d)),
                        _ => None,
                    };
                }
                // A small procedure noted to be inlined: its body, its
                // parameters the arguments, in the globals it saw.
                let k = self.global_inline(f, vs.len())?;
                if depth >= UNROLL_LIMIT {
                    return None;
                }
                let (body, genv_len) = (self.inlines[k].body, self.inlines[k].genv_len);
                let inner: Vec<(Sym, Value)> = self.inlines[k].params.iter().copied().zip(vs).collect();
                let outer = self.genv_limit.replace(genv_len);
                let v = self.const_value(body, &inner, depth + 1);
                self.genv_limit = outer;
                v
            }
            _ => None,
        }
    }

    /// After a top-level definition of `exp` set global `g`: whether
    /// `g` is a constant now, and, if `exp` is a module, its literal members.
    fn note_constant(&mut self, g: Value, exp: ExpId) {
        self.const_globals.remove(&g.raw());
        if let Some(v) = self.const_of(exp) {
            self.const_globals.insert(g.raw(), v);
        }
        self.module_consts.remove(&g.raw());
        if let Exp::Module(items) = self.exp_at(exp).clone() {
            let lits: Vec<(Sym, Value)> = items
                .iter()
                .filter_map(|item| match item {
                    ModItem::Val { name, init, .. } => self.literal_of(*init).map(|v| (*name, v)),
                    _ => None,
                })
                .collect();
            self.module_consts.insert(g.raw(), lits);
        }
    }

    /// Whether a procedure noted to be inlined or specialized when the
    /// globals were `genv_len` long is the one its name means here: where a
    /// body inlined is compiled, the globals as that body saw them
    /// (`genv_limit`); a later definition of the name, which that body does
    /// not see, has its own note. What the guards assume of the global is
    /// then what was noted of it.
    pub(super) fn sees(&self, genv_len: usize) -> bool {
        self.genv_limit.is_none_or(|l| genv_len <= l)
    }

    /// Which of `inlines` a call of global `name` with `n` arguments may
    /// inline: not a module's member, which only its calls in `member_calls`
    /// name.
    pub(super) fn global_inline(&self, name: Sym, n: usize) -> Option<usize> {
        self.inlines.iter().position(|i| !i.member && i.name == name && i.params.len() == n && self.sees(i.genv_len))
    }

    /// A `global!` of `g` emitted: once it runs, `g` written once more.
    fn wrote(&mut self, g: Value) {
        let n = self.writes_now(g);
        self.writes.insert(g.raw(), n + 1);
        if let Some(k) = self.form_writes.iter().position(|c| *c == g) {
            self.form_writes.remove(k);
        }
    }

    /// How many times `g` has been written once the `global!`s emitted so
    /// far have run: what its cell said before this program, and the
    /// program's own.
    fn writes_now(&self, g: Value) -> i64 {
        self.writes.get(&g.raw()).copied().unwrap_or_else(|| self.heap.bloblet_slot(g, GLOBAL_WRITES).as_fixnum())
    }

    /// What a `global-guard` of `g` made now expects: how many times `g` has
    /// been written once the form being compiled has run, its own writes
    /// too. Code it makes may run before then, as the form runs, and its
    /// fast version then falls back; but most runs are after, as a
    /// procedure calling itself through its own global is.
    pub(super) fn writes_expected(&self, g: Value) -> Value {
        Value::fixnum(self.writes_now(g) + self.form_writes.iter().filter(|c| **c == g).count() as i64)
    }

    /// The global a definition of `n` sets: the one `n` has, if the
    /// definition assigns it (`Top`'s `assigns`); else a new one.
    /// The global for definition `exp` of `n` (`global_for`), its cell's
    /// type its binding's (`Facts::defined`).
    fn global_defined(&mut self, n: Sym, exp: ExpId, assigns: bool) -> Value {
        self.binding_ty = self.c.facts.defined.get(&exp).copied();
        let g = self.global_for(n, assigns);
        self.binding_ty = None;
        g
    }

    fn global_for(&mut self, n: Sym, assigns: bool) -> Value {
        self.inlines.retain(|i| i.member || i.name != n);
        self.specials.retain(|i| i.name != n);
        self.unrolls.retain(|i| i.name != n);
        match self.global(n, self.genv.len()) {
            Some(Loc::Global(g)) if assigns => g,
            _ => self.push_global(n),
        }
    }

    /// A checked program's forms, as the checker found them, to one word
    /// that runs it and leaves its last expression's value (unit if none).
    pub fn program(&mut self, tops: &[Top]) -> R<Value> {
        // Its phase (`TODO.md` §252).
        let _phase = fixpt_memmgmt::phases::enter("rust-compile");
        let mut code = Vec::new();
        let mut has_value = false;
        for t in tops {
            match t {
                Top::Define { name, exp, recursive, assigns, .. } => {
                    if has_value {
                        self.op(&mut code, "drop");
                    }
                    // A lambda's global first, so that it can call itself:
                    // through the global, as any use of it does, which holds
                    // whatever the name is defined as when the call is made
                    // (`docs/fx26.md`, "Redefinition"). A procedure that must
                    // call itself binds itself locally, with `letrec`.
                    // A module defined again no longer says what its
                    // re-exports are.
                    self.modules.retain(|(m, _, _)| m != name);
                    // The cell it writes, if one its body can name: one it
                    // assigns, or its own, for a recursive one.
                    self.form_writes = match self.global(*name, self.genv.len()) {
                        Some(Loc::Global(g)) if *assigns => vec![g],
                        _ => Vec::new(),
                    };
                    let g = if !recursive {
                        self.plan_for(*exp);
                        self.exp(*exp, &Vec::new(), 0, &mut code, false)?;
                        self.form_twins()?;
                        self.keep_members(*name, *exp);
                        let g = self.global_defined(*name, *exp, *assigns);
                        // After its global, which forgets what the name was.
                        self.reexport_inline(*name, *exp);
                        self.note_constant(g, *exp);
                        g
                    } else {
                        let g = self.global_defined(*name, *exp, *assigns);
                        self.form_writes = vec![g];
                        self.note_constant(g, *exp);
                        if let Some((_, _, None)) = self.lambda_of(*exp) {
                            self.defining = Some(*name);
                            self.name_word_for(*name);
                        }
                        self.plan_for(*exp);
                        self.exp(*exp, &Vec::new(), 0, &mut code, false)?;
                        self.form_twins()?;
                        self.defining = None;
                        // Small enough, and not calling itself: inlined
                        // where it is called. Not one that stays cellular
                        // (`stay-cellular`), which would make its callers so.
                        let stays = |c: &Self, body| c.c.interner.get("stay-cellular").is_some_and(|s| c.mentions(body, s));
                        if let Some((params, body, None)) = self.lambda_of(*exp)
                            && self.inline_room(body, INLINE_LIMIT) >= 0
                            && !self.mentions(body, *name)
                            && !stays(self, body)
                        {
                            let genv_len = self.genv.len();
                            self.inlines.push(Inline { name: *name, params, body, genv_len, member: false, guard: None });
                        } else if let Some((params, body, None)) = self.lambda_of(*exp)
                            && self.inline_room(body, SPECIAL_LIMIT) >= 0
                            && !stays(self, body)
                        {
                            // Else, with a parameter only called: specialized
                            // where it is called with a lambda there.
                            let n = params.len();
                            let found = (0..n).find_map(|k| {
                                let mut arity = None;
                                (self.call_only(body, params[k], *name, k, n, &mut arity) && arity.is_some()).then(|| (k, arity.unwrap_or(0)))
                            });
                            if let Some((param, arity)) = found {
                                let (word, genv_len) = (self.last_word, self.genv.len());
                                self.specials.push(Special { name: *name, word, params, body, genv_len, param, arity });
                            }
                        }
                        // Small and calling itself: unrolled where called
                        // with a constant list.
                        if let Some((params, body, None)) = self.lambda_of(*exp)
                            && self.mentions(body, *name)
                            && self.inline_room(body, INLINE_LIMIT) >= 0
                            && !stays(self, body)
                        {
                            let genv_len = self.genv.len();
                            self.unrolls.push(Inline { name: *name, params, body, genv_len, member: false, guard: None });
                        }
                        g
                    };
                    self.op1(&mut code, "global!", g);
                    self.wrote(g);
                    has_value = false;
                }
                // Every name's global first; then each lambda, which runs
                // nothing.
                Top::DefineRec { bindings, assigns } => {
                    if has_value {
                        self.op(&mut code, "drop");
                    }
                    let gs: Vec<Value> = bindings.iter().map(|(n, _, _)| self.global_for(*n, *assigns)).collect();
                    self.form_writes = gs.clone();
                    for ((_, _, e), g) in bindings.iter().zip(&gs) {
                        self.note_constant(*g, *e);
                    }
                    for ((n, _, e), g) in bindings.iter().zip(gs) {
                        if let Some((_, _, None)) = self.lambda_of(*e) {
                            self.name_word_for(*n);
                        }
                        self.plan_for(*e);
                        self.exp(*e, &Vec::new(), 0, &mut code, false)?;
                        self.form_twins()?;
                        self.op1(&mut code, "global!", g);
                        self.wrote(g);
                    }
                    has_value = false;
                }
                Top::Exp(k) => {
                    if has_value {
                        self.op(&mut code, "drop");
                    }
                    self.form_writes.clear();
                    self.plan_for(k.exp);
                    self.exp(k.exp, &Vec::new(), 0, &mut code, false)?;
                    self.form_twins()?;
                    has_value = true;
                }
                _ => {}
            }
        }
        if !has_value {
            let u = self.unit();
            self.lit(&mut code, u);
        }
        self.op(&mut code, "exit");
        if self.plan_check {
            for m in &self.plan_mismatches {
                eprintln!("PLAN differs: {m}");
            }
            eprintln!("PLAN checked {}, {} differ", self.plan_checks, self.plan_mismatches.len());
        }
        let w = self.assemble(&code, "program")?;
        if let Some(certs) = &mut self.certs {
            certs.words.insert(w.raw(), crate::typed_cells::Cert { notes: self.last_notes.clone(), ops: self.last_ops.clone(), gens: self.last_gens.clone(), packs: self.last_packs.clone(), regions: self.last_regions.clone(), opens: self.last_opens.clone(), masks: self.last_masks.clone(), sources: self.last_sources.clone(), ..Default::default() });
        }
        Ok(w)
    }
}

/// The runtime primitive a standard operation runs as: as `standard.fx`
/// says, from the lowering's table.
/// `s`'s operator, if it is a call; else `s` (`c-app-op`).
pub(crate) fn app_op(arena: &crate::ast::Arena, s: ExpId) -> ExpId {
    match arena.exp_at(s) {
        Exp::App { fun, .. } => *fun,
        _ => s,
    }
}

/// The name of the symbol `name` applied to `args` makes, if it is
/// `(string->symbol "name")` (`TODO.md` §326, 2; `c-symbol-literal`): a
/// string's symbol is the interned one of its name, a quote's, and a
/// literal's text never changes, so the call is that quote, made once.
pub(crate) fn symbol_literal(c: &Checker, name: &str, args: &[ExpId]) -> Option<String> {
    match (name, args) {
        ("string->symbol", [a]) => match c.arena.exp_at(*a) {
            Exp::Str(t) => Some(t.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Standard operation `name` as the compilers run it on `args`, the call
/// `x` (`TODO.md` §326, 3; `c-run-as`): `equal?` of a literal that is one
/// object equal to itself alone, an immediate, is `eq?`, exactly: a quoted
/// symbol, a character, a boolean, unit, or an integer that is a fixnum,
/// tested here (the parsers write a larger one as arithmetic, but that is
/// theirs to keep, not this rule's to assume); else what its operands'
/// types say it runs as (`NodeFacts::equal_as`). And `(eqv? a b)`, read
/// `(%eqv? w a b)`, as its witness's description says, on `a` and `b`
/// alone. And `(display e)`, `(write e)` as `(display/type d e)`,
/// `(write/type d e)`, `d` the quote of how `e`'s type is printed
/// (`NodeFacts::shown`, `TODO.md` §357), and `(rep-of T)`, `((proj %rep-of
/// T))`, as `(%identity-of d)`, its value that description; and each other
/// call given a description, `identity-of`'s and the rest (`keys.rs`,
/// §358), on it first, an `eqv?`'s witness made its plan (`quote_at`). With
/// the operands it runs on.
/// The standard operations whose calls the checkers note a description
/// at, which the compilers give them first, a constant no program writes
/// (`keys.rs`, `TODO.md` §358): their types say the operands after it.
pub(crate) const DESCRIBED: [&str; 10] = [
    "%identity-of",
    "%eqv?",
    "%data->bytes",
    "%bytes->data",
    "%mapping->file",
    "%mmap-mapping-file",
    "%mmap-mapping-store",
    "%mapping-store-add!",
    "%mapping-store-merge!",
    "%mapping-store-commit!",
];

pub(crate) fn run_as<'a>(c: &Checker, x: ExpId, name: String, args: &'a [ExpId]) -> (String, std::borrow::Cow<'a, [ExpId]>) {
    use std::borrow::Cow;
    if name == "%eqv?"
        && args.len() == 2
        && let Some(Some(k)) = c.facts.equal_as.get(&x)
    {
        return (k.name().to_string(), Cow::Borrowed(args));
    }
    if let Some((_, q)) = c.facts.shown.get(&x) {
        let given = |name: String| (name, Cow::Owned([*q].into_iter().chain(args.iter().copied()).collect()));
        match (name.as_str(), args) {
            ("display" | "write", [_]) => return given(format!("{name}/type")),
            ("%rep-of", []) => return given("%identity-of".to_string()),
            (n, _) if DESCRIBED.contains(&n) => return given(name),
            _ => {}
        }
    }
    if name != "equal?" || args.len() != 2 {
        return (name, Cow::Borrowed(args));
    }
    let atom = |a: &ExpId| match c.arena.exp_at(*a) {
        Exp::Int(n) => fixpt_heap::Value::try_fixnum(*n).is_some(),
        x => matches!(x, Exp::Symbol(_) | Exp::Char(_) | Exp::Bool(_) | Exp::Unit),
    };
    if args.iter().any(atom) {
        return ("eq?".to_string(), Cow::Borrowed(args));
    }
    (crate::check::EqualAs::name_of(c.facts.equal_as.get(&x).copied().flatten()).to_string(), Cow::Borrowed(args))
}

/// Of `s`, a call of the standard `mapping-lookup` (`name` its operator's
/// standard name, as the compiler finds it), its arguments, if no arm of
/// `arms` takes a product apart: a `tagcase` on it reads the entry in place
/// of the sum (`TODO.md` §324; `c-mapping-lookup-args`).
pub(crate) fn mapping_lookup_args(arena: &crate::ast::Arena, s: ExpId, arms: &[crate::ast::Arm], name: Option<&str>) -> Option<Vec<ExpId>> {
    match arena.exp_at(s) {
        Exp::App { args, .. }
            if name == Some("mapping-lookup") && args.len() == 2 && arms.iter().all(|a| matches!(a.bind, ArmBind::Value(_))) =>
        {
            Some(args.clone())
        }
        _ => None,
    }
}

pub(crate) fn standard_primitive(name: &str) -> Option<&'static str> {
    crate::lower::STANDARD.iter().find(|(fx, _, _)| *fx == name).and_then(|(_, scheme, _)| {
        (*scheme == "%fx26-identity" || fixpt_engine::cellular::runtime_primitive(scheme).is_some()).then_some(*scheme)
    })
}

/// Every routine this compiler emits names one the machine has.
const _: () = assert!(ROUTINES.len() > 38);
