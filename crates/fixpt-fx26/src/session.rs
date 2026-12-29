//! Running FX-26: check, lower, evaluate.
//!
//! One top-level form at a time, in one environment: a definition stays
//! defined, for the checker (`Checker::top`) and for the Scheme session
//! (`lower::Globals`) alike. The lowered code goes across as syntax
//! (`sx::Code`), its symbols by name, since the checker and the Scheme
//! session intern symbols separately; it is written out only for `,code`.
//!
//! Running goes through `Session::eval_forms_capturing`, the syntax-given
//! `eval_capturing`, which is the whole of what the three FX front ends'
//! sessions had in common: evaluate, and keep what the program printed apart
//! from its value.

use crate::check::Checker;
use crate::error::{FxError, R};
use crate::lower::{Globals, lower};
use crate::sx::{Code, Sx};
use crate::top::Top;
use crate::heap_syn::Form;
use fixpt_read::{FileId, Span, Sym};
use fixpt_heap::layout::cellular::{GLOBAL_VALUE, GLOBAL_WRITES};
use fixpt_scheme::Session;

/// The FX-26 run-time environment, as Scheme.
pub const RUNTIME: &str = include_str!("runtime.scm");

/// `f` on `checker`, a session's, with the session's heap, `scheme`'s,
/// lent for its syntax (`Checker::with_heap`). Apart from the session, so
/// that `f` may borrow the session's other fields.
pub(crate) fn checking<T>(checker: &mut Checker, scheme: &mut crate::front::Front, f: impl FnOnce(&mut Checker) -> T) -> T {
    let rt = scheme.runtime_unrooted();
    let heap = &mut rt.heap;
    // Before the outermost, a collection if one is due, as a checker's own
    // heap has (`Checker::syn`): else what the Rust checker leaves, which
    // only FX-26 code's safepoints would collect, grows the heap without
    // bound where none runs. Every handle is a root, and the checker's
    // syntax is held only by its handles (`Form`, `Kept`), whose global
    // the heap updates.
    if !checker.syntax_lent() && heap.collection_due() {
        heap.collect_due(&mut []);
    }
    // The runtime lent with it: a procedural macro's transformer runs there
    // (`phase1.rs`; `TODO.md` §278).
    checker.with_runtime(rt, f)
}

/// What the front end written in FX-26 is given of a form: a text, or the
/// Rust checker's forms, handed over by whoever runs it, once it has what
/// it runs loaded (`Fx26Session::handed`).
#[derive(Clone, Copy)]
enum Input<'a> {
    Text(&'a str),
    Forms(&'a [Form]),
}

impl<'a> Input<'a> {
    /// It as the parse is given it: a text's places counted from `base`;
    /// forms as `handed`, which [`Fx26Session::handed`] made of them.
    fn given<'h>(self, handed: &'h Option<crate::syn::Handed>, base: i64) -> crate::syn::Given<'h>
    where
        'a: 'h,
    {
        match (self, handed) {
            (Input::Text(text), _) => crate::syn::Given::Text(text, base),
            (Input::Forms(_), Some(h)) => crate::syn::Given::Syn(h),
            (Input::Forms(_), None) => unreachable!("forms handed before they are given"),
        }
    }
}

/// An expression made a procedure of no arguments (`with_native_thunk`):
/// a text, or the Rust checker's form, handed over.
enum Exp {
    Text(String),
    Form(Form),
}

/// Default evaluation budget for one form, as FX-87's.
pub const DEFAULT_STEP_LIMIT: u64 = 20_000_000;

pub struct Fx26Session {
    pub checker: Checker,
    /// REPL entries of type definitions that name types not defined yet:
    /// held, unrun, until those are (`Fx26Session::consider`).
    pub pending: Vec<Pending>,
    /// What it runs on: a host, and a Scheme session made on it only where
    /// lowered code runs (`crate::front`).
    pub scheme: crate::front::Front,
    pub globals: Globals,
    /// How checked forms run.
    pub strategy: Strategy,
    /// Under `Strategy::Cellular`: whether the compiler written in FX-26
    /// makes each lambda's register code too, for a machine that runs it.
    pub register_code: bool,
    /// Whether the FX-26 front end's checker and compilers run as register
    /// code (`front_end_as_register_code`), made so when first loaded; the
    /// runtime's `front_end_run_word` must be a machine for register code.
    pub front_end_compiled: bool,
    /// Whether that register code is the native convention's
    /// (`front_end_as_register_code`): checked so, its closures made native
    /// as they are made, by the runtime's `adapt`, which must compile them.
    pub front_end_native: bool,
    /// How that native code is kept in the cache, after the front end's
    /// first run, and read back (`TODO.md` §126); without it, the front end
    /// is compiled and run natively in every session, its word kept.
    pub native_keeping: Option<NativeKeeping>,
    /// Whether this session may make the native front end where its cache
    /// has none: only where `adapt` compiles what it adapts
    /// (`fixpt_native::direct::compile_when_adapting`, the CLI's). Elsewhere
    /// (by default, a library's session, a test's) the native front end is
    /// read back from its cache or not taken: without it the cellular one,
    /// since made here its closures would be cellular code run through
    /// adapters on the machine written in Rust, slower than either.
    pub makes_native_front_end: bool,
    /// Whether the program's convention is native (a `nativecc` machine;
    /// set by [`set_native_convention`](Fx26Session::set_native_convention)).
    native_convention: bool,
    /// Whether naming a global reads it (`set_globals_effects`).
    globals_effects: bool,
    /// Whether re-runs wait (`set_defer_reruns`).
    defer_reruns: bool,
    /// How many entries are running, one inside another (`expansion`).
    entries_running: u32,
    /// Whether the FX-26 checker holds aside its last check's breaks
    /// (`Session::hold_breaks`).
    breaks_held: bool,
    /// Whether the form running is one the pieces written in FX-26 made
    /// already (`run_forms`).
    own_made: bool,
    /// The conversions of a `define-generative` the session ran form by
    /// form, which the pieces written in FX-26 made of the form itself, not
    /// yet run as the reader's definitions of them: each such definition is
    /// one they made (`own_made`), once (`TODO.md` §271).
    generative_made: Vec<Sym>,
    /// Under `Strategy::Cellular` with the native convention: how an
    /// expression form is run, in place of the cellular machine.
    pub native_runner: Option<NativeRunner>,
    /// And how a definition's procedure, made by cellular code, is compiled
    /// to a native closure of the same code: for the definitions the native
    /// runner declines, and `define-rec`'s.
    pub native_compiler: Option<NativeCompiler>,
    /// The same by the compiler written in FX-26, in place of
    /// `native_compiler`'s, and before `native_runner` runs an expression
    /// (which it then gives the native closure, or, if this declined, the
    /// cellular one): `fx-regs-fxjit-nativecc`.
    pub native_fx: Option<NativeFx>,
    /// Under `Strategy::Cellular`: whether the checker written in FX-26 has
    /// begun this session's program, so that each form is checked after the
    /// ones before (`check-more`), and compiled alone against the globals
    /// they made, which the compiler keeps.
    own_begun: bool,
    /// The state this session's program is in, as the checker written in
    /// FX-26 has read it: the reading of the last text it kept, each read
    /// in the state the one before left (0 as it begins), the state the next
    /// is read in, which decides that text's reading (`ids::form_reading`;
    /// `docs/research/loads-and-places.md`, "Decided: three keys"). Not a
    /// count: what was kept decides it.
    own_state: i64,
    /// How deep the module files built in being checked are, as the checker
    /// written in FX-26 counts them (`check-built-in!`): a switch a reading
    /// folds ([`Self::read_state`]).
    built_in_depth: u32,
    /// The loads whose hidden globals this session's program has made, by
    /// key (`syn::set_shared_made`): forms compiled one by one make none of
    /// them again. Forgotten as a whole program begins.
    shared_made: fixpt_hash::HashSet<String>,
    /// The module files built in given a `.fasl` this session, or tried
    /// (`cache_built_ins`).
    built_ins_cached: fixpt_hash::HashSet<String>,
    /// The file the forms run now are from, as a debugger's lines name it
    /// (`crate::sources`): set by a driver, as `fixpt run` does each file's.
    pub source_file: Option<crate::sources::File>,
    /// The form compiled next, as written, with where each datum went.
    /// Each module file loaded, as a source names it, made once.
    source_loaded: fixpt_hash::HashMap<FileId, crate::sources::File>,
    /// How a redefinition that would break definitions is decided: asked of
    /// the driver, or, with none, `Redefine::Break`.
    pub redefine: Option<fn(&Redefinition) -> Redefine>,
    /// What the next such redefinition does, said ahead of it (the REPL's
    /// `,redefine`), in place of asking.
    pub next_redefine: Option<Redefine>,
    /// The driver told as each form is checked, before it runs, and as each
    /// outcome is done ([`Told`]), so that it shows them as they happen.
    pub told: Option<Box<dyn FnMut(&Checker, Told<'_>)>>,
    /// How many outcomes `told` was told of.
    outcomes_told: usize,
    /// Under `Strategy::Cellular`: whether each form's [`Outcome::code`] is
    /// the words the compiler written in FX-26 made for it, those not shown
    /// for an earlier form, rather than its lowering to Scheme.
    pub show_words: bool,
    /// The words shown so far, each as its disassembly.
    words_shown: fixpt_hash::HashSet<String>,
    /// The initial environment as the FX-26 reader read it, for the checker
    /// written in FX-26: read once, as it takes the reader a while.
    standard26: Option<fixpt_scheme::Handle>,
    /// Under `Evaluate`, where the next form's positions begin: past every
    /// text the evaluator was given before (`eval_form`).
    eval_base: i64,
    /// What a REPL has read, every entry in order, and where each starts in
    /// it, with its name (`<fx26:3>`, or a file's, sent with `,at`): a span
    /// of what an entry read is a place in it, whichever entry it is
    /// (`read_entry`, `place`), as the evaluator's positions are past every
    /// text before (`eval_base`).
    session_text: String,
    entries: Vec<(usize, String)>,
    /// How many steps a form may take when run, or no limit: see
    /// [`set_step_limit`](Fx26Session::set_step_limit).
    step_limit: Option<u64>,
    /// The same for a form run early, as it is typed ([`speculate`]
    /// (Fx26Session::speculate)): small, so that a loop costs a keystroke
    /// nothing noticeable. No limit lets a loop being typed hang the editor.
    pub speculation_limit: Option<u64>,
    /// Whether a load reads a fresh `.fasl` beside its file
    /// (`docs/research/fasl.md`): under `Strategy::Cellular`, unless
    /// `FIXPT_NO_FASL` says not.
    pub fasls: bool,
    /// Whether a `.fasl` made keeps its procedures as cellular words alone
    /// (`compile-file --cellular`), which a loader compiles natively, rather
    /// than as the native code they are (`crate::fasl::image`).
    pub fasl_cellular: bool,
    /// The program's file the forms run now are, for its `.fasl` (set by a
    /// driver: `fixpt run`, `fixpt eval`, `,load`), which `run_forms` reads.
    pub program_file: Option<std::path::PathBuf>,
    /// While a program's file is compiled to a `.fasl` (`compile_file`):
    /// what each of its forms checked as, by its place among them; and its
    /// forms are checked and made globals but not run, but for the
    /// definitions of procedures, whose making does nothing else.
    program_record: Option<Vec<(usize, Top, String)>>,
    /// While so: the globals whose definitions ran, whose values are made,
    /// so that a definition that only reads them can run too.
    program_ran: fixpt_hash::HashSet<Sym>,
}

/// A program's `.fasl` read for its forms (`Fx26Session::program_fasl`):
/// each definition kept, by its form's place, with its value's; and its
/// image.
struct ProgramFasl {
    defs: fixpt_hash::HashMap<usize, Vec<(crate::fasl::Def, usize)>>,
    image: ProgramImage,
    /// Spliced: whether a form has run since the compiler written in FX-26
    /// was last asked whether the globals its code links to are still
    /// those (`compile-adopt-broken?`); and whether they are not, so that
    /// the forms after run from their source.
    unsure: std::cell::Cell<bool>,
    broken: std::cell::Cell<bool>,
    /// The file's own abbreviations to check as they are named, each with
    /// what it was (`program_fasl`).
    later: std::cell::RefCell<fixpt_hash::HashMap<String, String>>,
    /// The names of all it keeps, what each is printed with to compare.
    alias_names: Vec<Sym>,
    /// Its definitions' types as one rep (`Header::reps`), and, once
    /// imported at its first definition, each checker's types of it: the
    /// Rust checker's, and the one written in FX-26's, by id; none where
    /// the import could not be (`docs/research/heap-types.md`, step 5).
    reps: Option<Vec<u8>>,
    rep_aliases: Vec<(String, usize)>,
    alias_digests: fixpt_hash::HashMap<String, u64>,
    rust_rep: std::cell::RefCell<Option<Option<fixpt_reps::Rep>>>,
    /// Each abbreviation of `rep_aliases`, once looked at: its type here, if
    /// it means what it meant (its digest).
    alias_types: std::cell::RefCell<fixpt_hash::HashMap<String, Option<crate::ast::TyId>>>,
    fx_types: std::cell::RefCell<Option<Option<Vec<i64>>>>,
}

/// A program's `.fasl`'s image, as its definitions are given their values.
enum ProgramImage {
    /// Spliced into the session's heap (`TODO.md` §160 item 5), linked
    /// already (`Fx26Session::splice_program`): a vector of the values.
    Spliced(fixpt_scheme::Handle),
    /// Read into a heap of its own, each group of definitions copied in as
    /// it runs, linked to the globals made before it (`FIXPT_IMAGE_COPY`,
    /// or links not known ahead): its heap, its values, what stands in it
    /// for what it links to, and the closures that were native, of
    /// cellular words alone (`compile-file --cellular`), compiled natively
    /// where they are defined.
    Read {
        heap: fixpt_heap::Heap,
        values: Vec<fixpt_heap::Value>,
        links: fixpt_hash::HashMap<u64, crate::fasl::Link>,
        natives: Vec<fixpt_heap::Value>,
    },
}

/// The budget for one speculative run: enough for a REPL-sized
/// computation, small enough that a loop costs a keystroke nothing noticeable.
pub const SPECULATION_STEP_LIMIT: u64 = 200_000;

/// What running a form early came to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Speculation {
    /// It ran, to this value.
    Value(String),
    /// It ran, and failed — `(car nil)` is well typed.
    Failed(String),
    /// It does not check.
    Rejected(String),
    /// It was not run: its effect has this atom, which the licence does not
    /// cover.
    NotLicensed(String),
    /// A definition: running one early would define it.
    NotAnExpression,
}

/// A REPL entry that defines types naming types not defined yet: held as
/// it was read, and run with the entries that complete it.
#[derive(Debug, Clone)]
pub struct Pending {
    pub forms: Vec<Form>,
    /// What it defines: types, and values (a datatype's constructors).
    pub defines: Vec<String>,
}

/// What entering a REPL entry does, given the entries pending.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Consider {
    /// It runs as any entry does.
    Run,
    /// It completes the pending entries: they and it run together.
    Completes(Vec<String>),
    /// It waits too: these types are not defined yet.
    Pends(Vec<String>),
}

/// Check and lower one top-level form, keeping what it defines, alone: not
/// under redefinition (`compile_form_defining` is).
pub fn compile_form(checker: &mut Checker, globals: &mut Globals, form: &Form) -> R<(Top, Code)> {
    let before = std::mem::take(&mut checker.hoisted);
    let top = checker.top(form);
    // The hidden globals of the files it loads first, defined before it.
    let hoisted = std::mem::replace(&mut checker.hoisted, before);
    let top = top?;
    let mut code = Code::default();
    for (t, _) in &hoisted {
        code.extend(lower_top(checker, globals, t));
    }
    code.extend(lower_top(checker, globals, &top));
    Ok((top, code))
}

/// Check and lower one top-level form, under redefinition
/// (`Checker::top_defining`): the Scheme for everything it makes run, in
/// order, and what it broke.
pub fn compile_form_defining(checker: &mut Checker, globals: &mut Globals, form: &Form) -> R<(crate::top::Defining, Vec<Code>)> {
    let done = checker.top_defining(form)?;
    let code = done.hoisted.iter().chain(&done.run).map(|(top, _)| lower_top(checker, globals, top)).collect();
    Ok((done, code))
}

/// A checked top-level form, lowered: a definition that assigns keeps the
/// global its name has (`Globals::keep_next`).
pub fn lower_top(checker: &Checker, globals: &mut Globals, top: &Top) -> Code {
    // Its phase (`TODO.md` §252).
    let _phase = fixpt_memmgmt::phases::enter("rust-compile");
    match top {
        Top::Define { name, assigns: true, .. } => globals.keep_next(*name),
        Top::DefineRec { bindings, assigns: true } => bindings.iter().for_each(|(n, _, _)| globals.keep_next(*n)),
        _ => {}
    }
    match top {
        Top::DefineType { .. } | Top::DefineTypeFamily { .. } | Top::DefineGenerative { .. } | Top::DefineDatatypes { .. } | Top::DefineEffect { .. } | Top::DefineConvention { .. } => {
            Code::default()
        }
        Top::Define { name, exp, recursive, .. } => {
            // A recursive definition refers to itself; a plain one to
            // whatever the name meant before it.
            let (global, body) = if *recursive {
                let g = globals.define(checker, *name);
                (g, lower(checker, globals, *exp))
            } else {
                let body = lower(checker, globals, *exp);
                (globals.define(checker, *name), body)
            };
            Sx::call("define", [Sx::sym(global), body]).into()
        }
        Top::DefineRec { bindings, .. } => {
            // Every name first: each lambda refers to the group's globals.
            let names: Vec<String> = bindings.iter().map(|(n, _, _)| globals.define(checker, *n)).collect();
            let defs: Vec<Sx> =
                bindings.iter().zip(&names).map(|((_, _, e), g)| Sx::call("define", [Sx::sym(g.as_str()), lower(checker, globals, *e)])).collect();
            Sx::call("begin", defs).into()
        }
        Top::Exp(k) => lower(checker, globals, k.exp).into(),
    }
}

/// A whole program, checked and lowered but not run: the checker that
/// checked it, and the Scheme for each form, in order.
pub struct Compiled {
    pub checker: Checker,
    pub code: Vec<Code>,
}

/// Check and lower the program `text`, whose definitions may come in any
/// order.
pub fn compile_program(text: &str) -> R<Compiled> {
    compile_program_as(text, "fx:")
}

/// The same, with every global the program defines named `<prefix><name>`,
/// so that it can share a Scheme session with another FX-26 program.
pub fn compile_program_as(text: &str, prefix: &str) -> R<Compiled> {
    let mut checker = Checker::new();
    let mut globals = Globals::with_prefix(prefix);
    let forms = checker.read_in(FileId(0), text)?;
    let done = checker.declare_ahead(&forms)?;
    let mut code = Vec::new();
    for (f, done) in forms.iter().zip(done) {
        if !done {
            let (_, cs) = compile_form_defining(&mut checker, &mut globals, f)?;
            code.extend(cs.into_iter().filter(|c| !c.is_empty()));
        }
    }
    Ok(Compiled { checker, code })
}

/// The global prefix the eager reader is loaded under when it shares a
/// Scheme session with other code, so that a user's `(define need …)` —
/// `fx:need` — cannot replace the reader's `need`.
pub const READER_PREFIX: &str = "fx26-reader:";

/// Check the eager reader written in FX-26, check its licence, and only
/// then load it into `scheme`, under [`READER_PREFIX`]. It runs on every
/// keystroke, so nothing of it may run before the licence says it can.
pub fn load_eager_reader(scheme: &mut Session) -> Result<(), String> {
    load_lowered(scheme, &crate::front_end())
}

/// The reader and parser alone (the front end's first files, which need
/// none after them), lowered and loaded: all a session whose checker and
/// compilers run as register code runs lowered, and all an eager reader
/// needs. A tenth of the front end, and of its loading, which is most of a
/// session's start (3.6 s for the whole, lowered, on x86_64).
pub fn load_reader_alone(scheme: &mut Session) -> Result<(), String> {
    load_lowered(scheme, &reader_text())
}

/// The reader and parser's text: the front end's files to `reader.fx`,
/// the eager reader's among them, and `reader-alone.fx`.
fn reader_text() -> String {
    let parser = crate::FRONT_END_FILES.iter().position(|(n, _)| *n == "reader.fx").expect("listed");
    let mut texts: Vec<&str> = crate::FRONT_END_FILES[..=parser].iter().map(|(_, t)| *t).collect();
    // Its parser and entry points, which the conductor has otherwise.
    texts.push(crate::READER_ALONE);
    texts.join("\n")
}

/// The eager reader's licence (`Checker::reader_licence`), checked of the
/// reader's text without lowering it, as the REPL runs the reader compiled
/// with the rest of the front end (`crate::eager`): it runs on every
/// keystroke, so nothing of it may run before the licence says it can.
/// Once a build: a mark kept in the cache directory once it holds (none
/// with `FIXPT_NO_CACHE`, when it is checked each time).
pub fn reader_licensed() -> Result<(), String> {
    crate::heap_syn::own_texts(reader_licensed_own)
}

/// [`reader_licensed`], its texts the front end's own (`heap_syn::own_texts`).
fn reader_licensed_own() -> Result<(), String> {
    use std::hash::{Hash, Hasher};
    let text = reader_text();
    let mark = (std::env::var_os("FIXPT_NO_CACHE").is_none())
        .then(crate::fasl::cache_dir)
        .flatten()
        .map(|dir| {
            let mut key = std::collections::hash_map::DefaultHasher::new();
            (env!("FIXPT_BUILD_HASH"), &text).hash(&mut key);
            dir.join(format!("reader-licensed-{:016x}", key.finish()))
        });
    if mark.as_ref().is_some_and(|m| m.exists()) {
        return Ok(());
    }
    let mut c = Checker::new();
    let at = |e: FxError| format!("the reader, {}: {}", crate::front_end_location(e.span.start as usize), e.message);
    let forms = c.read_in(FileId(0), &text).map_err(at)?;
    let done = c.declare_ahead(&forms).map_err(at)?;
    for (f, done) in forms.iter().zip(done) {
        if !done {
            c.top_all(f).map_err(at)?;
        }
    }
    c.reader_licence()?;
    if let Some(m) = mark
        && m.parent().is_some_and(|d| std::fs::create_dir_all(d).is_ok())
    {
        let tmp = m.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, b"licensed").is_ok() && std::fs::rename(&tmp, &m).is_ok() {
            note_made(&m);
        }
    }
    Ok(())
}

/// Each of `entries`, called by `{prefix}{name}` from Scheme, run as the
/// register code in global `{native}{name}`. In one text: each text run
/// analyses all the session's Scheme again, some 50 ms, so one for each
/// would cost a second and a half.
fn entry_defines(entries: &[&str], native: &str, prefix: &str) -> String {
    entries.iter().map(|name| format!("(define ({prefix}{name} . args) (%run-front-end {native}{name} args))\n")).collect()
}

/// `text`, the front end or its first files, checked, licensed as the
/// reader, lowered and loaded: the lowering kept in the cache once its
/// licence is checked, and read from there by the next process of this
/// build, which neither checks nor lowers it again (`TODO.md` §237).
fn load_lowered(scheme: &mut Session, text: &str) -> Result<(), String> {
    crate::heap_syn::own_texts(|| load_lowered_own(scheme, text))
}

/// [`load_lowered`], its texts the front end's own (`heap_syn::own_texts`).
fn load_lowered_own(scheme: &mut Session, text: &str) -> Result<(), String> {
    let cache = lowered_cache(text);
    let cached = cache.as_ref().and_then(|(path, key)| read_lowered(path, *key));
    let code = match cached {
        Some(code) => code,
        None => {
            // An error in the front end says where in its files.
            let mut compiled = compile_program_as(text, READER_PREFIX)
                .map_err(|e| format!("the front end, {}: {}", crate::front_end_location(e.span.start as usize), e.message))?;
            compiled.checker.reader_licence()?;
            let code = compiled.all_code();
            if let Some((path, key)) = &cache {
                let mut bytes = key.to_le_bytes().to_vec();
                bytes.extend(code.encode());
                write_cache(path, &bytes);
            }
            code
        }
    };
    // The front end is the session's own, licensed code: loading it is not
    // the program's work, and counts against no step limit (as reading
    // with it does not, `read_with_own_reader`).
    let limit = scheme.engine.step_limit();
    scheme.engine.set_step_limit(None);
    let r = load_code(scheme, &code);
    scheme.engine.set_step_limit(limit);
    r
}

/// Where the lowering of `text` as the reader is cached, if anywhere, and
/// the key its file starts with: as the front end's register code is
/// (`front_end_cache`), a file for each build and text, the key a hash of
/// the text, the prefix and the build. `FIXPT_NO_CACHE` turns it off.
fn lowered_cache(text: &str) -> Option<(std::path::PathBuf, u64)> {
    use std::hash::{Hash, Hasher};
    if std::env::var_os("FIXPT_NO_CACHE").is_some() {
        return None;
    }
    let build = env!("FIXPT_BUILD_HASH");
    let mut key = std::collections::hash_map::DefaultHasher::new();
    (text, READER_PREFIX, build).hash(&mut key);
    let key = key.finish();
    let dir = crate::fasl::cache_dir()?;
    Some((dir.join(format!("front-end-{build}-reader-{key:016x}.code")), key))
}

/// The lowering kept at `path`, if its file starts with `key` and the rest
/// is all of one.
fn read_lowered(path: &std::path::Path, key: u64) -> Option<Code> {
    let bytes = std::fs::read(path).ok()?;
    let (head, rest) = bytes.split_at_checked(8)?;
    if u64::from_le_bytes(head.try_into().ok()?) != key {
        return None;
    }
    Code::decode(rest)
}

/// A failure of the lowered Scheme, said as the other machines say it
/// (`DONE.md` §85): its message alone (`Session::bare_failures`), and a
/// A digest as a global's stamp: a fixnum, not negative, of 60 bits.
fn stamp_fixnum(digest: u64) -> i64 {
    (digest >> 4) as i64
}

/// A stamp of this process's own, for a definition whose value its form
/// does not decide (`definition_stamps`): no other session's code expects
/// it.
fn process_stamp() -> i64 {
    use std::hash::{BuildHasher, Hasher};
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    // Seeded on purpose: a stamp no other process makes (`fixpt-hash`).
    thread_local! { static SEED: std::collections::hash_map::RandomState = std::collections::hash_map::RandomState::new(); }
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    SEED.with(|s| {
        let mut h = s.build_hasher();
        h.write_u64(n);
        stamp_fixnum(h.finish())
    })
}

/// `car` or `cdr` of a non-pair, the one Scheme type check an FX-26
/// program can fail, in their words.
fn lowered_failure(m: String) -> String {
    if m == "expected a pair" { "car or cdr of a non-pair".into() } else { m }
}

/// Where the front end's register code is cached, if anywhere (native, the
/// front end after its first run: `save_native_front_end`), and the key
/// its file must start with: a heap image in the user's cache directory, one
/// file for each build of the sources (`FIXPT_BUILD_HASH`, `build.rs`),
/// shared by every executable built from them, and the key a hash of the
/// front end's text and of the build, so that a rebuilt compiler never
/// reads what an older one made. (Each executable had a cache of its own
/// before, which each test binary made at its first run: `TODO.md` §167.)
/// `FIXPT_NO_CACHE` turns it off.
fn front_end_cache(text: &str, native: bool) -> Option<(std::path::PathBuf, u64)> {
    use std::hash::{Hash, Hasher};
    if std::env::var_os("FIXPT_NO_CACHE").is_some() {
        return None;
    }
    // By the sources and the build (`build.rs`), not the executable: every
    // one built from them shares the cache, the CLI and each test binary.
    let build = env!("FIXPT_BUILD_HASH");
    let mut key = std::collections::hash_map::DefaultHasher::new();
    (text, build).hash(&mut key);
    let dir = crate::fasl::cache_dir()?;
    let kind = if native { "native" } else { "cellular" };
    Some((dir.join(format!("front-end-{build}-{kind}.img")), key.finish()))
}

/// This build's hash (`FIXPT_BUILD_HASH`, `build.rs`), which names its
/// front end's caches (`front-end-BUILD-…`): the same for a debug and a
/// release build of the same sources.
pub fn build_hash() -> &'static str {
    env!("FIXPT_BUILD_HASH")
}

/// Which profile made the cache at `path`, just written: `PATH.made-by`,
/// `debug` or `release`. A debug and a release build share their caches
/// (`TODO.md` §265), so that a test of one can compare its own with what
/// the other made (`fixpt-cli`'s `tests/shared_caches.rs`). Any failure
/// only means no note, and so no comparison of that file.
pub(crate) fn note_made(path: &std::path::Path) {
    let profile = if cfg!(debug_assertions) { "debug" } else { "release" };
    let mut note = path.as_os_str().to_owned();
    note.push(".made-by");
    let _ = std::fs::write(note, profile);
}

/// The front end's compiled word `w`, copied out of `heap` into a heap of
/// its own and written to `path` as an image after `key`: by a temporary
/// file renamed, so that a reader never sees half of one; then the caches
/// no longer wanted are removed (`sweep_cache`). Any failure only means no
/// cache.
fn save_front_end(heap: &fixpt_heap::Heap, w: fixpt_heap::Value, path: &std::path::Path, key: u64) {
    let mut alone = fixpt_heap::Heap::new();
    // Its words, not the code a machine compiled of them (`TODO.md` §210).
    let (copy, _) = alone.copy_graph_with(heap, w, |_| false, &heap.word_codes_let_go(&[w]));
    alone.push_root(copy);
    save_image(&alone, path, key);
}

/// The front end in the native convention after its first run (`TODO.md`
/// §126): what it gave (`pieces`, its entry points, native closures) and
/// all they reach, copied out of `heap` and written to `path` as an image
/// after `key`, as [`save_front_end`] writes its word. Its native code is
/// kept too, as ordinary bloblets, named in a list: the image's root is
/// `(pieces codes adapter)`, `adapter` the heap's native adapter's code if
/// they reach it (shared, not copied, when read back). The call-outs the
/// code makes are in its fields, each the call-out itself, encoded, the
/// same in every machine.
fn save_native_front_end(heap: &fixpt_heap::Heap, pieces: fixpt_heap::Value, standard: fixpt_heap::Value, path: &std::path::Path, key: u64) {
    let mut bytes = key.to_le_bytes().to_vec();
    bytes.resize(CACHE_IMAGE_AT, 0);
    let none = fixpt_heap::Value::FALSE;
    bytes.extend(native_image(heap, pieces, standard, none, crate::phase1::saving(heap), none));
    write_cache(path, &bytes);
}

/// The image of what [`save_native_front_end`] keeps: `pieces` and their
/// native code, the adapter, `standard`, `start` (a dump's, `dump_image`,
/// or `#f`), `ready` (a phase-1 namespace made ahead, `(front-end .
/// mode)`, `phase1::READY`, or `#f`), and `declared` (a dump's runtime's
/// table of syscalls declared, `fixpt_runtime::syscall::declared_table`,
/// or `#f`), copied out of `heap` into a heap of their own: its root
/// `(pieces codes adapter standard start ready declared)`.
fn native_image(heap: &fixpt_heap::Heap, pieces: fixpt_heap::Value, standard: fixpt_heap::Value, start: fixpt_heap::Value, ready: fixpt_heap::Value, declared: fixpt_heap::Value) -> Vec<u8> {
    use fixpt_heap::Value;
    let mut alone = fixpt_heap::Heap::new();
    // The shared stub first, where a session's heap has it when the image
    // is read, so that the image can go where it was made (`TODO.md` §160).
    alone.foreign_stub();
    // Its native code, and its words, but not the code a cellular machine
    // compiled of them (`TODO.md` §210): it is not what runs.
    let let_go = heap.word_codes_let_go(&[pieces, start, standard, ready]);
    let (copy, mut made) = alone.copy_graph_with(heap, pieces, |_| false, &let_go);
    // The start, with the pieces' objects it shares, which `made` maps.
    let start = if start == Value::FALSE {
        start
    } else {
        let (s, more) = alone.copy_graph_with(heap, start, |_| false, &made.clone());
        made.extend(more);
        s
    };
    // The namespace made ahead, likewise: the front end it is made of is
    // the pieces'.
    let ready = if ready == Value::FALSE {
        ready
    } else {
        let mut given = made.clone();
        given.extend(let_go.iter().map(|(k, v)| (*k, *v)));
        let (r, more) = alone.copy_graph_with(heap, ready, |_| false, &given);
        made.extend(more);
        r
    };
    let adapter = heap.adapter_code().filter(|a| made.contains_key(&a.raw()));
    // In the order of their copies, which the graph alone decides: `made`
    // is keyed by where each was in `heap`, which what the process did
    // before decides, and a cache must be the same whatever made it.
    let mut native: Vec<Value> = made
        .iter()
        .filter(|&(&k, _)| {
            let v = Value::from_raw(k);
            heap.code_part(v) == Some(fixpt_heap::CodePart::Native) && Some(v) != adapter && !let_go.contains_key(&k)
        })
        .map(|(_, &c)| c)
        .collect();
    native.sort_by_key(|c| std::cmp::Reverse(c.raw()));
    let mut codes = Value::NULL;
    for c in native {
        codes = alone.cons(c, codes);
    }
    let adapter = adapter.map_or(Value::FALSE, |a| made[&a.raw()]);
    // The standard environment as the reader written in FX-26 reads it
    // (`standard26`): the same at every start, read once (`TODO.md` §177).
    let (standard, _) = alone.copy_graph_with(heap, standard, |_| false, &let_go);
    // Strings in lists, sharing nothing.
    let declared = if declared == Value::FALSE { declared } else { alone.copy_graph_from(heap, declared) };
    let rest = alone.cons(declared, Value::NULL);
    let rest = alone.cons(ready, rest);
    let rest = alone.cons(start, rest);
    let rest = alone.cons(standard, rest);
    let rest = alone.cons(adapter, rest);
    let rest = alone.cons(codes, rest);
    let root = alone.cons(copy, rest);
    alone.push_root(root);
    fixpt_heap::image::dump_static(&alone)
}

/// What [`save_native_front_end`] kept, copied into `heap`, its code made
/// code again: the pieces; none if the image is not one, when the front
/// end is compiled and run as ever.
fn load_native_front_end(k: &NativeKeeping, heap: &mut fixpt_heap::Heap, file: &fixpt_heap::Mapped) -> Option<fixpt_heap::Value> {
    load_native_front_end_keeping(k, heap, file).map(|(pieces, _)| pieces)
}

/// The same, and what the image keeps after the standard environment (a
/// dump's start, `dump_image`), or `#f`; spliced, not copied.
fn load_native_front_end_keeping(k: &NativeKeeping, heap: &mut fixpt_heap::Heap, file: &fixpt_heap::Mapped) -> Option<(fixpt_heap::Value, fixpt_heap::Value)> {
    // Its phase (`TODO.md` §252).
    let _phase = fixpt_memmgmt::phases::enter("load:front-end");
    let bytes = file.get(CACHE_IMAGE_AT..)?;
    use fixpt_heap::Value;
    let img = fixpt_heap::image::parts(bytes, false).ok()?;
    let root = *img.roots.first()?;
    if !root.is_pair() || !img.cdr(root).is_pair() || !img.cdr(img.cdr(root)).is_pair() {
        return None;
    }
    let adapter = img.car(img.cdr(img.cdr(root)));
    // Spliced in, unless `FIXPT_IMAGE_COPY` asks for the copy of a graph
    // that the splice replaced (`TODO.md` §160): for debugging.
    // The standard environment read, kept with it, if it is (an older
    // cache has none).
    let standard_of = |h: &fixpt_heap::Heap, root: Value| {
        let rest = h.cdr(h.cdr(h.cdr(root)));
        if rest.is_pair() { h.car(rest) } else { Value::FALSE }
    };
    let mut kept = Value::FALSE;
    let (pieces, standard, made_code) = if std::env::var_os("FIXPT_IMAGE_COPY").is_some() {
        let from = fixpt_heap::image::load_trusted(bytes).ok()?;
        let root = *from.roots_slice().first()?;
        let code: fixpt_hash::HashSet<u64> = list(&from, from.car(from.cdr(root))).iter().map(|c| c.raw()).collect();
        let mut given = fixpt_hash::HashMap::default();
        if adapter != Value::FALSE {
            given.insert(from.car(from.cdr(from.cdr(root))).raw(), (k.adapter_code)(heap).ok()?);
        }
        let (copy, made) = heap.copy_graph_with(&from, from.car(root), |v| code.contains(&v.raw()), &given);
        let standard = standard_of(&from, root);
        let standard = if standard == Value::FALSE { standard } else { heap.copy_graph_from(&from, standard) };
        (copy, standard, code.iter().filter_map(|k| made.get(k).copied()).collect())
    } else {
        // This heap's adapter stands for the image's; if it has none yet,
        // the image's is its own, so that the image goes where it was made.
        let mine = heap.adapter_code().filter(|_| adapter != Value::FALSE);
        let given: Vec<(Value, Value)> = mine.map(|m| (adapter, m)).into_iter().collect();
        // A cache of this executable's that cannot be put in is said: the
        // front end is then made again at every run, as fast as from no
        // cache at all, and nothing else would show it.
        // Its static area mapped from the file where the splice is in place
        // (`TODO.md` §160 item 4), unless `FIXPT_IMAGE_NO_MAP` asks for it
        // copied.
        let map = std::env::var_os("FIXPT_IMAGE_NO_MAP").is_none().then_some(file);
        // Its code copied, not mapped, where `perf` is to name it by the
        // perf map (`FIXPT_PERF_MAP`): it names none of a file's
        // (`TODO.md` §179).
        let map_code = std::env::var_os("FIXPT_PERF_MAP").is_none();
        let spliced = heap.splice_image_from(&img, &given, map, map_code).inspect_err(|e| eprintln!("fixpt: the front end's cache could not be read ({e}); it is made again"));
        let root = *spliced.ok()?.first()?;
        let theirs = heap.car(heap.cdr(heap.cdr(root)));
        if mine.is_none() && theirs != Value::FALSE {
            heap.set_adapter_code(theirs);
        }
        // What follows the standard environment: a dump's start, `#f` if
        // none; then a phase-1 namespace made ahead, the runtime's
        // (`phase1::READY`), `#f` if none; then a dump's table of syscalls
        // declared, the runtime's, `#f` if none.
        let rest = heap.cdr(heap.cdr(heap.cdr(root)));
        if rest.is_pair() && heap.cdr(rest).is_pair() {
            kept = heap.car(heap.cdr(rest));
            let after = heap.cdr(heap.cdr(rest));
            let ready = if after.is_pair() { heap.car(after) } else { Value::FALSE };
            crate::phase1::ready(heap, ready);
            let after = if after.is_pair() { heap.cdr(after) } else { Value::NULL };
            let declared = if after.is_pair() { heap.car(after) } else { Value::FALSE };
            fixpt_runtime::syscall::restore_declared(heap, declared);
        }
        (heap.car(root), standard_of(heap, root), list(heap, heap.car(heap.cdr(root))))
    };
    (k.note_code)(heap, &made_code);
    let pieces = heap.cons(pieces, standard);
    Some((pieces, kept))
}

// ------------------------------------------------------------ heap dumps

/// A program's heap dumped (`TODO.md` §189): the front end as the program's
/// load left it, its checker's and compiler's state holding the program, and
/// a procedure to start it (`fixpt dump`, `fixpt resume`). Written as the
/// front end's cache is (`save_native_front_end`), its root the same and
/// the start after the standard environment; its first page `DUMP_MAGIC`,
/// the cache's key, the dump's key (the machine and the program's sources),
/// and the sources' paths, a line each.
const DUMP_MAGIC: &[u8; 8] = b"fx26dump";
const DUMP_KEY_AT: usize = 16;
const DUMP_SOURCES_AT: usize = 32;

/// The key of the front end's cache for this build, whatever the cache's
/// directory or `FIXPT_NO_CACHE`: what a dump made by this build is read by.
fn front_end_key() -> u64 {
    use std::hash::{Hash, Hasher};
    let text = register_text(&crate::front_end(), &Fx26Session::FRONT_ENTRIES);
    let mut key = std::collections::hash_map::DefaultHasher::new();
    (&text, env!("FIXPT_BUILD_HASH")).hash(&mut key);
    key.finish()
}

/// The key of a dump made on `machine` of a program whose load read
/// `files`: each file's path, and the digest of what was in it
/// ([`crate::reads::digest`]), none if there was nothing to read.
pub fn dump_key(machine: &str, files: &[(String, Option<u64>)]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut key = std::collections::hash_map::DefaultHasher::new();
    machine.hash(&mut key);
    files.hash(&mut key);
    key.finish()
}

/// Each of `paths` as a dump keys it ([`dump_key`]): what is in it now.
pub fn dump_files_now(paths: &[String]) -> Vec<(String, Option<u64>)> {
    paths.iter().map(|p| (p.clone(), std::fs::read(p).ok().map(|b| crate::reads::digest(&b)))).collect()
}

/// What a dump of the program in `sources` (each file's path and text) is
/// keyed by: those files, then every other its load read, by
/// [`crate::reads`]'s log (`load-input`, `load-module`, `include`, a
/// `.fasl`), each once.
fn dump_files(sources: &[(String, String)]) -> Vec<(String, Option<u64>)> {
    let given = sources.iter().map(|(p, t)| (p.clone(), Some(crate::reads::digest(t.as_bytes()))));
    let read = crate::reads::logged().into_iter().map(|(p, d)| (p.display().to_string(), d));
    let mut files: Vec<(String, Option<u64>)> = Vec::new();
    for f in given.chain(read) {
        if !files.contains(&f) {
            files.push(f);
        }
    }
    files
}

/// What a dump says of itself, if `bytes` is one this build can read: its
/// key, and its sources' paths (`dump_key`).
pub fn dump_header(bytes: &[u8]) -> Result<(u64, Vec<String>), String> {
    let word = |at: usize| bytes.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes")));
    if bytes.get(..8) != Some(&DUMP_MAGIC[..]) {
        return Err("it is not a dump".into());
    }
    if word(8) != Some(front_end_key()) {
        return Err("it was dumped by another build of fixpt: dump it again".into());
    }
    let key = word(DUMP_KEY_AT).ok_or("it is not a dump")?;
    let n = word(DUMP_KEY_AT + 8).ok_or("it is not a dump")? as usize;
    let text = bytes.get(DUMP_SOURCES_AT..DUMP_SOURCES_AT + n).and_then(|b| std::str::from_utf8(b).ok()).ok_or("it is not a dump")?;
    Ok((key, text.lines().map(str::to_string).collect()))
}

thread_local! {
    /// The dump a session about to be made starts from (`resume_from`), in
    /// place of the front end's cache.
    static RESUMED: std::cell::RefCell<Option<std::path::PathBuf>> = const { std::cell::RefCell::new(None) };
}

/// The global a resumed session's start is in.
const DUMP_START: &str = "fx26-dump:start";

/// The next session made starts from the dump at `path` (`fixpt resume`):
/// its front end, and the program in it, read from there.
pub fn resume_from(path: &std::path::Path) {
    RESUMED.with(|r| *r.borrow_mut() = Some(path.to_path_buf()));
}

thread_local! {
    /// What a dump the program makes of itself is keyed by
    /// ([`Fx26Session::dump_sources`]): the machine, and the sources.
    static DUMP_SOURCES: std::cell::RefCell<Option<(String, Vec<(String, String)>)>> = const { std::cell::RefCell::new(None) };
}

/// A dump of `heap`: the front end as the `fx26-native:` globals hold it,
/// `standard`, and `start`, what a resumed session calls (a procedure, or
/// the name of a global); its header keyed by `machine` and `sources`.
fn dump_bytes(heap: &mut fixpt_heap::Heap, standard: fixpt_heap::Value, start: fixpt_heap::Value, machine: &str, sources: &[(String, String)]) -> Result<Vec<u8>, String> {
    let mut header = DUMP_MAGIC.to_vec();
    header.extend(front_end_key().to_le_bytes());
    let files = dump_files(sources);
    header.extend(dump_key(machine, &files).to_le_bytes());
    let paths: String = files.iter().map(|(p, _)| format!("{p}\n")).collect();
    header.extend((paths.len() as u64).to_le_bytes());
    header.extend(paths.as_bytes());
    if header.len() > CACHE_IMAGE_AT {
        return Err("its sources' paths are too long to keep".into());
    }
    header.resize(CACHE_IMAGE_AT, 0);
    // Kept where a collection updates them while the pieces are made.
    let base = heap.push_root(standard);
    heap.push_root(start);
    let mut entries = Vec::new();
    for n in Fx26Session::FRONT_ENTRIES {
        let sym = heap.intern(&format!("fx26-native:{n}"));
        let v = heap.global_of(sym);
        if v.is_unbound() {
            heap.pop_roots_to(base);
            return Err("the front end is not loaded".into());
        }
        entries.push(v);
    }
    let pieces = heap.make_frozen(fixpt_heap::layout::kind("product"), &entries);
    let (standard, start) = (heap.root_at(base), heap.root_at(base + 1));
    heap.pop_roots_to(base);
    let declared = fixpt_runtime::syscall::declared_table(heap);
    header.extend(native_image(heap, pieces, standard, start, fixpt_heap::Value::FALSE, declared));
    Ok(header)
}

/// `bytes` written to `path`: by a temporary file renamed, so that a
/// reader never sees half of one.
fn write_dump(path: &std::path::Path, bytes: &[u8]) -> Result<(), String> {
    let tmp = path.with_extension(format!("tmp{}", std::process::id()));
    std::fs::write(&tmp, bytes).map_err(|e| format!("cannot write {}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, path).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// `dump-heap!` (`%fx26-dump-heap`), installed where the front end is
/// native code (`stage_settings`): the heap dumped to `path`, its start
/// `start`, keyed as the session said (`dump_sources`).
fn dump_heap(rt: &mut fixpt_runtime::Runtime, path: &str, start: fixpt_heap::Value) -> Result<(), String> {
    let standard = crate::stage::standard(rt).ok_or("the front end is not loaded")?;
    let (machine, sources) = DUMP_SOURCES
        .with(|d| d.borrow().clone())
        .ok_or("only a program run from its files (`fixpt run`) can dump its heap")?;
    let bytes = dump_bytes(&mut rt.heap, standard, start, &machine, &sources)?;
    write_dump(std::path::Path::new(path), &bytes)
}

/// The elements of list `l` of `heap`'s.
fn list(heap: &fixpt_heap::Heap, mut l: fixpt_heap::Value) -> Vec<fixpt_heap::Value> {
    let mut out = Vec::new();
    while l.is_pair() {
        out.push(heap.car(l));
        l = heap.cdr(l);
    }
    out
}

/// Where in the front end's cache file its image starts: the page after its
/// key.
const CACHE_IMAGE_AT: usize = fixpt_heap::image::PAGE;

/// The text a program's register code is made of: `text`, then a product of
/// its `entries`, what the cache of it is keyed by (`front_end_cache`).
fn register_text(text: &str, entries: &[&str]) -> String {
    let fields: Vec<String> = entries.iter().enumerate().map(|(i, n)| format!("({} {n})", i + 1)).collect();
    format!("{text}\n(product {})\n", fields.join(" "))
}

/// `heap`, all of it, written to `path` as an image after `key`.
fn save_image(alone: &fixpt_heap::Heap, path: &std::path::Path, key: u64) {
    // The key, then the image on the file's next page (`CACHE_IMAGE_AT`),
    // so that it may be mapped from the file (`TODO.md` §165); its words the
    // static area's, so that where it is read nothing of it is copied by a
    // collection (`TODO.md` §161).
    let mut bytes = key.to_le_bytes().to_vec();
    bytes.resize(CACHE_IMAGE_AT, 0);
    bytes.extend(fixpt_heap::image::dump_static(alone));
    write_cache(path, &bytes);
}

/// `bytes` written to `path`, in the cache's directory: by a temporary file
/// renamed, so that a reader never sees half of one; then the caches no
/// longer wanted removed (`sweep_cache`). Any failure only means no cache.
fn write_cache(path: &std::path::Path, bytes: &[u8]) {
    let Some(dir) = path.parent() else { return };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let tmp = path.with_extension(format!("tmp{}", std::process::id()));
    if std::fs::write(&tmp, bytes).is_ok() {
        match std::fs::rename(&tmp, path) {
            Ok(()) => note_made(path),
            Err(_) => {
                let _ = std::fs::remove_file(&tmp);
            }
        }
    }
    sweep_cache(dir);
}

/// How long a cache unused is kept (`sweep_cache`): a day. Each build of the
/// sources has caches of its own (`FIXPT_BUILD_HASH`), 20 MB each, so an
/// edit makes new ones and leaves the old to no one; a day keeps those of
/// another branch or profile still in use.
const CACHE_LIFE: std::time::Duration = std::time::Duration::from_secs(24 * 3600);
/// And besides this build's, the front-end caches of at most this many
/// other builds, the most recently used: the other profile's, a second
/// tree's.
const CACHE_BUILDS: usize = 4;

/// The caches in `dir` let go: front-end caches and the `.fasl`s of the
/// module files built in (`fasl::path_for_load`, made again by the next run
/// that wants them) unused for `CACHE_LIFE`, and the front-end caches of
/// builds past the `CACHE_BUILDS` most recent other than this one. Done by
/// whatever writes a front-end cache (a process of the CLI, a test's
/// session, `fixpt prewarm`): that is when a build is new. Used is read or
/// written, by the file's times (access times may lag by a day where the
/// file system keeps them `relatime`, so a cache in use may look unused
/// for hours: hence never this build's). A file being written (`.tmpPID`,
/// `write_cache`) is no cache: not counted, and let go only once a day old,
/// its writer gone.
fn sweep_cache(dir: &std::path::Path) {
    let this = env!("FIXPT_BUILD_HASH");
    let mut builds: fixpt_hash::HashMap<String, (Option<std::time::SystemTime>, Vec<std::path::PathBuf>)> =
        fixpt_hash::HashMap::default();
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let Ok(m) = e.metadata() else { continue };
        let used = [m.accessed().ok(), m.modified().ok()].into_iter().flatten().max();
        let old = used.and_then(|t| t.elapsed().ok()).is_some_and(|a| a > CACHE_LIFE);
        let name = e.file_name().to_string_lossy().into_owned();
        if let Some(rest) = name.strip_prefix("front-end-") {
            let finished = name.ends_with(".img") || name.ends_with(".code");
            // `front-end-{build}-…`; a name of another form, its own.
            let build = rest.split_once('-').map_or(rest, |(b, _)| b);
            if old {
                let _ = std::fs::remove_file(e.path());
            } else if finished && build != this {
                let b = builds.entry(build.to_string()).or_default();
                b.0 = b.0.max(used);
                b.1.push(e.path());
            }
        } else if old && name.starts_with("built-in-") {
            let _ = std::fs::remove_dir_all(e.path());
        }
    }
    let mut builds: Vec<_> = builds.into_values().collect();
    builds.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, paths) in builds.into_iter().skip(CACHE_BUILDS) {
        for p in paths {
            let _ = std::fs::remove_file(p);
        }
    }
}

/// Each entry point in the product `pieces` (its field `i + 1` the `i`th
/// entry) in a global of its own, `{native}{name}`.
fn set_entries(heap: &mut fixpt_heap::Heap, pieces: fixpt_heap::Value, entries: &[&str], native: &str) {
    for (i, name) in entries.iter().enumerate() {
        let piece = heap.product_field(pieces, i + 1);
        let sym = heap.intern(&format!("{native}{name}"));
        let slot = heap.symbol_ref(sym);
        heap.set_global_at(&slot, piece);
    }
}

/// The global prefix the bootstrap program is loaded under.
pub const BOOTSTRAP_PREFIX: &str = "fx26-boot:";

/// The bootstrap program ([`crate::bootstrap_program`]: the front end and
/// its driver) lowered to Scheme and loaded into `scheme` under
/// [`BOOTSTRAP_PREFIX`], so that each piece can be run and timed lowered,
/// as the compiled ones are.
pub fn load_bootstrap_program(scheme: &mut Session) -> Result<(), String> {
    let compiled = crate::heap_syn::own_texts(|| compile_program_as(&crate::bootstrap_program(), BOOTSTRAP_PREFIX)).map_err(|e| e.to_string())?;
    compiled.load_into(scheme)
}

impl Compiled {
    /// Load into `scheme`: the FX-26 runtime, then the program.
    pub fn load_into(&self, scheme: &mut Session) -> Result<(), String> {
        load_code(scheme, &self.all_code())
    }

    /// All its forms' code, in order, as one.
    pub fn all_code(&self) -> Code {
        let mut all = Code::default();
        for c in &self.code {
            all.extend(c.clone());
        }
        all
    }
}

/// `scheme` made ready to run lowered code, as what it has bound says: the
/// prelude's control (`%toplevel-run`) and data (`char=?`), and FX-26's
/// run-time environment (`%fx26-unit`), each loaded if it is not. A
/// session begins with none of them (`with_backend_preloaded_in`), so one
/// that runs no lowered code evaluates no Scheme (`TODO.md` §252,
/// `tests/scheme_free.rs`).
pub(crate) fn scheme_ready(scheme: &mut Session) -> Result<(), String> {
    let parts = [("%toplevel-run", "<prelude>", fixpt_scheme::PRELUDE_CONTROL), ("char=?", "<prelude>", fixpt_scheme::PRELUDE_DATA), ("%fx26-unit", "<fx26-runtime>", RUNTIME)];
    for (marker, name, text) in parts {
        if !scheme.is_bound(marker) {
            scheme.eval_str(name, text).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

/// Lowered code `all` loaded into `scheme`, made ready first (`scheme_ready`).
/// All in one evaluation: each recompiles the whole of the session's
/// program so far (`Prepared::update`), so one per form made loading the
/// front end quadratic in its forms.
fn load_code(scheme: &mut Session, all: &Code) -> Result<(), String> {
    scheme_ready(scheme)?;
    let forms = all.syntax(scheme.runtime_unrooted(), "<fx26>");
    scheme.eval_forms(&forms).map_err(|e| e.to_string())?;
    Ok(())
}

/// What a form became, written out only when it is shown (`,code`): the
/// Scheme it was lowered to, or the words the compiler written in FX-26
/// made of it, disassembled, those not shown before.
#[derive(Clone, Debug, Default)]
pub enum Made {
    #[default]
    Nothing,
    Scheme(Code),
    Words(String),
}

impl Made {
    pub fn is_empty(&self) -> bool {
        match self {
            Made::Nothing => true,
            Made::Scheme(c) => c.is_empty(),
            Made::Words(w) => w.is_empty(),
        }
    }
}

impl std::fmt::Display for Made {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Made::Nothing => Ok(()),
            Made::Scheme(c) => write!(f, "{c}"),
            Made::Words(w) => f.write_str(w),
        }
    }
}

/// What a session tells its driver as it happens (`Fx26Session::told`).
pub enum Told<'a> {
    /// A form's check is done, and it is about to run: what checking found,
    /// which `Outcome::top` will be, unless a load it makes first fails.
    Checked(&'a Top),
    /// A form is done: what `run_each` (or `run_forms`) returns for it.
    Ran(&'a Outcome),
}

/// What one form did.
pub struct Outcome {
    /// What checking found, as the REPL prints it before the value.
    pub top: Top,
    /// What it became, as `,code` shows it: none for a `define-type`.
    pub code: Made,
    /// What it printed while it ran.
    pub printed: String,
    /// Its value, written; `None` for a definition. An error when running
    /// failed — which checking does not rule out: `(car nil)` is well typed.
    pub value: Result<Option<String>, String>,
}

/// What running an expression in the native convention did: ran, to a
/// value (written) or a trap; or was declined, and why (the compiler cannot
/// do something in it yet).
pub enum NativeRun {
    /// The value, as it is now: for the caller to write or keep at once,
    /// before anything allocates.
    Ran(Result<fixpt_heap::Value, String>),
    Declined(String),
}

/// How a driver runs an expression in the native convention: the closure
/// of a procedure of no arguments that computes it (made by the compiler
/// written in FX-26, with register code), in the runtime, with at most so
/// much fuel. The CLI's is `fixpt_native::direct`'s.
pub type NativeRunner = fn(&mut fixpt_runtime::Runtime, fixpt_heap::Value, u64) -> NativeRun;

/// A cellular closure compiled in the native convention by the compiler
/// written in FX-26 (`native-direct-x64.fx`), the driver's (`fixpt_native::
/// direct`'s `fx_begin` …) being the CLI's: a native closure of the same
/// code over the same values, or why not. It runs FX-26, so it is given
/// the Scheme session, and the closure rooted.
pub type NativeFx = fn(&mut crate::front::Front, fixpt_scheme::Handle) -> Result<fixpt_scheme::Handle, String>;

/// How the native front end's cache is read back, by the native machine
/// written in Rust (`TODO.md` §126): what a session's front end is, by
/// default, wherever that machine runs (`native_front_end_default`).
pub const NATIVE_KEEPING: NativeKeeping =
    NativeKeeping { adapter_code: fixpt_native::direct::native_adapter_code, note_code: fixpt_native::direct::note_cached_code };

/// Whether a session's front end is native by default: wherever the
/// native convention runs, as the CLI's is, not where
/// `FIXPT_FRONT_END_CELLULAR` asks for the cellular one. Its code is read
/// back from the cache, made by its first run (`fixpt prewarm`), the first
/// time the session wants it; the cellular front end's register code is
/// assembled again by every process, a quarter of the debug suite's time
/// (`TODO.md` §168, §252).
pub fn native_front_end_default() -> bool {
    fixpt_native::NATIVE_CONVENTION_AVAILABLE && std::env::var_os("FIXPT_FRONT_END_CELLULAR").is_none()
}

/// How the front end's native code is kept in the cache and read back
/// (`TODO.md` §126): [`NATIVE_KEEPING`], `fixpt_native::direct`'s.
#[derive(Clone, Copy)]
pub struct NativeKeeping {
    /// The heap's native adapter's code, shared.
    pub adapter_code: fn(&mut fixpt_heap::Heap) -> Result<fixpt_heap::Value, String>,
    /// Code read back, named for `FIXPT_SYMBOLS` and perf.
    pub note_code: fn(&fixpt_heap::Heap, &[fixpt_heap::Value]),
}

/// A cellular closure compiled in the native convention: a native closure
/// of the same code over the same values, or why not.
pub type NativeCompiler = fn(&mut fixpt_heap::Heap, fixpt_heap::Value) -> Result<fixpt_heap::Value, String>;

/// Why a global whose definition failed as it ran is broken
/// (`Fx26Session::break_failed`).
const FAILED: &str = "as its definition failed when it ran";
/// Why one is that was not run, as a definition before it failed.
const SKIPPED: &str = "as it was not run: a definition it needs failed when it ran";

/// Whether a redefinition goes ahead that would break definitions (those
/// that use the name and would no longer check). To keep a value as it was
/// instead, a program binds it: `(define d (let ((g g)) …))`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Redefine {
    /// Those that still check run again; the rest are broken, unusable
    /// until they are defined again. What a REPL does unless told otherwise.
    Break,
    /// The redefinition is refused, and nothing changes.
    Refuse,
}

/// A redefinition that would break definitions, for a driver to decide
/// (`Fx26Session::redefine`): the names redefined, each definition that
/// would no longer check and why, and those that would run again.
pub struct Redefinition {
    pub names: Vec<String>,
    pub breaking: Vec<(String, String)>,
    pub rerun: Vec<String>,
}

/// How a checked form is run.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub enum Strategy {
    /// Lowered to annotated Scheme and run on the session's engine: only
    /// where asked for (`Fx26Session::lowering`), to compare with or test
    /// the lowering (`TODO.md` §262).
    Lower,
    /// Run by the evaluator written in FX-26 (`eval-core.fx`).
    Evaluate,
    /// Compiled to a cellular word by the compiler written in FX-26
    /// (`compile.fx`) and run on the cellular machine: the default.
    #[default]
    Cellular,
}

impl Fx26Session {
    /// A session on `backend`; where the native front end is the default
    /// (`native_front_end_default`), its cache read in first, in place
    /// (`with_backend_preloaded`): a compiled session wants it, and read
    /// then it is mapped where it was made, not copied into a heap in use
    /// (`TODO.md` §262).
    pub fn with_backend(backend: fixpt_engine::Backend) -> R<Fx26Session> {
        Fx26Session::with_backend_preloaded(backend, native_front_end_default().then_some(NATIVE_KEEPING))
    }

    /// [`with_backend`](Fx26Session::with_backend), and where `keeping`
    /// says the front end is native, its cache read into the heap before
    /// the runtime and the prelude put anything there (`TODO.md` §161), so
    /// that their symbols are the image's, and nothing of it is written to
    /// make them one. The session then uses it as its front end
    /// (`as_register_code`), with `front_end_native` and `native_keeping`
    /// set as the cache was made.
    pub fn with_backend_preloaded(backend: fixpt_engine::Backend, keeping: Option<NativeKeeping>) -> R<Fx26Session> {
        Fx26Session::with_backend_preloaded_in(backend, keeping, false, Strategy::Cellular)
    }

    /// [`with_backend`](Fx26Session::with_backend), its forms lowered to
    /// Scheme and run on `backend`'s engine (`Strategy::Lower`): for what
    /// compares with the lowering, or tests it.
    pub fn lowering(backend: fixpt_engine::Backend) -> R<Fx26Session> {
        Fx26Session::with_backend_preloaded_in(backend, None, false, Strategy::Lower)
    }

    /// [`with_backend_preloaded`](Fx26Session::with_backend_preloaded), its
    /// checker of the native convention if `native`, made so at once: not
    /// made cellular and then again native
    /// ([`set_native_convention`](Fx26Session::set_native_convention)), each
    /// some 2 ms of a start (`TODO.md` §177); and its strategy `strategy`.
    /// No Scheme evaluated: the prelude and FX-26's runtime in Scheme are
    /// loaded when lowered code first runs ([`lowered`](Self::lowered),
    /// `scheme_ready`), so a session that runs none evaluates none.
    pub fn with_backend_preloaded_in(
        backend: fixpt_engine::Backend,
        keeping: Option<NativeKeeping>,
        native: bool,
        strategy: Strategy,
    ) -> R<Fx26Session> {
        // The expander written in FX-26 runs procedural macros' transformers
        // through a syscall (`macros::procedural`).
        crate::macros::procedural::install();
        let preload = |heap: &mut fixpt_heap::Heap| -> Option<fixpt_heap::Value> {
            let k = keeping?;
            // A dump's, resumed (`resume_from`): its start in a global.
            if let Some(path) = RESUMED.with(|r| r.borrow_mut().take()) {
                let b = fixpt_heap::Mapped::open(&path).ok()?;
                let (pieces, start) = load_native_front_end_keeping(&k, heap, &b)?;
                let sym = heap.intern(DUMP_START);
                let slot = heap.symbol_ref(sym);
                heap.set_global_at(&slot, start);
                return Some(pieces);
            }
            let text = register_text(&crate::front_end(), &Self::FRONT_ENTRIES);
            let (path, key) = front_end_cache(&text, true)?;
            let b = fixpt_heap::Mapped::open(&path).ok()?;
            if b.get(..8)? != key.to_le_bytes() {
                return None;
            }
            load_native_front_end(&k, heap, &b)
        };
        // A host, no engine (`crate::front`): the primitives in their
        // globals and the cellular machine written in Rust, as a Scheme
        // session's are, but nothing evaluated.
        let mut rt = fixpt_runtime::Runtime::new_preloaded(preload);
        fixpt_scheme::session::install_primitives(&mut rt);
        rt.run_word = Some(fixpt_engine::cellular::run_word);
        let mut scheme = crate::front::Front::new(backend, fixpt_runtime::host::Host::new(rt));
        scheme.set_step_limit(Some(DEFAULT_STEP_LIMIT));
        scheme.runtime_unrooted().type_at = Some(crate::typeat::type_at);
        scheme.runtime_unrooted().stage_lower = Some(crate::stage::lower_staged);
        scheme.runtime_unrooted().stage_wrap = Some(crate::stage::wrap_staged);
        scheme.runtime_unrooted().sessions = Some(crate::sessions::op);
        scheme.runtime_unrooted().procedural = Some(crate::phase1::call_procedural);
        // The front end run as register code (`front_end_compiled`), read
        // back from its cache, on the hand register machine (where no
        // machine code runs, the cellular machine written in Rust): lowered,
        // on the bytecode VM, it is some 30 times as slow, and loading it
        // took most of a session's start, a test's (`TODO.md` §167). A
        // caller that wants it lowered says so.
        scheme.runtime_unrooted().front_end_run_word.get_or_insert(if fixpt_native::CELLULAR_AVAILABLE {
            fixpt_native::cellular::run_word_registers
        } else {
            fixpt_engine::cellular::run_word
        });
        // Native where the native convention runs (`native_front_end_default`):
        // its entries native procedures, which cellular code calls, and
        // conversions adapt.
        let native_front_end = keeping.is_some() || native_front_end_default();
        if native_front_end {
            scheme.runtime_unrooted().call_native.get_or_insert(fixpt_native::direct::call_native);
            scheme.runtime_unrooted().adapt.get_or_insert(fixpt_native::direct::adapt);
        }
        // Its syntax in the session's heap, of its names, from the start.
        let conv = if native { crate::ast::Conv::Native } else { crate::ast::Conv::Cellular };
        let checker = Checker::in_heap(conv, &mut scheme.runtime_unrooted().heap);
        Ok(Fx26Session {
            checker,
            scheme,
            globals: Globals::default(),
            strategy,
            register_code: false,
            front_end_compiled: true,
            front_end_native: native_front_end,
            native_keeping: native_front_end.then_some(keeping.unwrap_or(NATIVE_KEEPING)),
            makes_native_front_end: false,
            native_convention: false,
            native_runner: None,
            native_compiler: None,
            native_fx: None,
            globals_effects: true,
            defer_reruns: false,
            entries_running: 0,
            breaks_held: false,
            own_made: false,
            generative_made: Vec::new(),
            own_begun: false,
            own_state: 0,
            built_in_depth: 0,
            shared_made: Default::default(),
            built_ins_cached: Default::default(),
            source_file: None,
            source_loaded: fixpt_hash::HashMap::default(),
            redefine: None,
            next_redefine: None,
            told: None,
            outcomes_told: 0,
            show_words: false,
            words_shown: Default::default(),
            standard26: None,
            eval_base: 0,
            session_text: String::new(),
            entries: Vec::new(),
            step_limit: Some(DEFAULT_STEP_LIMIT),
            speculation_limit: Some(SPECULATION_STEP_LIMIT),
            pending: Vec::new(),
            fasls: std::env::var_os("FIXPT_NO_FASL").is_none(),
            fasl_cellular: false,
            program_file: None,
            program_record: None,
            program_ran: Default::default(),
        })
    }

    /// How many steps a form may take when run (`DEFAULT_STEP_LIMIT` to
    /// start with), or `None` for no limit.
    pub fn set_step_limit(&mut self, limit: Option<u64>) {
        self.step_limit = limit;
        self.scheme.set_step_limit(limit);
    }

    pub fn step_limit(&self) -> Option<u64> {
        self.step_limit
    }

    /// Check one top-level form and lower it, without running it.
    pub fn compile(&mut self, form: &Form) -> R<(Top, String)> {
        let globals = &mut self.globals;
        checking(&mut self.checker, &mut self.scheme, |c| compile_form(c, globals, form)).map(|(top, code)| (top, code.to_string()))
    }

    /// Run `form` early, if the licence allows: check it without keeping
    /// anything, and run it only if it is an expression whose effect is
    /// licensed for a driver that owns no region of the program's. That
    /// leaves allocation, and effects on regions inference made fresh for
    /// this form alone, which masking has already removed. The run has a
    /// budget of its own, since speculation must not hang the editor.
    pub fn speculate(&mut self, form: &Form) -> Speculation {
        let code = checking(&mut self.checker, &mut self.scheme, |c| c.try_top(form, |c, r| match r {
            Err(e) => Err(Speculation::Rejected(e.message.into())),
            Ok(Top::Exp(k)) => match crate::licence::unlicensed(&k.effect, &[]) {
                Some(a) => Err(Speculation::NotLicensed(c.show_atom(a))),
                None => Ok(lower(c, &self.globals, k.exp)),
            },
            Ok(_) => Err(Speculation::NotAnExpression),
        }));
        let code = match code {
            Ok(code) => code,
            Err(s) => return s,
        };
        // Run as the session runs forms: the definitions before it are where
        // its strategy put them, not in the lowered program's globals.
        if self.strategy != Strategy::Lower {
            return self.speculate_own(form);
        }
        let limit = self.speculation_limit;
        self.scheme.set_step_limit(limit);
        let result = self.lowered().scope(|s| {
            let forms = Code::from(code).syntax(s.runtime_unrooted(), "<fx26-speculative>");
            let (_, result) = s.eval_forms_capturing(&forms);
            result.map(|v| s.write(v))
        });
        self.scheme.set_step_limit(self.step_limit);
        match result {
            Ok(v) => Speculation::Value(v),
            Err(e) => Speculation::Failed(e.to_string()),
        }
    }

    /// What entering `forms`, a REPL entry, would do with the entries
    /// pending: run alone if it checks alone, or if it defines no type; with
    /// them, if together they lack nothing; else wait, if it defines a type
    /// and only types are missing. Nothing is kept.
    pub fn consider(&mut self, forms: &[Form]) -> Consider {
        let c = &mut self.checker;
        let defines_type = checking(c, &mut self.scheme, |c| forms.iter().any(|f| c.head_of(f).is_some_and(|h| c.interner.name(h) == "define-type")));
        if !defines_type {
            return Consider::Run;
        }
        let alone = checking(c, &mut self.scheme, |c| c.missing_types(forms));
        if alone.as_ref().is_some_and(|m| m.is_empty()) {
            return Consider::Run;
        }
        let names = |c: &Checker, ms: Vec<Sym>| ms.into_iter().map(|m| c.interner.name(m).to_string()).collect::<Vec<_>>();
        if !self.pending.is_empty() {
            let group: Vec<Form> = self.pending.iter().flat_map(|p| p.forms.iter().cloned()).chain(forms.iter().cloned()).collect();
            match checking(&mut self.checker, &mut self.scheme, |c| c.missing_types(&group)) {
                Some(m) if m.is_empty() => return Consider::Completes(self.pending.iter().flat_map(|p| p.defines.iter().cloned()).collect()),
                Some(m) => return Consider::Pends(names(&self.checker, m)),
                None => {}
            }
        }
        match alone {
            Some(m) if !m.is_empty() => Consider::Pends(names(&self.checker, m)),
            _ => Consider::Run,
        }
    }

    /// `forms`, an entry `consider` said waits, held.
    pub fn hold(&mut self, forms: &[Form]) {
        let defines = self.checking(|c| {
            let mut defines = Vec::new();
            for f in forms {
                let l = c.items_of(f).unwrap_or_default();
                match (l.first().and_then(|h| c.sym_of(h)).map(|h| c.interner.name(h)), l.get(1).and_then(|n| c.sym_of(n))) {
                    (Some("define-type"), Some(n)) => defines.push(c.interner.name(n).to_string()),
                    _ => defines.extend(c.defined_names(f).into_iter().map(|n| c.interner.name(n).to_string())),
                }
            }
            defines
        });
        self.pending.push(Pending { forms: forms.to_vec(), defines });
    }

    /// The pending entries, and `forms` after them, run as a program's
    /// forms are; none pending after.
    pub fn complete(&mut self, forms: &[Form]) -> R<Vec<R<Outcome>>> {
        let group: Vec<Form> = std::mem::take(&mut self.pending).into_iter().flat_map(|p| p.forms).chain(forms.iter().cloned()).collect();
        self.run_forms(&group)
    }

    /// What the pending entries still lack, as `consider` would find it.
    pub fn awaiting(&mut self) -> Vec<String> {
        let group: Vec<Form> = self.pending.iter().flat_map(|p| p.forms.iter().cloned()).collect();
        if group.is_empty() {
            return Vec::new();
        }
        let m = checking(&mut self.checker, &mut self.scheme, |c| c.missing_types(&group)).unwrap_or_default();
        m.into_iter().map(|m| self.checker.interner.name(m).to_string()).collect()
    }

    /// An expression, licensed, run early by the pieces written in FX-26 as
    /// `run_checked` runs one, on the speculation budget: natively if it can
    /// be, else as cellular code, or by the evaluator.
    fn speculate_own(&mut self, form: &Form) -> Speculation {
        let saved = self.step_limit;
        self.step_limit = self.speculation_limit;
        let r = self.run_expression_own(form);
        self.step_limit = saved;
        self.scheme.set_step_limit(saved);
        self.scheme.scope(|s| s.runtime_unrooted().heap.regions_exit_to(0));
        match r {
            Ok(Ok(v)) => Speculation::Value(v),
            Ok(Err(e)) => Speculation::Failed(e),
            Err(FxError { message: e, .. }) => Speculation::Failed(e.into()),
        }
    }

    fn run_expression_own(&mut self, form: &Form) -> R<Result<String, String>> {
        if let (Some(run), Strategy::Cellular) = (self.native_runner, self.strategy) {
            let fuel = self.step_limit.unwrap_or(u64::MAX >> 1);
            let written = |rt: &mut fixpt_runtime::Runtime, clo| match run(rt, clo, fuel) {
                NativeRun::Ran(v) => Ok(v.map(|v| fixpt_runtime::write_value_fx26(&rt.heap, v))),
                NativeRun::Declined(why) => Err(why),
            };
            if let Ok(Ok(value)) = self.with_native_thunk(&Exp::Form(form.clone()), written)? {
                return Ok(value);
            }
        }
        let forms = Input::Forms(std::slice::from_ref(form));
        let out = match self.strategy {
            Strategy::Evaluate => self.eval_form(forms)?,
            _ => self.compile_form_showing(forms, false)?.0,
        };
        Ok(match out.strip_prefix("!! ") {
            Some(e) => Err(e.to_string()),
            None => Ok(out),
        })
    }

    /// Run the forms of a whole program, its type abbreviations first. One
    /// outcome per form still to run; the abbreviations are done in the
    /// first pass and have none. Redefinition is as at the REPL.
    pub fn run_forms(&mut self, forms: &[Form]) -> R<Vec<R<Outcome>>> {
        self.expansion(|s| s.run_forms_expanded(forms))
    }

    /// `f`, an entry of this session's (`run_forms`, `run_each`, `run`, or
    /// what its driver checks, `checking`), where its forms are expanded: the
    /// front end ready first, for a phase-1 namespace to be made of it. An
    /// expansion is a program's, or a REPL entry's, from its reading on
    /// (`read_program`, `read_entry`, which end the one before: `phase1.rs`;
    /// the user's, 2026-11-15): its reading and the runs of its forms, in
    /// which the expander written in FX-26 calls what the Rust one defined.
    fn expansion<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        // What a namespace is made of, ready before anything is expanded: the
        // front end (which a session that does not lower its forms loads for
        // its first anyway) and the standard environment as it reads it. A
        // lowering session has none, and its transformers run apart.
        if self.entries_running == 0 && self.strategy != Strategy::Lower && self.own_pieces().is_ok() {
            let _ = self.standard26();
        }
        self.entries_running += 1;
        let out = f(self);
        self.entries_running -= 1;
        out
    }

    /// A program's text, read: a new expansion, the phase-1 namespace of
    /// the one before ended ([`Self::expansion`]); its forms.
    pub fn read_program(&mut self, file: FileId, text: &str) -> R<Vec<Form>> {
        crate::phase1::Phase1::end_current(self.scheme.runtime_unrooted());
        self.checking(|c| c.read_in(file, text))
    }

    fn run_forms_expanded(&mut self, forms: &[Form]) -> R<Vec<R<Outcome>>> {
        self.checker.fasls = self.reads_fasls();
        let done = checking(&mut self.checker, &mut self.scheme, |c| c.declare_ahead(forms))?;
        // The type definitions, declared ahead, are the pieces written in
        // FX-26's too, first: all in one text, so that its checker declares
        // them ahead as well, and they may name each other.
        if self.strategy != Strategy::Lower {
            let ahead: Vec<Form> = forms.iter().zip(&done).filter(|(_, d)| **d).map(|(f, _)| f.clone()).collect();
            if let Some(first) = ahead.first() {
                let out = match self.strategy {
                    Strategy::Evaluate => self.eval_form(Input::Forms(&ahead))?,
                    _ => self.compile_form_showing(Input::Forms(&ahead), false)?.0,
                };
                if let Some(e) = out.strip_prefix("!! ") {
                    return Err(FxError::at(first.span(), e.to_string()));
                }
            }
        }
        // What the reader made of a `define-generative` declared ahead, its
        // conversions, the pieces written in FX-26 made of it themselves,
        // above, in its context: each the first definition of its name
        // (`generative_parts`) after it, as a later one is the program's
        // own, redefining it; not by their places in the text, which a
        // macro's use gives every form it makes. (A datatype's constructors
        // they are given as the reader made them.)
        let conversions: Vec<bool> = checking(&mut self.checker, &mut self.scheme, |c| {
            let generative = |c: &Checker, f: &Form| c.head_of(f).is_some_and(|h| c.interner.name(h) == "define-generative");
            let defines = |c: &mut Checker, f: &Form| -> Option<Sym> {
                let items = c.items_of(f)?;
                let is_define = items.first().and_then(|h| c.sym_of(h)).is_some_and(|h| c.interner.name(h) == "define");
                is_define.then(|| items.get(1).and_then(|n| c.sym_of(n))).flatten()
            };
            let mut awaited: Vec<Sym> = Vec::new();
            let mut own = Vec::with_capacity(forms.len());
            for (f, d) in forms.iter().zip(&done) {
                if *d && generative(c, f) {
                    let parts = c.syn(|c| {
                        let items = f.get().list().unwrap_or_default();
                        c.generative_parts(&items, f.span()).map(|(_, _, s, u)| (s.sym(), u.sym()))
                    });
                    if let Ok((Some(s), Some(u))) = parts {
                        awaited.extend([s, u]);
                    }
                }
                let at = if awaited.is_empty() { None } else { defines(c, f).and_then(|n| awaited.iter().position(|a| *a == n)) };
                own.push(at.map(|k| awaited.remove(k)).is_some());
            }
            own
        });
        // The program's `.fasl`, if it has a fresh one: its procedures'
        // definitions read from it, the rest of its forms run here.
        let fasl = match self.program_file.clone() {
            Some(p) if self.reads_fasls() && self.program_record.is_none() => self.program_fasl(&p, forms),
            _ => None,
        };
        let mut outs = Vec::new();
        for (i, (f, done)) in forms.iter().zip(done).enumerate() {
            if !done {
                self.own_made = self.strategy != Strategy::Lower && conversions[i];
                let out = match fasl.as_ref().and_then(|p| Some((p, p.defs.get(&i)?))) {
                    // Told here unless it ran from its source (`run_each`).
                    Some((p, group)) => {
                        let told = self.outcomes_told;
                        let o = self.run_program_def(f, group, p);
                        if let (Ok(o), true) = (&o, self.outcomes_told == told) {
                            self.tell_ran(o);
                        }
                        o.map(|o| vec![o])
                    }
                    None => {
                        if let Some(p) = &fasl {
                            p.unsure.set(true);
                        }
                        self.run_each(f)
                    }
                };
                // What the pieces written in FX-26 made themselves (a
                // generative's conversions) is not the program's to keep.
                if let (Some(r), Ok(each), false) = (self.program_record.as_mut(), &out, self.own_made) {
                    r.extend(each.iter().map(|o| (i, o.top.clone(), o.printed.clone())));
                }
                self.own_made = false;
                // Only a form refused ends the run; one that failed as it
                // ran does not.
                match out {
                    Ok(each) => outs.extend(each.into_iter().map(Ok)),
                    Err(e) => {
                        outs.push(Err(e));
                        break;
                    }
                }
            }
        }
        // The spliced image's values let go, and the globals made ahead
        // for it not taken.
        if let Some(ProgramFasl { image: ProgramImage::Spliced(values), .. }) = fasl {
            self.scheme.replace(values, |_| fixpt_heap::Value::FALSE);
            self.adopt_none()?;
        }
        Ok(outs)
    }

    /// `f`, of forms the session runs for its own ends (a file compiled, a
    /// definition run again), not told to the driver.
    fn untold<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let told = self.told.take();
        let r = f(self);
        self.told = told;
        r
    }

    /// `o`, done, told to the driver (`told`).
    fn tell_ran(&mut self, o: &Outcome) {
        self.outcomes_told += 1;
        if let Some(tell) = self.told.as_mut() {
            tell(&self.checker, Told::Ran(o));
        }
    }

    /// `run`, each outcome: of a top-level `include`, the forms it is made
    /// (`include_forms`), each run as one, so that each front end is given
    /// them, until one fails; of any other form, its own.
    pub fn run_each(&mut self, form: &Form) -> R<Vec<Outcome>> {
        self.expansion(|s| s.run_each_expanded(form))
    }

    fn run_each_expanded(&mut self, form: &Form) -> R<Vec<Outcome>> {
        let Some(forms) = checking(&mut self.checker, &mut self.scheme, |c| c.include_forms(form))? else {
            let o = self.run(form)?;
            self.tell_ran(&o);
            return Ok(vec![o]);
        };
        // Of a module that gives nothing, or `(include m (except name …))`
        // of all it gives (`import-with-syntax` of a file of macros alone,
        // Heist's): nothing done, nothing to show, as both checkers take it.
        if forms.is_empty() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for f in &forms {
            let o = self.run(f)?;
            self.tell_ran(&o);
            let failed = o.value.is_err();
            out.push(o);
            if failed {
                break;
            }
        }
        Ok(out)
    }

    /// Check one top-level form, and run it as `strategy` says: lowered to
    /// Scheme, or through the evaluator or the compiler written in FX-26,
    /// which are given the form as text and read and parse it themselves.
    /// Checking comes first either way, so a form that does not check does
    /// not run.
    pub fn run(&mut self, form: &Form) -> R<Outcome> {
        self.expansion(|s| s.run_expanded(form))
    }

    fn run_expanded(&mut self, form: &Form) -> R<Outcome> {
        self.checker.fasls = self.reads_fasls();
        // `(compile-file "path")`: the file's `.fasl` made, as `fixpt
        // compile-file` makes it (`compile_file`).
        if let Some((path, program)) = checking(&mut self.checker, &mut self.scheme, |c| compile_file_form(form, c)) {
            let made = self.compile_file(&path, program).map_err(|e| FxError::at(form.span(), e))?;
            let printed = format!("; compiled `{path}` to `{}`\n", made.display());
            let exp = self.checker.arena.exp(form.span(), crate::ast::Exp::Unit);
            let top = Top::Exp(crate::check::Checked { ty: self.checker.unit, effect: crate::ast::Effect::pure(), exp });
            return Ok(Outcome { top, code: Made::Nothing, printed, value: Ok(None) });
        }
        // A top-level `include`: its forms' outcomes, the last shown.
        if checking(&mut self.checker, &mut self.scheme, |c| c.include_forms(form))?.is_some() {
            let mut each = self.run_each(form)?;
            let printed: String = each.iter().map(|o| o.printed.as_str()).collect();
            let Some(mut last) = each.pop() else {
                let exp = self.checker.arena.exp(form.span(), crate::ast::Exp::Unit);
                let top = Top::Exp(crate::check::Checked { ty: self.checker.unit, effect: crate::ast::Effect::pure(), exp });
                return Ok(Outcome { top, code: Made::Nothing, printed, value: Ok(None) });
            };
            last.printed = printed;
            return Ok(last);
        }
        // The reader's definition of a conversion of a `define-generative`
        // run here, which the pieces written in FX-26 made of it: theirs.
        let conversion = (self.strategy != Strategy::Lower)
            .then(|| checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(form)))
            .and_then(|ns| match ns[..] {
                [n] => self.generative_made.iter().position(|m| *m == n),
                _ => None,
            });
        // They follow it at once (the reader's expansion): any other form
        // ends them, so that no later definition of the name is taken for one.
        let own = self.own_made;
        match conversion {
            Some(i) => {
                self.generative_made.remove(i);
                self.own_made = true;
            }
            None => self.generative_made.clear(),
        }
        let out = self.run_defining(form);
        self.own_made = own;
        // A `define-generative` run here: its conversions, which follow.
        if self.strategy != Strategy::Lower && matches!(&out, Ok(o) if o.value.is_ok()) {
            let parts = checking(&mut self.checker, &mut self.scheme, |c| {
                let generative = c.head_of(form).is_some_and(|h| c.interner.name(h) == "define-generative");
                generative.then(|| c.syn(|c| {
                    let items = form.get().list().unwrap_or_default();
                    c.generative_parts(&items, form.span()).map(|(_, _, s, u)| (s.sym(), u.sym()))
                }))
            });
            if let Some(Ok((Some(s), Some(u)))) = parts {
                self.generative_made.extend([s, u]);
            }
        }
        // A run that failed leaves no process to resume: a failure in any
        // ends the run (`docs/fx26.md`, "Processes").
        let failed = !matches!(&out, Ok(o) if o.value.is_ok());
        if !failed {
            self.cache_built_ins();
        }
        // No body of a region runs once a form is done: any region still
        // live was left by an error, or an escape no prompt ended.
        self.scheme.scope(|s| {
            let heap = &mut s.runtime_unrooted().heap;
            if failed {
                fixpt_runtime::sched::reset(heap);
            }
            heap.regions_exit_to(0)
        });
        out
    }

    /// This session's texts as a source, for code about to be compiled, if
    /// sources are wanted (`crate::sources::wanted`): its number; else 0.
    fn source(&mut self) -> u32 {
        if !crate::sources::wanted() {
            return 0;
        }
        for (path, ftext, id) in self.checker.loaded.values() {
            self.source_loaded.entry(*id).or_insert_with(|| std::rc::Rc::new((path.clone(), ftext.clone())));
        }
        let loaded = self.source_loaded.iter().map(|(id, f)| (*id, f.clone())).collect();
        crate::sources::register(self.source_file.clone(), loaded)
    }

    /// `forms`, the Rust checker's, as the front end written in FX-26 is
    /// handed them (`crate::syn::Handed`): their `syn`, in this session's
    /// heap, held by a handle of the caller's scope.
    fn hand(&mut self, forms: &[Form]) -> crate::syn::Handed {
        let checker = &mut self.checker;
        let mut loads = Vec::new();
        let syns = self.scheme.make(|m| {
            let parts: Vec<fixpt_heap::Value> = checker.with_heap(m.heap(), |c| {
                let syns: Vec<crate::heap_syn::Syn> = forms.iter().map(Form::get).collect();
                c.loads_scanned(&syns, &mut loads);
                syns.iter().map(|s| s.handed().0).collect()
            });
            let h = m.heap();
            parts.iter().rev().fold(fixpt_heap::Value::NULL, |l, &p| h.cons(p, l))
        });
        crate::syn::Handed { syns, loads }
    }

    /// `input`'s forms handed over, if it is forms ([`Self::hand`]): after
    /// the pieces are loaded and the standard's state taken
    /// (`own_pieces`, `next_standard`), whose handles last, in the scope
    /// the caller lets go.
    fn handed(&mut self, input: Input<'_>) -> Option<crate::syn::Handed> {
        match input {
            Input::Forms(forms) => Some(self.hand(forms)),
            Input::Text(_) => None,
        }
    }

    /// `f` of `forms` handed over ([`Self::hand`]); what it held let go
    /// after. Only after the pieces are loaded ([`Self::handed`]).
    fn handing<T>(&mut self, forms: &[Form], f: impl FnOnce(&mut Self, crate::syn::Given<'_>) -> T) -> T {
        let mark = self.scheme.root_mark();
        let handed = self.hand(forms);
        let r = f(self, crate::syn::Given::Syn(&handed));
        self.scheme.release_to(mark);
        r
    }


    /// A whole program begins with no process from one before.
    fn processes_forgotten(&mut self) {
        self.scheme.scope(|s| fixpt_runtime::sched::reset(&mut s.runtime_unrooted().heap));
    }

    /// `form`, run under redefinition (`Checker::top_defining`), as the
    /// language says for files and the REPL alike. Only whether a
    /// redefinition that would break definitions goes ahead is the driver's
    /// to decide (`Redefine`): asked, or said ahead, before anything changes.
    fn run_defining(&mut self, form: &Form) -> R<Outcome> {
        let names = checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(form));
        let shown = |c: &Checker, ns: &[Sym]| ns.iter().map(|n| format!("`{}`", c.interner.name(*n))).collect::<Vec<_>>().join(", ");
        if names.iter().any(|n| self.checker.global_type(*n).is_some())
            && let Ok(trial) = checking(&mut self.checker, &mut self.scheme, |c| c.try_defining(form))
            && !trial.broken.is_empty()
        {
            let reruns: Vec<Vec<Sym>> = trial.run[1..].iter().map(|(_, f)| checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(f))).collect();
            let choice = self.next_redefine.take().unwrap_or_else(|| {
                let q = Redefinition {
                    names: names.iter().map(|n| self.checker.interner.name(*n).to_string()).collect(),
                    breaking: trial.broken.iter().map(|(ns, why)| (shown(&self.checker, ns), why.clone())).collect(),
                    rerun: reruns.iter().map(|ns| shown(&self.checker, ns)).collect(),
                };
                self.redefine.map_or(Redefine::Break, |ask| ask(&q))
            });
            if choice == Redefine::Refuse {
                let list: Vec<String> = trial.broken.iter().map(|(ns, why)| format!("{}: {why}", shown(&self.checker, ns))).collect();
                return Err(FxError::at(form.span(), format!("{} not redefined: it would break {}", shown(&self.checker, &names), list.join("; "))));
            }
        }
        let redefined = names.iter().any(|n| self.checker.global_type(*n).is_some());
        let done = checking(&mut self.checker, &mut self.scheme, |c| c.top_defining(form))?;
        // Checked: said before anything runs, the loads it makes first too.
        if let Some(tell) = self.told.as_mut() {
            tell(&self.checker, Told::Checked(&done.run[0].0));
        }
        let reran: Vec<Sym> = done.run[1..].iter().flat_map(|(_, f)| checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(f))).collect();
        let mut notes = String::new();
        // The hidden globals of the files it loads first, quietly.
        let mut first = String::new();
        for (top, f) in done.hoisted {
            let shared = match &top {
                Top::Define { name, .. } => self.checker.interner.name(*name).strip_prefix("§shared:").map(str::to_string),
                _ => None,
            };
            // A syscall declaration's run, its name noted in the runtime's
            // table (`syscall.rs`): what is hoisted that is no definition, a
            // load's being its file's module, defined. The front end
            // written in FX-26 makes it itself, from the declaration, as
            // the Rust lowering does not.
            let syscall = matches!(&top, Top::Exp(_));
            if syscall && self.strategy != Strategy::Lower {
                continue;
            }
            let mut o = self.run_checked(top, &f, false)?;
            if o.value.is_err() {
                o.printed.insert_str(0, &first);
                // A required syscall's check failed: said of the declaration.
                if syscall {
                    o.top = done.run[0].0.clone();
                }
                // Neither its global nor the form's, nor any run again, made.
                let failed = checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(&f));
                self.break_failed(&failed, FAILED)?;
                let mut skipped = Vec::new();
                for (_, g) in &done.run {
                    skipped.extend(checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(g)));
                }
                self.break_failed(&skipped, SKIPPED)?;
                return Ok(o);
            }
            self.shared_made.extend(shared);
            first.push_str(&o.printed);
        }
        let mut out = None;
        let (mut failed, mut skipped) = (Vec::new(), Vec::new());
        for (i, (top, f)) in done.run.into_iter().enumerate() {
            // What uses a definition that failed is not run again: broken too.
            if out.as_ref().is_some_and(|o: &Outcome| o.value.is_err()) {
                skipped.extend(checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(&f)));
                continue;
            }
            let o = self.run_checked(top, &f, i > 0)?;
            if i == 0 {
                if o.value.is_err() {
                    failed.extend(names.iter().copied());
                }
                out = Some(o);
            } else if let Err(e) = &o.value {
                let names = checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(&f));
                notes.push_str(&format!("; {} failed as it ran again: {e}\n", shown(&self.checker, &names)));
                failed.extend(names);
            }
        }
        self.break_failed(&failed, FAILED)?;
        self.break_failed(&skipped, SKIPPED)?;
        let mut out = out.expect("the form itself runs first");
        out.printed.insert_str(0, &first);
        match &out.top {
            Top::Define { assigns: true, .. } | Top::DefineRec { assigns: true, .. } => {
                out.printed.push_str(&format!("; {} redefined: every use sees the new one\n", shown(&self.checker, &names)));
            }
            _ if redefined => {
                out.printed.push_str(&format!("; {} redefined", shown(&self.checker, &names)));
                if !reran.is_empty() && skipped.is_empty() {
                    out.printed.push_str(&format!("; run again, as they use it: {}", shown(&self.checker, &reran)));
                }
                out.printed.push('\n');
            }
            _ => {}
        }
        let mut broken = done.broken;
        if !skipped.is_empty() {
            broken.push((skipped, "not run: it failed".to_string()));
        }
        if !broken.is_empty() {
            let list: Vec<String> = broken.iter().map(|(ns, why)| format!("{} ({why})", shown(&self.checker, ns))).collect();
            out.printed.push_str(&format!("; broken until defined again: {}\n", list.join("; ")));
        }
        out.printed.push_str(&notes);
        Ok(out)
    }

    /// Each of `names`, globals whose definitions failed as they ran (`why`,
    /// [`FAILED`]; or were not run, as one before failed, [`SKIPPED`]),
    /// broken in both checkers, so that no
    /// form after uses it until it is defined again (`TODO.md` §349): its
    /// global was given no value of its type, and code reading it would read
    /// what the global held before, of another type or none (a native
    /// procedure's read of it crashed).
    fn break_failed(&mut self, names: &[Sym], why: &str) -> R<()> {
        if names.is_empty() {
            return Ok(());
        }
        for n in names {
            self.checker.break_global(*n, why.to_string());
        }
        // The FX-26 checker's, if it has begun.
        if !crate::entries::bound(&self.scheme, "check-break!") {
            return Ok(());
        }
        let texts: Vec<String> = names.iter().map(|n| self.checker.interner.name(*n).to_string()).collect();
        let mark = self.scheme.root_mark();
        let list = self.scheme.make(|m| {
            let h = m.heap();
            let syms: Vec<fixpt_heap::Value> = texts.iter().map(|t| h.intern(t)).collect();
            syms.iter().rev().fold(fixpt_heap::Value::NULL, |l, &s| h.cons(s, l))
        });
        let text = self.scheme.make(|m| m.heap().make_string(why));
        let r = crate::entries::call(&mut self.scheme, "check-break!", &[list, text]);
        self.scheme.release_to(mark);
        r.map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e.to_string()))?;
        Ok(())
    }

    /// The next definition of `name` the compiler written in FX-26 makes a
    /// global for keeps the one it has: for a definition run in the native
    /// convention, which makes its global so (`native_define`).
    fn keep_global(&mut self, name: Sym) -> R<()> {
        if self.own_begun {
            let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
            let text = self.checker.interner.name(name).to_string();
            let mark = self.scheme.root_mark();
            let sym = self.scheme.make(|m| m.heap().intern(&text));
            let r = crate::entries::call(&mut self.scheme, "compile-keep-global!", &[sym]).map_err(fail);
            self.scheme.release_to(mark);
            r?;
        }
        Ok(())
    }

    /// `top`, checked from `form`, run as `strategy` says; `again` when it
    /// is a definition run again for a redefinition, which the pieces
    /// written in FX-26 do themselves as they compile the redefinition,
    /// but which the native convention's definitions and the lowering do
    /// here.
    fn run_checked(&mut self, top: Top, form: &Form, again: bool) -> R<Outcome> {
        // Each global it defines left its definition's stamp by the write
        // that defines it (`definition_stamps`).
        let assigns = matches!(&top, Top::Define { assigns: true, .. } | Top::DefineRec { assigns: true, .. });
        // The pieces written in FX-26, which compile the definition, loaded
        // first, so that no definition goes unstamped for being early.
        if self.strategy == Strategy::Cellular && matches!(&top, Top::Define { .. } | Top::DefineRec { .. }) {
            self.own_pieces()?;
        }
        self.released(|s| {
            let stamps = s.definition_stamps(&top, form);
            s.plan_stamps(&stamps, assigns)
        })?;
        let r = self.run_checked_in(top, form, again);
        self.scheme.runtime_unrooted().heap.forget_planned_writes();
        // The breaks a native definition's check made, held while its value
        // was checked again (`native_define`), put back, on every path.
        let back = self.hold_breaks(false);
        let out = r?;
        back?;
        Ok(out)
    }

    /// The stamp each global `top` defines is left with
    /// (`layout::cellular::GLOBAL_WRITES`), which the guards compiled code
    /// keeps test: the same for the same definition in any session, from
    /// its source or a `.fasl`, so that code a `.fasl` keeps finds its
    /// assumptions hold where they do, and only there. A load's, its file's
    /// stamp (`fasl::stamp`: its text and its loads'). Another's, a digest
    /// of its form, its name, its type (by structure, `Checker::ty_digest`,
    /// not printed) and the stamps of the globals it
    /// reads, if that is all its making does (a `lambda`'s does nothing);
    /// else one of this process's own, which no other session's code
    /// expects. A write when the program runs counts on from it (`setglbl`),
    /// so that a guard expecting the stamp fails after one.
    fn definition_stamps(&mut self, top: &Top, form: &Form) -> Vec<(Sym, i64)> {
        // Only compiled code keeps guards, and only the compiler written in
        // FX-26 finds its cells (`run_checked` loads it first).
        if self.strategy != Strategy::Cellular || !crate::entries::bound(&self.scheme, "compile-global-cell") {
            return Vec::new();
        }
        let defined: Vec<(Sym, crate::ast::TyId, Option<crate::ast::Effect>)> = match top {
            Top::Define { name, ty, effect, .. } => vec![(*name, *ty, Some(effect.clone()))],
            Top::DefineRec { bindings, .. } => bindings.iter().map(|(n, t, _)| (*n, *t, None)).collect(),
            _ => return Vec::new(),
        };
        let text = checking(&mut self.checker, &mut self.scheme, |c| form_digest(form, c));
        let mut out = Vec::new();
        for (name, ty, effect) in defined {
            if let Some(f) = self.checker.shared_files.get(&name) {
                out.push((name, stamp_fixnum(f.stamp)));
                continue;
            }
            let digest = self.checker.ty_digest(ty);
            out.push((name, self.stamp_of(name, text, digest, effect.as_ref())));
        }
        out
    }

    /// What a stamp takes of `top` (`definition_stamps`): a `define`'s
    /// effect, none for a `define-rec`'s; none at all where no stamps are
    /// kept (each 0).
    fn stamped_effect(&self, top: &Top) -> Option<Option<crate::ast::Effect>> {
        if self.strategy != Strategy::Cellular || !crate::entries::bound(&self.scheme, "compile-global-cell") {
            return None;
        }
        match top {
            Top::Define { effect, .. } => Some(Some(effect.clone())),
            Top::DefineRec { .. } => Some(None),
            _ => None,
        }
    }

    /// The stamp of `name`'s definition: of its form's text's digest
    /// ([`form_digest`]), its type's (`ty_digest`), and the write count of
    /// each global its making reads (`effect`, none for a `define-rec`'s); a
    /// stamp of this process alone if it reads more than globals. A
    /// `.fasl`'s definition's from the digests it keeps
    /// (`Def::stamp_parts`), which are these by its stamps.
    fn stamp_of(&mut self, name: Sym, text: u64, digest: u64, effect: Option<&crate::ast::Effect>) -> i64 {
        use std::hash::{Hash, Hasher};
        let reads: Option<Vec<Sym>> = match effect {
            None => Some(Vec::new()),
            Some(e) => e.0.iter().map(|a| match a {
                crate::ast::Atom::Read(crate::ast::Region::Global(g)) => Some(g.clone()),
                _ => None,
            }).collect(),
        };
        let Some(mut reads) = reads else { return process_stamp() };
        {
            reads.sort_by_key(|g| self.checker.interner.name(*g).to_string());
            let mut h = std::collections::hash_map::DefaultHasher::new();
            ("fixpt-stamp", self.checker.interner.name(name), text, digest).hash(&mut h);
            for g in reads {
                let n = self.checker.interner.name(g).to_string();
                let w = self.global_cell(&n).ok().flatten().map(|c| {
                    let mut k = 0;
                    self.scheme.make(|m| {
                        let c = m.get(c);
                        k = m.heap().bloblet_slot(c, fixpt_heap::layout::cellular::GLOBAL_WRITES).as_fixnum();
                        fixpt_heap::Value::FALSE
                    });
                    k
                });
                (n, w).hash(&mut h);
            }
            stamp_fixnum(h.finish())
        }
    }

    /// `stamps` planned: a global the form writes again (`assigns`) left one
    /// short of its stamp now; one it makes a cell for, made so
    /// (`Heap::plan_global_writes`). Its one write then leaves the stamp,
    /// which code compiled for the form expects of it (`writes_expected`).
    fn plan_stamps(&mut self, stamps: &[(Sym, i64)], assigns: bool) -> R<()> {
        for &(name, stamp) in stamps {
            let shown = self.checker.interner.name(name).to_string();
            let cell = if assigns { self.global_cell(&shown)? } else { None };
            self.scheme.make(|m| {
                match cell {
                    Some(c) => {
                        let g = m.get(c);
                        m.heap().set_bloblet_slot(g, fixpt_heap::layout::cellular::GLOBAL_WRITES, fixpt_heap::Value::fixnum(stamp - 1));
                    }
                    None => m.heap().plan_global_writes(&shown, stamp - 1),
                }
                fixpt_heap::Value::FALSE
            });
        }
        Ok(())
    }

    /// Whether the FX-26 checker holds aside the breaks its last check made
    /// (`check-hold-breaks!`), so that the checks after see the definitions
    /// as that check did: on while a native definition's value is checked
    /// again, after the definition was; off when the definition is done.
    fn hold_breaks(&mut self, on: bool) -> R<()> {
        if self.breaks_held == on {
            return Ok(());
        }
        // Its handles released at its end, as `native_define`'s are.
        let mark = self.scheme.root_mark();
        let v = self.scheme.make(|_| fixpt_heap::Value::boolean(on));
        let r = crate::entries::call(&mut self.scheme, "check-hold-breaks!", &[v]);
        self.scheme.release_to(mark);
        r.map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e.to_string()))?;
        self.breaks_held = on;
        Ok(())
    }

    /// Tell the checker written in FX-26 that the text it checks next is a
    /// module file built in, or no longer (`check-built-in!`).
    fn check_built_in(&mut self, on: bool) -> R<()> {
        self.own_pieces()?;
        self.built_in_depth = if on { self.built_in_depth + 1 } else { self.built_in_depth.saturating_sub(1) };
        let mark = self.scheme.root_mark();
        let v = self.scheme.make(|_| fixpt_heap::Value::boolean(on));
        let r = crate::entries::call(&mut self.scheme, "check-built-in!", &[v]);
        self.scheme.release_to(mark);
        r.map(|_| ()).map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e.to_string()))
    }

    fn run_checked_in(&mut self, top: Top, form: &Form, again: bool) -> R<Outcome> {
        if self.strategy == Strategy::Lower {
            self.lowered();
        }
        // What runs natively is typed so: a call typed `cellular` is made
        // with no look at its callee (`TODO.md` §97).
        debug_assert!(self.native_runner.is_none() || self.native_convention, "native code in the cellular convention");
        // And the closures cellular code makes then are made native (`nclosure`).
        debug_assert!(!self.native_convention || self.scheme.runtime_unrooted().adapt.is_some(), "no adapters in the native convention");
        let globals = &mut self.globals;
        let code = checking(&mut self.checker, &mut self.scheme, |c| lower_top(c, globals, &top));
        if self.strategy != Strategy::Lower {
            // A program's file being compiled to a `.fasl`: only a
            // procedure's definition, a type's and a load run; another
            // definition is checked and given its global, an expression
            // checked, neither run (`compile_program_file`).
            if self.program_record.is_some() && !again {
                match &top {
                    Top::Exp(_) => return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value: Ok(None) }),
                    // One that only reads globals whose definitions ran runs
                    // too: making it does nothing else (a module of
                    // procedures, say).
                    Top::Define { name, exp, effect, .. } if !Self::names_its_word(&self.checker, *exp) && !self.checker.interner.name(*name).starts_with(fixpt_read::INTERNAL) => {
                        if !self.only_reads_ran(effect) {
                            self.declare_only(form)?;
                            return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value: Ok(None) });
                        }
                    }
                    _ => {}
                }
                self.program_ran.extend(checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(form)));
            }
            // A load read from its `.fasl`: its hidden global given the
            // value kept there, not made.
            if let Top::Define { name, .. } = &top
                && let Some((fasl, _)) = self.checker.shared_files.get(name).and_then(|f| f.fasl.clone())
            {
                let name = *name;
                let value = self.fasl_define(name, form, &fasl)?;
                return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value });
            }
            if self.own_made {
                // What the native compiler declines runs as cellular code,
                // which is slower: said, with why.
                let mut printed = String::new();
                if let (Top::Define { name, .. }, Some(compile)) = (&top, self.native_compiler)
                    && let Err(why) = self.compile_global_natively(*name, compile)?
                {
                    let name = self.checker.interner.name(*name);
                    printed = format!("; `{name}` is not in the native convention yet, so it runs as cellular code: {why}\n");
                }
                return Ok(Outcome { top, code: Made::Nothing, printed, value: Ok(None) });
            }
            if again && self.native_runner.is_none() {
                return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value: Ok(None) });
            }
            // An expression, in the native convention: as a procedure of no
            // arguments, compiled and called; what the compiler declines
            // runs as cellular code, saying why.
            let mut note = String::new();
            if let (Some(run), Top::Exp(_), Strategy::Cellular) = (self.native_runner, &top, self.strategy) {
                let fuel = self.step_limit.unwrap_or(u64::MAX >> 1);
                let written = |rt: &mut fixpt_runtime::Runtime, clo| {
                    // The runner compiles to machine code first, and counts
                    // that as compiling; the rest is the run.
                    let (start, compiled) = (std::time::Instant::now(), rt.compile_nanos);
                    let ran = run(rt, clo, fuel);
                    rt.run_nanos += (start.elapsed().as_nanos() as u64).saturating_sub(rt.compile_nanos - compiled);
                    match ran {
                        NativeRun::Ran(v) => Ok(v.map(|v| fixpt_runtime::write_value_fx26(&rt.heap, v))),
                        NativeRun::Declined(why) => Err(why),
                    }
                };
                match self.with_native_thunk(&Exp::Form(form.clone()), written)? {
                    Ok(Ok(value)) => {
                        return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value: value.map(Some) });
                    }
                    Ok(Err(why)) => note = format!("; not in the native convention yet, so run as cellular code: {why}\n"),
                    Err(why) => note = format!("; not compiled as a procedure: {why}\n"),
                }
            }
            // A definition, in the native convention: its global made, and
            // filled with its value, computed as an expression is. Not a
            // datatype's constructor, which sees inside its type by its
            // name (`Checker::inside`), as an expression has none: it runs
            // as a definition, below, compiled after.
            if let (Some(run), Top::Define { name, assigns, exp, .. }, Strategy::Cellular) = (self.native_runner, &top, self.strategy)
                && self.checker.saw_inside != Some(*name)
                && let Some((ty, init)) = checking(&mut self.checker, &mut self.scheme, |c| definition_init(form, c, *name))
            {
                if *assigns {
                    self.keep_global(*name)?;
                }
                let name = self.checker.interner.name(*name).to_string();
                // Checked against the type the definition says, if it says
                // one: a `lambda`'s parameters may be typed only by it.
                let built_in = match ty {
                    None => checking(&mut self.checker, &mut self.scheme, |c| built_in_load(&init, c))?,
                    Some(_) => None,
                };
                let init = match (ty, &built_in) {
                    (Some(t), _) => Exp::Form(checking(&mut self.checker, &mut self.scheme, |c| c.the_form(&t, &init))),
                    (None, Some(b)) => Exp::Text(b.text.clone()),
                    (None, None) => Exp::Form(init.clone()),
                };
                // A module file built in, as its text: seen as built in.
                if built_in.is_some() {
                    self.check_built_in(true)?;
                }
                let lambda = Self::names_its_word(&self.checker, *exp);
                let in_file = built_in.as_ref().map(|b| (b, form.span()));
                let defined = self.native_define(&name, form, &init, lambda, run, in_file);
                if built_in.is_some() {
                    self.check_built_in(false)?;
                }
                match defined? {
                    Ok(()) => return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value: Ok(None) }),
                    Err(NativeRun::Ran(Err(e))) => return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value: Err(e) }),
                    Err(NativeRun::Declined(why)) => note = format!("; not in the native convention yet, so `{name}` runs as cellular code: {why}\n"),
                    Err(NativeRun::Ran(Ok(_))) => unreachable!("a value is stored"),
                }
                // Its global, made, the one the cellular code fills: one
                // global for the definition, as code linked to it before it
                // was defined expects (`splice_program`).
                let n = self.checker.interner.intern(&name);
                self.keep_global(n)?;
            }
            let forms = Input::Forms(std::slice::from_ref(form));
            let (out, words) = match self.strategy {
                Strategy::Evaluate => (self.eval_form(forms)?, None),
                _ => self.compile_form_showing(forms, self.show_words)?,
            };
            // A form is compiled with every definition before it, so only
            // the words not shown before are this form's.
            let code = match words {
                Some(w) => Made::Words(
                        w
                        .split_inclusive('\n')
                        .fold(Vec::<String>::new(), |mut blocks, line| {
                            match blocks.last_mut() {
                                Some(b) if !line.starts_with("word ") => b.push_str(line),
                                _ => blocks.push(line.to_string()),
                            }
                            blocks
                        })
                        .into_iter()
                        .filter(|b| self.words_shown.insert(b.clone()))
                        .collect::<String>()
                        .trim_matches('\n')
                        .to_string(),
                ),
                None => Made::Scheme(code),
            };
            let value = match out.strip_prefix("!! ") {
                Some(e) => Err(e.to_string()),
                None if matches!(top, Top::Exp(_)) => Ok(Some(out)),
                None => Ok(None),
            };
            // In the native convention, a definition run so has its
            // procedures compiled after, as it made them: each global that
            // holds a cellular closure then holds a native one.
            let names = match &top {
                Top::Define { name, .. } => vec![*name],
                Top::DefineRec { bindings, .. } => bindings.iter().map(|b| b.0).collect(),
                _ => Vec::new(),
            };
            if let (Some(compile), Ok(_), false) = (self.native_compiler, &value, names.is_empty()) {
                let (mut why, mut compiled) = (Vec::new(), false);
                for n in names {
                    match self.compile_global_natively(n, compile)? {
                        Ok(c) => compiled |= c,
                        Err(w) => why.push(format!("`{}` runs as cellular code: {w}", self.checker.interner.name(n))),
                    }
                }
                // Why its procedures stay cellular code, if they do: why they
                // were not compiled after; else why the definition ran so,
                // unless its procedure was compiled after (a module's
                // members, which nothing compiles after, stay so).
                if !why.is_empty() {
                    note = format!("; not in the native convention yet, so {}\n", why.join("; "));
                } else if compiled {
                    note.clear();
                }
            }
            return Ok(Outcome { top, code, printed: note, value });
        }
        if code.is_empty() {
            return Ok(Outcome { top, code: Made::Nothing, printed: String::new(), value: Ok(None) });
        }
        let is_define = matches!(top, Top::Define { .. } | Top::DefineRec { .. });
        let (printed, value) = self.lowered().scope(|s| {
            // The lowered Scheme's own compiling, quick, is counted as run.
            let start = std::time::Instant::now();
            let _phase = fixpt_memmgmt::phases::enter("run:scheme-vm");
            s.bare_failures = true;
            let forms = code.syntax(s.runtime_unrooted(), "<fx26>");
            let (printed, result) = s.eval_forms_capturing(&forms);
            s.bare_failures = false;
            s.runtime_unrooted().run_nanos += start.elapsed().as_nanos() as u64;
            let value = match result {
                Ok(_) if is_define => Ok(None),
                Ok(v) => Ok(Some(s.write(v))),
                Err(fixpt_scheme::SessionError::Raised(m)) => Err(lowered_failure(m)),
                Err(e) => Err(e.to_string()),
            };
            (printed, value)
        });
        Ok(Outcome { top, code: Made::Scheme(code), printed, value })
    }

    /// Whether a load reads a fresh `.fasl` (`fasls`): only compiled code
    /// is kept in one, so not where the lowering or the evaluator runs.
    fn reads_fasls(&self) -> bool {
        self.fasls && self.strategy == Strategy::Cellular
    }

    /// The hidden global `name` of a load read from `.fasl` file `fasl`
    /// defined, as `form` (`(define §shared:key (%loaded …))`) says: checked
    /// by the checker written in FX-26 as the next form, as the Rust
    /// checker checked it, its global made by the compiler written in
    /// FX-26, and given the value kept, linked to this session (`crate::fasl`):
    /// each global its code names, this session's of that name (as the
    /// compiler would find it, compiling the file now); each file the file
    /// loads, its load here. Nothing of the file is compiled or run.
    fn fasl_define(&mut self, name: Sym, form: &Form, fasl: &std::path::Path) -> R<Result<Option<String>, String>> {
        self.own_pieces()?;
        let standard = self.next_standard()?;
        self.handing(std::slice::from_ref(form), |s, given| s.released(|s| s.fasl_define_in(standard, name, given, fasl)))
    }

    fn fasl_define_in(&mut self, standard: Option<fixpt_scheme::Handle>, name: Sym, given: crate::syn::Given<'_>, fasl: &std::path::Path) -> R<Result<Option<String>, String>> {
        let shown = self.checker.interner.name(name).to_string();
        let mut state = self.read_state(&standard);
        // The members it keeps to be inlined, the module its load binds as
        // `§fasl-inlines`, kept by the compiler (`compile-note-loaded!`).
        let checked = crate::syn::check_only_noting(&mut self.scheme, standard, &mut state, FileId(0), given, "compile-note-loaded!")?;
        self.keep_state(state);
        if let Err(why) = checked {
            return Err(FxError::at(Span::new(FileId(0), 0, 0), format!("the checkers disagree: the Rust checker takes `{shown}`'s definition, and the one written in FX-26 refuses it: {why}")));
        }
        self.own_begun = true;
        let fail = |e: String| FxError::at(Span::new(FileId(0), 0, 0), format!("`{}`: {e}", fasl.display()));
        let bytes = crate::reads::map(fasl).map_err(|e| fail(e.to_string()))?;
        let (header, image) = crate::fasl::Header::read(&bytes).map_err(fail)?;
        // Spliced into the heap (`TODO.md` §160 item 5), unless
        // `FIXPT_IMAGE_COPY` asks for it read into a heap of its own and
        // copied in as a graph, as before: for debugging.
        let read = match std::env::var_os("FIXPT_IMAGE_COPY") {
            Some(_) => Some(crate::fasl::read_image(image, &header.globals).map_err(fail)?),
            None => None,
        };
        let img = match read {
            Some(_) => None,
            None => Some(fixpt_heap::image::parts(image, false).map_err(|e| fail(format!("its image: {e:?}")))?),
        };
        let links = match (&read, &img) {
            (Some((_, _, links, _)), _) => links.clone(),
            (None, Some(img)) => {
                let root = *img.roots.first().ok_or_else(|| fail("its image has no root".into()))?;
                if !root.is_pair() || !img.cdr(root).is_pair() {
                    return Err(fail("its image's root is not a list of three".into()));
                }
                crate::fasl::read_links(img.car(img.cdr(root)), |v| img.car(v), |v| img.cdr(v), &header.globals).map_err(fail)?
            }
            (None, None) => unreachable!("read or spliced"),
        };
        let deps: Vec<Sym> = self.checker.shared_files.get(&name).map(|f| f.deps.iter().map(|d| d.2).collect()).unwrap_or_default();
        // What each link is here, held while the value is copied in; the
        // native adapter's, this heap's, found as it is copied.
        let mut found = Vec::new();
        let mut adapters = Vec::new();
        let mut keywords = Vec::new();
        for (p, link) in links {
            let (global, route): (String, Option<Vec<usize>>) = match link {
                crate::fasl::Link::Adapter => {
                    adapters.push(p);
                    continue;
                }
                crate::fasl::Link::Keyword(n) => {
                    keywords.push((p, n));
                    continue;
                }
                crate::fasl::Link::Global(n) => (n, None),
                crate::fasl::Link::DepCell(i) | crate::fasl::Link::DepValue(i) | crate::fasl::Link::DepPart(i, _) => {
                    let Some(d) = deps.get(i) else { return Ok(Err(fail(format!("it names its load {i}, which it has not")).message.into())) };
                    let route = match &link {
                        crate::fasl::Link::DepValue(_) => Some(Vec::new()),
                        crate::fasl::Link::DepPart(_, r) => Some(r.clone()),
                        _ => None,
                    };
                    (self.checker.interner.name(*d).to_string(), route)
                }
            };
            let Some(cell) = self.global_cell(&global)? else { return Ok(Err(fail(format!("it names `{global}`, which is not defined here")).message.into())) };
            // A load's value, or a part of it by its route (`fasl::dep_parts`).
            let h = match route {
                None => cell,
                Some(route) => {
                    let mut missing = false;
                    let h = self.scheme.make(|m| {
                        let c = m.get(cell);
                        let heap = m.heap();
                        let v = heap.bloblet_slot(c, GLOBAL_VALUE);
                        crate::fasl::part_at(heap, v, &route).unwrap_or_else(|| {
                            missing = true;
                            fixpt_heap::Value::FALSE
                        })
                    });
                    if missing {
                        return Ok(Err(fail(format!("it names a part of `{global}` that it has not")).message.into()));
                    }
                    h
                }
            };
            found.push((p, h));
        }
        let stamp = self.checker.shared_files.get(&name).map_or(0, |f| stamp_fixnum(f.stamp));
        let sym = self.scheme.make(|m| m.heap().intern(&shown));
        let cell = crate::entries::call(&mut self.scheme, "compile-new-global", &[sym]).map_err(|e| fail(e.to_string()))?;
        // Its native code as it was kept: nothing compiled here. Of cellular
        // words alone, the closures that were native compiled natively, as
        // they are made when the file is (`crate::fasl::native_procedures`).
        let adapter = self.native_keeping.map(|k| k.adapter_code);
        let compile = self.native_compiler.filter(|_| self.native_convention);
        let mut why = None;
        self.scheme.make(|m| {
            let mut given: fixpt_hash::HashMap<u64, fixpt_heap::Value> = found.iter().map(|(p, h)| (p.raw(), m.get(*h))).collect();
            let g = m.get(cell);
            let heap = m.heap();
            // Each keyword this heap's of its name.
            for (p, n) in &keywords {
                let sym = heap.intern(n);
                given.insert(p.raw(), heap.make_keyword(sym));
            }
            if !adapters.is_empty() {
                match adapter.map(|a| a(heap)) {
                    Some(Ok(a)) => given.extend(adapters.iter().map(|p| (p.raw(), a))),
                    _ => {
                        why = Some("it holds native code's adapter, and this session makes none".to_string());
                        return fixpt_heap::Value::FALSE;
                    }
                }
            }
            // Its value, and the closures that were native, as this heap's.
            let (copy, natives): (fixpt_heap::Value, fixpt_hash::HashSet<u64>) = match (&read, &img) {
                (Some((from, value, _, natives)), _) => {
                    let (copy, made) = heap.copy_graph_with(from, *value, |_| false, &given);
                    (copy, natives.iter().filter_map(|n| made.get(&n.raw()).map(|v| v.raw())).collect())
                }
                (None, Some(img)) => {
                    let given: Vec<(fixpt_heap::Value, fixpt_heap::Value)> = given.iter().map(|(&k, &v)| (fixpt_heap::Value::from_raw(k), v)).collect();
                    let root = match heap.splice_image(img, &given) {
                        Ok(roots) => roots[0],
                        Err(e) => {
                            why = Some(format!("its image cannot be put in: {e}"));
                            return fixpt_heap::Value::FALSE;
                        }
                    };
                    (heap.car(root), list(heap, heap.cdr(heap.cdr(root))).iter().map(|v| v.raw()).collect())
                }
                (None, None) => unreachable!("read or spliced"),
            };
            let copy = match compile {
                Some(c) if !natives.is_empty() => crate::fasl::native_procedures(heap, copy, c, &natives),
                _ => copy,
            };
            heap.set_bloblet_slot(g, GLOBAL_VALUE, copy);
            // Its definition's stamp, as its load from source leaves it
            // (`definition_stamps`), which the guards test.
            heap.set_bloblet_slot(g, fixpt_heap::layout::cellular::GLOBAL_WRITES, fixpt_heap::Value::fixnum(stamp));
            fixpt_heap::Value::FALSE
        });
        if let Some(why) = why {
            return Ok(Err(fail(why).message.into()));
        }
        Ok(Ok(None))
    }

    /// Global `name`'s cell, the newest, as the compiler written in FX-26
    /// finds it (`compile-global-cell`); none if it has none.
    fn global_cell(&mut self, name: &str) -> R<Option<fixpt_scheme::Handle>> {
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        let sym = self.scheme.make(|m| m.heap().intern(name));
        let cells = crate::entries::call(&mut self.scheme, "compile-global-cell", &[sym]).map_err(fail)?;
        let mut found = false;
        let g = self.scheme.make(|m| {
            let cells = m.get(cells);
            found = cells.is_pair();
            if found { m.heap().car(cells) } else { fixpt_heap::Value::FALSE }
        });
        Ok(found.then_some(g))
    }

    /// The file at `path` (from the program's directory, as a load's)
    /// compiled to a `.fasl` beside it (`docs/research/fasl.md`): as a
    /// program's file if `program`; else as a module file, or, if it is none
    /// (its making is not pure, say), a program's, and why it was no module
    /// file then said (a note, `fasl_notes`: Heist's report, 2026-12-16, of
    /// a fault of the front end's that this hid). `fixpt compile-file`, the
    /// REPL's `,compile-file` and a program's `(compile-file "path")`.
    pub fn compile_file(&mut self, path: &str, program: bool) -> Result<std::path::PathBuf, String> {
        if program {
            return self.compile_program_file(path);
        }
        self.compile_module_file(path).or_else(|module| {
            let made = self.compile_program_file(path).map_err(|p| format!("{module}\n  and as a program's file: {p}"))?;
            self.checker.fasl_notes.push(format!("`{path}` compiled as a program's file: as a module file, {module}"));
            Ok(made)
        })
    }

    /// The module file at `path` (from the program's directory, as a
    /// load's) compiled to a `.fasl` beside it (`docs/research/fasl.md`):
    /// loaded, as `(load-module "path")` loads it, or `(load-input "path")`
    /// a file of one expression; then the type its load was checked at,
    /// the files it loads, and its value kept (`crate::fasl::image`). The
    /// `.fasl` made, or why not.
    pub fn compile_module_file(&mut self, path: &str) -> Result<std::path::PathBuf, String> {
        if self.strategy != Strategy::Cellular {
            return Err("only compiled code is kept in a `.fasl`: not on rs-scheme-vm or fx-ast-eval".into());
        }
        let at = match &self.checker.base_dir {
            Some(d) if std::path::Path::new(path).is_relative() => d.join(path),
            _ => std::path::PathBuf::from(path),
        };
        if crate::built_in_module(path).is_some() {
            return Err(format!("`{path}` is built in"));
        }
        let text = std::fs::read_to_string(&at).map_err(|e| format!("cannot read `{path}`: {e}"))?;
        // A file of one expression, not an item, is a `load-input`'s.
        let one_exp = crate::heap_syn::aside(|names| -> Result<bool, String> {
            let forms = crate::heap_syn::read_syn_side(&text, names).map_err(|e| format!("in `{path}`: {}", e.message))?;
            Ok(matches!(&forms[..], [one] if !crate::parse::is_item_form(one, names)))
        })?;
        let loader = if one_exp { "load-input" } else { "load-module" };
        let load = format!("({loader} {})", crate::fasl::string_literal(path));
        let form = checking(&mut self.checker, &mut self.scheme, |c| c.read_in(FileId(0), &load)).map_err(|e| e.message)?;
        let out = self.untold(|s| s.run(&form[0])).map_err(|e| e.message)?;
        out.value?;
        self.write_module_fasl(path, &at, &text, one_exp, &crate::fasl::path_for(&at))
    }

    /// The `.fasl` of the module file at `at` (`path` as written, its text
    /// `text`, of one expression if `one_exp`), just loaded, written to
    /// `fasl` (`compile_module_file`): the `.fasl` made, or why not.
    fn write_module_fasl(&mut self, path: &str, at: &std::path::Path, text: &str, one_exp: bool, fasl: &std::path::Path) -> Result<std::path::PathBuf, String> {
        let input = one_exp || crate::parse::takes_modules_at(at, path);
        let key = format!("{}{}", if input { "input:" } else { "" }, at.display());
        let name = *self.checker.shared_loads.get(&key).ok_or_else(|| format!("`{path}` was not loaded"))?;
        let file = self.checker.shared_files.get(&name).cloned().ok_or_else(|| format!("`{path}` was not loaded"))?;
        // A maker's: its parameters as its source wrote them; else its type.
        // Either named by the standard type abbreviations it uses, as the
        // file sees them.
        self.checker.fasl_aliases_begin(self.checker.fasl_standard_aliases());
        // Its text read as it is, nothing expanded: the maker is its
        // parameters and the rest as written. Not read as a program's forms
        // are (`read_in`), which would define its macros at the session's
        // top level, for the next file compiled to see (TODO §294: a file's
        // own `iterate` taken for one of these, its read refused, and its
        // whole type written instead of its maker's).
        let made = match input {
            true => checking(&mut self.checker, &mut self.scheme, |c| {
                c.syn(|c| {
                    let forms = c.read_plain(text).ok()?;
                    let maker = if one_exp { forms.first().cloned() } else { c.modules_made(&forms) };
                    maker.map(Form::new)
                })
                .and_then(|m| c.fasl_made(name, &m))
                .unwrap_or_default()
            }),
            false => String::new(),
        };
        let ty = match made.is_empty() {
            true => self.checker.fasl_type(name).map_err(|e| format!("`{path}`'s type cannot be kept: {e}")),
            false => Ok(String::new()),
        };
        // Its members to be inlined where they are called (`fasl_inline.rs`),
        // their types named by the abbreviations too.
        let inlines = if made.is_empty() { checking(&mut self.checker, &mut self.scheme, |c| c.fasl_inlines(name)) } else { Vec::new() };
        let used = self.checker.fasl_aliases_end();
        let ty = ty?;
        let aliases = self.checker.fasl_alias_closure(used, &self.checker.fasl_standard_aliases());
        let mut deps = Vec::new();
        let mut dep_values = Vec::new();
        for (written, input, d) in &file.deps {
            let stamp = self.checker.shared_files.get(d).map_or(0, |f| f.stamp);
            deps.push(crate::fasl::Dep { path: written.clone(), input: *input, stamp });
            dep_values.push(self.checker.interner.name(*d).to_string());
        }
        let mut header = crate::fasl::Header {
            build: crate::fasl::build(),
            arch: std::env::consts::ARCH.to_string(),
            native: self.native_convention,
            cellular: self.fasl_cellular,
            kind: if input { crate::fasl::Kind::Input } else { crate::fasl::Kind::Module },
            source: file.source,
            stamp: file.stamp,
            deps,
            ty,
            made,
            defs: Vec::new(),
            aliases,
            reps: None,
            rep_aliases: Vec::new(),
            globals: Vec::new(),
            inlines,
        };
        let (image, globals) = self.released(|s| s.fasl_image(&name, &dep_values)).map_err(|e| format!("`{path}`'s value cannot be kept: {e}"))?;
        header.globals = globals;
        let tmp = fasl.with_extension(format!("fasl-tmp{}", std::process::id()));
        std::fs::write(&tmp, header.file(&image)).map_err(|e| format!("cannot write `{}`: {e}", tmp.display()))?;
        std::fs::rename(&tmp, fasl).map_err(|e| format!("cannot write `{}`: {e}", fasl.display()))?;
        Ok(fasl.to_path_buf())
    }

    /// Each module file built in (`fx26:…`) that a form just loaded from its
    /// source, not a `.fasl`, given one in the cache directory
    /// (`fasl::path_for_load`), which later runs read instead: a built-in
    /// has no directory for `fixpt compile-file` to write one in. Once a
    /// session each; any failure only means none.
    fn cache_built_ins(&mut self) {
        if !self.reads_fasls() {
            return;
        }
        let loaded: Vec<(String, std::path::PathBuf)> = self
            .checker
            .shared_files
            .values()
            .filter(|f| f.fasl.is_none() && self.shared_made.contains(&f.key))
            .map(|f| (f.key.strip_prefix("input:").unwrap_or(&f.key).to_string(), f.path.clone()))
            .filter(|(p, _)| crate::built_in_module(p).is_some() && !self.built_ins_cached.contains(p))
            .collect();
        for (path, at) in loaded {
            self.built_ins_cached.insert(path.clone());
            let (Some(text), Some(fasl)) = (crate::built_in_module(&path), crate::fasl::path_for_load(&at, &path, self.native_convention)) else { continue };
            if fasl.parent().is_some_and(|d| std::fs::create_dir_all(d).is_ok()) {
                let _ = self.write_module_fasl(&path, &at, text, false, &fasl);
            }
        }
    }

    /// Whether `effect` reads globals alone, each one whose definition ran
    /// (`program_ran`).
    fn only_reads_ran(&self, effect: &crate::ast::Effect) -> bool {
        use crate::ast::{Atom, Region};
        effect.0.iter().all(|a| matches!(a, Atom::Read(Region::Global(g)) if self.program_ran.contains(g)))
    }

    /// Definition `form`, checked by the checker written in FX-26 as the
    /// next form and its globals made, but not run: a program's file being
    /// compiled (`program_record`).
    fn declare_only(&mut self, form: &Form) -> R<()> {
        self.own_pieces()?;
        let standard = self.next_standard()?;
        let names = checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(form));
        self.handing(std::slice::from_ref(form), |s, given| s.released(|s| {
            let fail = |e: fixpt_scheme::SessionError| FxError::at(form.span(), e.to_string());
            let mut state = s.read_state(&standard);
            let checked = crate::syn::check_only(&mut s.scheme, standard, &mut state, FileId(0), given)?;
            s.keep_state(state);
            if let Err(why) = checked {
                return Err(FxError::at(form.span(), format!("the checkers disagree: the Rust checker takes this definition, and the one written in FX-26 refuses it: {why}")));
            }
            s.own_begun = true;
            for n in names {
                let shown = s.checker.interner.name(n).to_string();
                let sym = s.scheme.make(|m| m.heap().intern(&shown));
                crate::entries::call(&mut s.scheme, "compile-new-global", &[sym]).map_err(fail)?;
            }
            Ok(())
        }))
    }

    /// Program file `path`'s `.fasl`, if it is fresh for `forms`, the file's:
    /// made from this text, by this executable, for this architecture and
    /// convention; none of the names it defines from it defined here yet;
    /// and each global its definitions' code uses that the file does not
    /// define, here at the type it had (`fasl_program_type`), so that the
    /// code is right for it. Whole or not at all: its procedures were
    /// compiled together, a call of one maybe made in line in another's
    /// code. A stale one said (`fasl_notes`).
    fn program_fasl(&mut self, path: &std::path::Path, forms: &[Form]) -> Option<ProgramFasl> {
        let fasl = crate::fasl::path_for(path);
        let bytes = crate::reads::map(&fasl).ok()?;
        let stale = |s: &mut Self, why: &str| {
            s.checker.fasl_notes.push(format!("`{}` is stale ({why}): `{}` is run from its source", fasl.display(), path.display()));
            None
        };
        let (header, image) = match crate::fasl::Header::read(&bytes) {
            Ok(h) => h,
            Err(e) => return stale(self, &e),
        };
        if header.kind != crate::fasl::Kind::Program {
            // A module file's, for its loads: nothing to say here.
            return None;
        }
        let text = std::fs::read_to_string(path).ok()?;
        let why = if header.build != crate::fasl::build() {
            Some("another fixpt made it".to_string())
        } else if header.arch != std::env::consts::ARCH {
            Some(format!("it is for {}", header.arch))
        } else if header.native != self.native_convention {
            Some(if header.native { "it is for the native convention" } else { "it is for the cellular convention" }.to_string())
        } else if header.source != crate::fasl::digest(&text) {
            Some("its source changed".to_string())
        } else {
            None
        };
        if let Some(why) = why {
            return stale(self, &why);
        }
        // Each abbreviation it names what it was; one the file defines that
        // is not yet (it selects from a module a form loads, say), checked
        // when a definition that names it is declared (`run_program_def`).
        let own: Vec<Sym> = checking(&mut self.checker, &mut self.scheme, |c| c.type_abbreviations(forms)).into_iter().map(|(n, _)| n).collect();
        let mut later = fixpt_hash::HashMap::default();
        let names = self.checker.fasl_alias_names(&header.aliases);
        let changed = self.checker.with_fasl_selects(|c| {
            for (n, t, digest) in &header.aliases {
                let a = c.interner.intern(n);
                if c.fasl_alias_is(a, *digest) || c.fasl_alias_expansion(a, &names).map(|(t, _)| t).as_deref() == Some(t.as_str()) {
                    continue;
                }
                if !own.contains(&a) {
                    return Some(n.clone());
                }
                later.insert(n.clone(), t.clone());
            }
            None
        });
        if let Some(n) = changed {
            return stale(self, &format!("the type `{n}` is not what it was"));
        }
        let defined: fixpt_hash::HashSet<String> = checking(&mut self.checker, &mut self.scheme, |c| {
            forms.iter().flat_map(|f| c.defined_names(f)).map(|n| c.interner.name(n).to_string()).collect()
        });
        checking(&mut self.checker, &mut self.scheme, |c| {
            let aliases = c.fasl_allowed_aliases(forms);
            c.fasl_aliases_begin(aliases)
        });
        let stale_use = self.stale_use(&header.defs, &defined);
        self.checker.fasl_aliases_end();
        if let Some(why) = stale_use {
            return stale(self, &why);
        }
        for d in &header.defs {
            let n = self.checker.interner.intern(&d.name);
            if d.form >= forms.len() || !checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(&forms[d.form])).contains(&n) {
                return stale(self, &format!("its definition of `{}` is not its form's", d.name));
            }
            if self.checker.global_type(n).is_some() {
                return stale(self, &format!("`{}` is defined here already", d.name));
            }
        }
        let spliced = match std::env::var_os("FIXPT_IMAGE_COPY") {
            None => self.splice_program(image, &header.globals, forms, &header.defs),
            Some(_) => Ok(None),
        };
        let image = match spliced {
            Ok(Some(values)) => ProgramImage::Spliced(values),
            Ok(None) => {
                let (heap, value, links, natives) = match crate::fasl::read_image(image, &header.globals) {
                    Ok(r) => r,
                    Err(e) => return stale(self, &e),
                };
                let mut values = Vec::new();
                let mut l = value;
                while l.is_pair() {
                    values.push(heap.car(l));
                    l = heap.cdr(l);
                }
                if values.len() != header.defs.len() {
                    return stale(self, "its image is not its definitions'");
                }
                let links = links.into_iter().map(|(p, l)| (p.raw(), l)).collect();
                ProgramImage::Read { heap, values, links, natives }
            }
            Err(e) => return stale(self, &e),
        };
        if std::env::var_os("FIXPT_FASL_SAY").is_some() {
            self.checker.fasl_notes.push(format!("`{}` is read from `{}`", path.display(), fasl.display()));
        }
        let mut defs: fixpt_hash::HashMap<usize, Vec<(crate::fasl::Def, usize)>> = fixpt_hash::HashMap::default();
        for (i, d) in header.defs.into_iter().enumerate() {
            defs.entry(d.form).or_default().push((d, i));
        }
        let (unsure, broken) = Default::default();
        Some(ProgramFasl { defs, image, unsure, broken, later: std::cell::RefCell::new(later), alias_names: names, reps: header.reps.clone(), rep_aliases: header.rep_aliases.clone(), alias_digests: header.aliases.iter().map(|(n, _, d)| (n.clone(), *d)).collect(), rust_rep: Default::default(), alias_types: Default::default(), fx_types: Default::default() })
    }

    /// A program's `.fasl`'s image `image` spliced into this session's
    /// heap (`TODO.md` §160 item 5), each of its values, one each of
    /// `defs`, linked as it is when its definition runs, its closures that
    /// were native made so: a vector of them. Each global it names
    /// (`globals`) that is here already, that one; one that `forms`, the
    /// file's, define, made ahead, for its definition to take
    /// (`compile-adopt-globals!`), whether it is read from the `.fasl` or
    /// run from its source; the compiler written in FX-26 says whether a
    /// global is made for one of them after (`compile-adopt-broken?`). None
    /// if a link cannot be known before its definition runs (a global
    /// neither here nor the file's, defined by an `include`, say), for the
    /// copy as each runs.
    fn splice_program(&mut self, image: &[u8], globals: &[String], forms: &[Form], defs: &[crate::fasl::Def]) -> Result<Option<fixpt_scheme::Handle>, String> {
        let img = fixpt_heap::image::parts(image, false).map_err(|e| format!("its image: {e:?}"))?;
        let root = *img.roots.first().ok_or("its image has no root")?;
        if !root.is_pair() || !img.cdr(root).is_pair() {
            return Err("its image's root is not a list of three".into());
        }
        let mut n = 0;
        let mut l = img.car(root);
        while l.is_pair() {
            n += 1;
            l = img.cdr(l);
        }
        if n != defs.len() {
            return Err("its image is not its definitions'".into());
        }
        let links = crate::fasl::read_links(img.car(img.cdr(root)), |v| img.car(v), |v| img.cdr(v), globals)?;
        let defined: fixpt_hash::HashSet<Sym> = forms.iter().flat_map(|f| checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(f))).collect();
        self.own_pieces().map_err(|e| e.message)?;
        // Made first, to outlast the handles made meanwhile.
        let values = self.scheme.make(|_| fixpt_heap::Value::FALSE);
        let mark = self.scheme.root_mark();
        let r = self.splice_program_in(&img, &links, &defined, values);
        self.scheme.release_to(mark);
        if !matches!(r, Ok(true)) {
            self.scheme.replace(values, |_| fixpt_heap::Value::FALSE);
            self.adopt_none().map_err(|e| e.message)?;
        }
        Ok(r?.then_some(values))
    }

    /// The globals made ahead for a program's `.fasl` and not taken let
    /// go, and none watched (`compile-adopt-globals!`).
    fn adopt_none(&mut self) -> R<()> {
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        self.released(|s| {
            let none = s.scheme.make(|_| fixpt_heap::Value::NULL);
            crate::entries::call(&mut s.scheme, "compile-adopt-globals!", &[none, none]).map_err(fail).map(|_| ())
        })
    }

    /// Whether a global was made, since a program's `.fasl` was spliced, for
    /// a name its code links to, not the one it links to
    /// (`compile-adopt-broken?`).
    fn adopt_broken(&mut self) -> R<bool> {
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        self.released(|s| {
            let b = crate::entries::call(&mut s.scheme, "compile-adopt-broken?", &[]).map_err(fail)?;
            Ok(s.scheme.view(|v| !v.get(b).is_false()))
        })
    }

    fn splice_program_in(&mut self, img: &fixpt_heap::image::Parts, links: &[(fixpt_heap::Value, crate::fasl::Link)], defined: &fixpt_hash::HashSet<Sym>, values: fixpt_scheme::Handle) -> Result<bool, String> {
        let sfail = |e: fixpt_scheme::SessionError| e.to_string();
        // Each global named: here, or made ahead.
        let (mut here, mut ahead): (Vec<(String, fixpt_scheme::Handle)>, Vec<String>) = Default::default();
        for (_, link) in links {
            let crate::fasl::Link::Global(n) = link else { continue };
            if here.iter().any(|(m, _)| m == n) || ahead.contains(n) {
                continue;
            }
            match self.global_cell(n).map_err(|e| e.message)? {
                Some(c) => here.push((n.clone(), c)),
                None if defined.contains(&self.checker.interner.intern(n)) => ahead.push(n.clone()),
                None => return Ok(false),
            }
        }
        let syms = |s: &mut Self, ns: Vec<&str>| s.scheme.make(|m| ns.iter().rev().fold(fixpt_heap::Value::NULL, |l, n| { let sym = m.heap().intern(n); m.heap().cons(sym, l) }));
        let (ns, watch) = (syms(self, ahead.iter().map(|n| n.as_str()).collect()), syms(self, here.iter().map(|(n, _)| n.as_str()).collect()));
        let made = crate::entries::call(&mut self.scheme, "compile-adopt-globals!", &[ns, watch]).map_err(sfail)?;
        let adapter = self.native_keeping.map(|k| k.adapter_code);
        let compile = self.native_compiler.filter(|_| self.native_convention);
        let mut why = None;
        self.scheme.replace(values, |m| {
            let mut cells: fixpt_hash::HashMap<&str, fixpt_heap::Value> = here.iter().map(|(n, c)| (n.as_str(), m.get(*c))).collect();
            let mut l = m.get(made);
            let heap = m.heap();
            for n in &ahead {
                cells.insert(n, heap.car(l));
                l = heap.cdr(l);
            }
            let mut given = Vec::new();
            for (p, link) in links {
                let v = match link {
                    crate::fasl::Link::Global(n) => cells[n.as_str()],
                    crate::fasl::Link::Keyword(n) => {
                        let sym = heap.intern(n);
                        heap.make_keyword(sym)
                    }
                    crate::fasl::Link::Adapter => match adapter.map(|a| a(heap)) {
                        Some(Ok(a)) => a,
                        _ => {
                            why = Some("it holds native code's adapter, and this session makes none".to_string());
                            return fixpt_heap::Value::FALSE;
                        }
                    },
                    crate::fasl::Link::DepCell(_) | crate::fasl::Link::DepValue(_) | crate::fasl::Link::DepPart(..) => {
                        why = Some("it links to a file's load".to_string());
                        return fixpt_heap::Value::FALSE;
                    }
                };
                given.push((*p, v));
            }
            let root = match heap.splice_image(img, &given) {
                Ok(roots) => roots[0],
                Err(e) => {
                    why = Some(format!("its image cannot be put in: {e}"));
                    return fixpt_heap::Value::FALSE;
                }
            };
            // Its closures that were native, made so, linked first.
            let (mut vs, natives) = (heap.car(root), list(heap, heap.cdr(heap.cdr(root))));
            if let Some(c) = compile.filter(|_| !natives.is_empty()) {
                vs = crate::fasl::native_procedures(heap, vs, c, &natives.iter().map(|v| v.raw()).collect());
            }
            let vs = list(heap, vs);
            heap.vector_from(&vs)
        });
        match why {
            Some(why) => Err(why),
            None => Ok(true),
        }
    }

    /// Why `defs`' code is not right here, if it is not: a global it uses,
    /// not one the file defines (`defined`), not here, or not at the type
    /// it had: its digest first (`fasl_use_digest`), each global's once;
    /// where that differs, printed as `fasl_program_type` prints it.
    fn stale_use(&mut self, defs: &[crate::fasl::Def], defined: &fixpt_hash::HashSet<String>) -> Option<String> {
        self.checker.with_fasl_selects(|c| Self::stale_use_in(c, defs, defined))
    }

    fn stale_use_in(checker: &mut Checker, defs: &[crate::fasl::Def], defined: &fixpt_hash::HashSet<String>) -> Option<String> {
        let mut digests: fixpt_hash::HashMap<crate::ast::TyId, u64> = fixpt_hash::HashMap::default();
        for d in defs {
            for (u, t, digest) in &d.uses {
                if defined.contains(u) {
                    continue;
                }
                let un = checker.interner.intern(u);
                let Some(g) = checker.global_type(un) else {
                    return Some(format!("`{}` uses `{u}`, which is not here", d.name));
                };
                if *digests.entry(g).or_insert_with(|| checker.fasl_use_digest(g)) == *digest {
                    continue;
                }
                if checker.fasl_program_type(g).as_deref() != Ok(t.as_str()) {
                    return Some(format!("`{}` uses `{u}`, which is not here at the type it was", d.name));
                }
            }
        }
        None
    }

    /// `form`, a program's definition of a procedure, read from its `.fasl`
    /// (`program_fasl`): checked, by both checkers, as `(define name T
    /// §fasl-value)` (`fasl_value_at`), then made what `form` would have
    /// made of it for a redefinition (`Checker::fasl_defined`); its global
    /// given the value kept: spliced and linked already (`splice_program`),
    /// its global the one made ahead for it, if code names it; or copied
    /// in, linked to the globals here by name, its procedures compiled
    /// natively in the native convention. From its source if a global its
    /// code was linked to has been made again since.
    fn run_program_def(&mut self, form: &Form, group: &[(crate::fasl::Def, usize)], p: &ProgramFasl) -> R<Outcome> {
        let fail = |m: String| FxError::at(form.span(), m);
        // Spliced, the globals its code links to still those, or this form
        // and those after run from their source.
        if matches!(p.image, ProgramImage::Spliced(_)) && p.unsure.replace(false) && !p.broken.get() && self.adopt_broken()? {
            self.checker.fasl_notes.push(format!("a global its code links to is defined again: `{}` and the definitions after are run from their source", group[0].0.name));
            p.broken.set(true);
        }
        if p.broken.get() {
            return self.run_each(form).and_then(|mut v| v.pop().ok_or_else(|| fail("a definition".into())));
        }
        // The file's own abbreviations it names that were not yet when the
        // `.fasl` was read: what they were, or the form runs from its source.
        for t in group.iter().flat_map(|(d, _)| &d.types) {
            let Some(was) = p.later.borrow().get(t).cloned() else { continue };
            let a = self.checker.interner.intern(t);
            if self.checker.fasl_alias_expansion(a, &p.alias_names).map(|(t, _)| t).as_deref() != Some(was.as_str()) {
                self.checker.fasl_notes.push(format!("the type `{t}` is not what it was: `{}` is run from its source", group[0].0.name));
                p.unsure.set(true);
                return self.run_each(form).and_then(|mut v| v.pop().ok_or_else(|| fail("a definition".into())));
            }
            p.later.borrow_mut().remove(t);
        }
        let text = match &group[..] {
            [(d, _)] if !d.rec => format!("(define {} {} {})", d.name, d.ty, d.init),
            _ => format!("(define-rec {})", group.iter().map(|(d, _)| format!("({} {} {})", d.name, d.ty, d.init)).collect::<Vec<_>>().join(" ")),
        };
        // By rep where each of the group has a type in the file's rep, which
        // imports here, at its first definition, finding the generative
        // types it names (`docs/research/heap-types.md`, step 5): its type
        // named `§fasl-type-k`, not read again.
        if p.rust_rep.borrow().is_none() {
            let rep = p.reps.as_ref().and_then(|b| fixpt_reps::binary::decode(b, fixpt_reps::heap::validate_all()).ok());
            *p.rust_rep.borrow_mut() = Some(rep);
        }
        // With `FIXPT_FASL_VERIFY` set, what the `.fasl` keeps is not
        // trusted: its definitions checked by their text, and the stamps
        // made as a run from source makes them, compared with its own.
        let verify = std::env::var_os("FIXPT_FASL_VERIFY").is_some();
        let places: Option<Vec<usize>> = group.iter().map(|(d, _)| d.rep_at).collect::<Option<_>>().filter(|_| !verify);
        // Each its type's part of the file's rep, given the abbreviations its
        // type names (`Def::types`) where they mean what they meant: as its
        // text, read, would be.
        let held = p.rust_rep.borrow();
        let imported: Option<Vec<crate::ast::TyId>> = match (held.as_ref().and_then(Option::as_ref), &places) {
            (Some(rep), Some(at)) => group
                .iter()
                .zip(at)
                .map(|((d, _), i)| {
                    let seeds = self.fasl_seeds(p, &d.types);
                    self.checker.import_rep_part(rep, *i, &seeds).ok()
                })
                .collect(),
            _ => None,
        };
        drop(held);
        let named: Vec<String> = match &imported {
            Some(_) => (0..group.len()).map(|k| format!("§fasl-type-{k}")).collect(),
            None => Vec::new(),
        };
        let named_text = match &group[..] {
            _ if named.is_empty() => text.clone(),
            [(d, _)] if !d.rec => format!("(define {} {} {})", d.name, named[0], d.init),
            _ => format!("(define-rec {})", group.iter().zip(&named).map(|((d, _), n)| format!("({} {n} {})", d.name, d.init)).collect::<Vec<_>>().join(" ")),
        };
        let depth = self.checker.dscope.len();
        for (n, t) in named.iter().zip(imported.iter().flatten()) {
            let n = self.checker.interner.intern(n);
            self.checker.dscope.push((n, crate::parse::DScope::Rec(*t)));
        }
        // The front end's own text (`kept_binding`'s, `§fasl-value`).
        let decl = checking(&mut self.checker, &mut self.scheme, |c| c.read_own_in(form.span().file, &named_text));
        let done = decl.and_then(|mut d| d.pop().ok_or_else(|| fail("a definition".into()))).and_then(|decl| checking(&mut self.checker, &mut self.scheme, |c| c.top_defining(&decl)));
        self.checker.dscope.truncate(depth);
        let done = done?;
        // The form, copied once for the group, as its run from source keeps it.
        let kept = form.clone();
        for (d, _) in group {
            let name = self.checker.interner.intern(&d.name);
            let uses = d.uses.iter().map(|(u, _, _)| self.checker.interner.intern(u)).collect();
            self.checker.fasl_defined(name, kept.clone(), uses);
        }
        let top = done.run.into_iter().next().map(|(t, _)| t).ok_or_else(|| fail("a definition".into()))?;
        // Each its definition's stamp, as its run from source leaves it: from
        // the digests the `.fasl` keeps, which its stamps vouch for.
        let kept_parts: Option<Vec<(u64, u64)>> = group.iter().map(|(d, _)| d.stamp_parts).collect();
        let kept: Option<Vec<i64>> = match (kept_parts, self.stamped_effect(&top)) {
            (Some(parts), Some(effect)) => Some(
                group
                    .iter()
                    .zip(parts)
                    .map(|((d, _), (text, digest))| {
                        let n = self.checker.interner.intern(&d.name);
                        self.stamp_of(n, text, digest, effect.as_ref())
                    })
                    .collect(),
            ),
            _ => None,
        };
        let stamps: Vec<i64> = match kept {
            Some(kept) if !verify => kept,
            kept => {
                let all = self.definition_stamps(&top, form);
                let made: Vec<i64> = group.iter().map(|(d, _)| { let n = self.checker.interner.intern(&d.name); all.iter().find(|(m, _)| *m == n).map_or(0, |(_, s)| *s) }).collect();
                if kept.is_some_and(|k| k != made) {
                    return Err(fail(format!("`FIXPT_FASL_VERIFY`: `{}`'s stamp is not what its `.fasl` keeps", group[0].0.name)));
                }
                made
            }
        };
        self.own_pieces()?;
        let standard = self.next_standard()?;
        let value = self.released(|s| -> R<String> {
            let sfail = |e: fixpt_scheme::SessionError| FxError::at(form.span(), e.to_string());
            // The checker written in FX-26 likewise, by rep where it can be
            // (it takes more forms, not a program's first), else by text.
            if standard.is_none() && !named.is_empty() {
                s.fasl_fx_types(p);
            }
            let ids: Option<Vec<i64>> = match (&*p.fx_types.borrow(), &places) {
                (Some(Some(ids)), Some(at)) if !named.is_empty() => at.iter().map(|i| ids.get(*i).copied()).collect(),
                _ => None,
            };
            let by_rep = match (&standard, ids) {
                (None, Some(ids)) => {
                    let typed: Vec<(String, i64)> = named.iter().cloned().zip(ids).collect();
                    let named_text = format!("{named_text}\n");
                    let mut state = s.read_state(&standard);
                    let checked = crate::syn::check_only_typed(&mut s.scheme, &mut state, FileId(0), &named_text, &typed)?;
                    s.keep_state(state);
                    checked
                }
                _ => Err(String::new()),
            };
            let checked = match by_rep {
                Ok(()) => Ok(()),
                Err(_) => {
                    let text = format!("{text}\n");
                    let mut state = s.read_state(&standard);
                    // The front end's own text, which loads nothing (`kept_binding`).
                    let given = crate::syn::Given::Text(&text, 0);
                    let checked = crate::heap_syn::own_texts(|| crate::syn::told_own(&mut s.scheme, |sc| crate::syn::check_only(sc, standard, &mut state, FileId(0), given)))?;
                    s.keep_state(state);
                    checked
                }
            };
            if let Err(why) = checked {
                return Err(fail(format!("the checkers disagree: the Rust checker takes `{}`'s definition, and the one written in FX-26 refuses it: {why}", group[0].0.name)));
            }
            s.own_begun = true;
            let mut cells = Vec::new();
            for (d, _) in group {
                let sym = s.scheme.make(|m| m.heap().intern(&d.name));
                cells.push(crate::entries::call(&mut s.scheme, "compile-new-global", &[sym]).map_err(sfail)?);
            }
            // What the definition said where it was made, said again.
            let said = group.iter().flat_map(|(d, _)| d.said.iter()).map(|l| format!("{l}\n")).collect();
            let (from, values, links, natives) = match &p.image {
                // Linked already, their globals those made ahead.
                ProgramImage::Spliced(values) => {
                    s.scheme.make(|m| {
                        let vs = m.get(*values);
                        let gs: Vec<fixpt_heap::Value> = cells.iter().map(|c| m.get(*c)).collect();
                        let heap = m.heap();
                        for (((_, at), g), stamp) in group.iter().zip(gs).zip(&stamps) {
                            let v = heap.obj_ref(vs, *at);
                            heap.set_bloblet_slot(g, GLOBAL_VALUE, v);
                            heap.set_bloblet_slot(g, fixpt_heap::layout::cellular::GLOBAL_WRITES, fixpt_heap::Value::fixnum(*stamp));
                        }
                        fixpt_heap::Value::FALSE
                    });
                    return Ok(said);
                }
                ProgramImage::Read { heap, values, links, natives } => (heap, values, links, natives),
            };
            // What their code links to, found here: the globals before them,
            // and themselves.
            let mut found = Vec::new();
            let mut adapters = Vec::new();
            let mut keywords = Vec::new();
            let mut todo: Vec<fixpt_heap::Value> = group.iter().map(|(_, at)| values[*at]).collect();
            let mut seen = fixpt_hash::HashSet::default();
            while let Some(v) = todo.pop() {
                if !v.is_ref() || v.is_suffix_ref() || !seen.insert(v.raw()) {
                    continue;
                }
                if let Some(link) = links.get(&v.raw()) {
                    if *link == crate::fasl::Link::Adapter {
                        adapters.push(v);
                        continue;
                    }
                    if let crate::fasl::Link::Keyword(n) = link {
                        keywords.push((v, n.clone()));
                        continue;
                    }
                    let crate::fasl::Link::Global(n) = link else { return Err(fail("it links to a file's load".into())) };
                    let c = s.global_cell(n)?.ok_or_else(|| fail(format!("it names `{n}`, which is not defined here")))?;
                    found.push((v, c));
                    continue;
                }
                if v.is_pair() {
                    todo.extend([from.car(v), from.cdr(v)]);
                } else if from.obj_type(v) != Some(fixpt_heap::ObjType::Symbol) {
                    todo.extend(from.bloblet_values(v));
                }
            }
            // Its native code as it was kept: nothing compiled here; of
            // cellular words alone, compiled natively (`native_procedures`).
            let adapter = s.native_keeping.map(|k| k.adapter_code);
            let compile = s.native_compiler.filter(|_| s.native_convention);
            let mut no_adapter = false;
            s.scheme.make(|m| {
                let mut given: fixpt_hash::HashMap<u64, fixpt_heap::Value> = found.iter().map(|(v, h)| (v.raw(), m.get(*h))).collect();
                let gs: Vec<fixpt_heap::Value> = cells.iter().map(|c| m.get(*c)).collect();
                let heap = m.heap();
                // Each keyword this heap's of its name.
                for (v, n) in &keywords {
                    let sym = heap.intern(n);
                    given.insert(v.raw(), heap.make_keyword(sym));
                }
                if !adapters.is_empty() {
                    match adapter.map(|a| a(heap)) {
                        Some(Ok(a)) => given.extend(adapters.iter().map(|v| (v.raw(), a))),
                        _ => {
                            no_adapter = true;
                            return fixpt_heap::Value::FALSE;
                        }
                    }
                }
                for (((_, at), g), stamp) in group.iter().zip(gs).zip(&stamps) {
                    let (copy, made) = heap.copy_graph_with(from, values[*at], |_| false, &given);
                    let copy = match compile {
                        Some(c) if !natives.is_empty() => crate::fasl::native_procedures(heap, copy, c, &natives.iter().filter_map(|n| made.get(&n.raw()).map(|v| v.raw())).collect()),
                        _ => copy,
                    };
                    // What the group's definitions share, copied once.
                    given.extend(made);
                    heap.set_bloblet_slot(g, GLOBAL_VALUE, copy);
                    heap.set_bloblet_slot(g, fixpt_heap::layout::cellular::GLOBAL_WRITES, fixpt_heap::Value::fixnum(*stamp));
                }
                fixpt_heap::Value::FALSE
            });
            if no_adapter {
                return Err(fail("it holds native code's adapter, and this session makes none".into()));
            }
            Ok(said)
        });
        let printed = value?;
        Ok(Outcome { top, code: Made::Nothing, printed, value: Ok(None) })
    }

    /// Program file `path` (from the program's directory) compiled to a
    /// `.fasl` beside it: its forms checked in order, as `,load` checks them,
    /// in this session, each definition given its global, but only those of
    /// procedures (and of types, and loads) run, so that compiling runs
    /// nothing of what the program does; then each procedure's definition
    /// kept, with its type and those of the globals its code uses, and its
    /// value. What its code assumes of a global, its guards test by the
    /// global's stamp (`definition_stamps`), the same where it is loaded
    /// only if the global's definition is.
    pub fn compile_program_file(&mut self, path: &str) -> Result<std::path::PathBuf, String> {
        if self.strategy != Strategy::Cellular {
            return Err("only compiled code is kept in a `.fasl`: not on rs-scheme-vm or fx-ast-eval".into());
        }
        let at = match &self.checker.base_dir {
            Some(d) if std::path::Path::new(path).is_relative() => d.join(path),
            _ => std::path::PathBuf::from(path),
        };
        let text = std::fs::read_to_string(&at).map_err(|e| format!("cannot read `{path}`: {e}"))?;
        // Its loads from its directory, from its reading on: an
        // `import-with-syntax` is read as its forms are.
        let outer = std::mem::replace(&mut self.checker.base_dir, at.parent().map(|d| d.to_path_buf()));
        let forms = match checking(&mut self.checker, &mut self.scheme, |c| c.read_in(FileId(0), &text)) {
            Ok(forms) => forms,
            Err(e) => {
                self.checker.base_dir = outer;
                return Err(format!("in `{path}`: {}", e.message));
            }
        };
        self.program_ran = self.checker.value_names().into_iter().filter(|n| self.checker.global_type(*n).is_some()).collect();
        self.program_record = Some(Vec::new());
        let ran = self.untold(|s| s.run_forms(&forms));
        let record = self.program_record.take().unwrap_or_default();
        self.checker.base_dir = outer;
        for o in ran.map_err(|e| format!("in `{path}`: {}", e.message))? {
            o.map_err(|e| format!("in `{path}`: {}", e.message))?;
        }
        // Each definition of a procedure the file makes once, of a name it
        // defines once, in a form that loads nothing.
        let mut counts: fixpt_hash::HashMap<Sym, usize> = fixpt_hash::HashMap::default();
        for f in &forms {
            for n in checking(&mut self.checker, &mut self.scheme, |c| c.defined_names(f)) {
                *counts.entry(n).or_default() += 1;
            }
        }
        let loads = |f: &Form, c: &Checker| {
            let written = c.written(f);
            ["load-module", "load-input", "compile-file"].iter().any(|w| written.contains(w))
        };
        // A form after a top-level `include` sees what it gives, and the
        // type abbreviations after it are not declared ahead: the form's.
        let included = forms.iter().position(|f| checking(&mut self.checker, &mut self.scheme, |c| c.include_forms(f)).is_ok_and(|i| i.is_some())).unwrap_or(forms.len());
        let mut defs = Vec::new();
        // Each definition's type's own rep, combined into the file's below.
        let mut def_reps: Vec<Option<Vec<u8>>> = Vec::new();
        let mut names = Vec::new();
        checking(&mut self.checker, &mut self.scheme, |c| {
            let aliases = c.fasl_allowed_aliases(&forms);
            c.fasl_aliases_begin(aliases)
        });
        let mut kept_names: fixpt_hash::HashSet<Sym> = fixpt_hash::HashSet::default();
        for (i, top, printed) in &record {
            let said: Vec<String> = printed.lines().map(str::to_string).collect();
            let (bindings, rec) = match top {
                Top::Define { name, ty, exp, .. } => (vec![(*name, *ty, *exp)], false),
                Top::DefineRec { bindings, .. } => (bindings.clone(), true),
                _ => continue,
            };
            // A value that is no procedure is kept if its making read only
            // what is kept, so that it is what making it makes where the
            // program is loaded; and it ran here.
            let (value_ok, reads) = match top {
                Top::Define { name, effect, .. } => {
                    use crate::ast::{Atom, Region};
                    let reads: Vec<Sym> = effect.0.iter().filter_map(|a| match a {
                        Atom::Read(Region::Global(g)) => Some(*g),
                        _ => None,
                    }).collect();
                    (self.program_ran.contains(name) && reads.len() == effect.0.len() && reads.iter().all(|g| kept_names.contains(g)), reads)
                }
                _ => (false, Vec::new()),
            };
            // Of procedures, each defined once, in a form that loads nothing,
            // before an `include`, and proves no lemma (which a declaration
            // would not); a `define` written so, or a `define-rec`.
            let (written, proves, loaded) = checking(&mut self.checker, &mut self.scheme, |c| {
                let written = definition_init(&forms[*i], c, bindings[0].0);
                let proves = written.as_ref().and_then(|(t, _)| c.head_of(t.as_ref()?)).is_some_and(|h| c.interner.name(h) == "proves");
                (written.is_some(), proves, loads(&forms[*i], c))
            });
            if (!rec && !written) || proves || *i > included || loaded {
                continue;
            }
            let Some(kept) = bindings.iter().map(|b| self.kept_binding(*b, &counts, rec, value_ok.then_some(&reads[..]))).collect::<Option<Vec<_>>>() else { continue };
            // Its declaration, which must check, as the form did, at the
            // types it has.
            let decl = match rec {
                false => format!("(define {} {} {})", kept[0].0, kept[0].1, kept[0].2),
                true => format!("(define-rec {})", kept.iter().map(|(n, t, init, _)| format!("({n} {t} {init})")).collect::<Vec<_>>().join(" ")),
            };
            // And each type as a rep, for a load to enter (none where it names
            // a variable).
            let mut reps: Vec<Option<Vec<u8>>> = Vec::new();
            let mut digests: Vec<u64> = Vec::new();
            // The front end's own text, its initializers `§fasl-value`.
            let checks = match checking(&mut self.checker, &mut self.scheme, |c| c.read_own_in(FileId(0), &decl)).ok().and_then(|mut v| v.pop()) {
                Some(d) => checking(&mut self.checker, &mut self.scheme, |c| c.try_defining(&d)).is_ok_and(|done| {
                    let tys: Vec<crate::ast::TyId> = match done.run.first() {
                        Some((Top::Define { ty, .. }, _)) => vec![*ty],
                        Some((Top::DefineRec { bindings, .. }, _)) => bindings.iter().map(|b| b.1).collect(),
                        _ => Vec::new(),
                    };
                    let ok = tys.len() == kept.len() && tys.iter().zip(&kept).all(|(t, k)| checking(&mut self.checker, &mut self.scheme, |c| c.fasl_program_type(*t)).as_deref() == Ok(k.1.as_str()));
                    if ok {
                        reps = tys.iter().map(|t| self.checker.export_ty(*t).ok().filter(|ex| ex.holes.is_empty()).map(|ex| fixpt_reps::binary::encode(&ex.rep))).collect();
                        digests = tys.iter().map(|t| self.checker.ty_digest(*t)).collect();
                    }
                    ok
                }),
                None => false,
            };
            if !checks {
                continue;
            }
            kept_names.extend(bindings.iter().map(|b| b.0));
            // And what its stamp is made of but the globals' write counts.
            let text = checking(&mut self.checker, &mut self.scheme, |c| form_digest(&forms[*i], c));
            for (n, (((name, ty, init, uses), rep), digest)) in kept.into_iter().zip(reps).zip(digests).enumerate() {
                let said = if n == 0 { said.clone() } else { Vec::new() };
                def_reps.push(rep);
                defs.push(crate::fasl::Def { form: *i, rec, name: name.clone(), ty, init, uses, said, types: Vec::new(), rep_at: None, stamp_parts: Some((text, digest)) });
                names.push(name);
            }
        }
        // The abbreviations named, each with what it is, the file's own
        // (declared ahead) as the standard ones, to compare where it is read.
        // Each definition notes those its type names, and those they name.
        let used = self.checker.fasl_aliases_end();
        let aliases = checking(&mut self.checker, &mut self.scheme, |c| {
            let allowed = c.fasl_allowed_aliases(&forms);
            c.fasl_alias_closure(used, &allowed)
        });
        let kept: fixpt_hash::HashMap<&str, &str> = aliases.iter().map(|(n, t, _)| (n.as_str(), t.as_str())).collect();
        for d in &mut defs {
            let mut types: Vec<String> = crate::fasl::symbols_in(&d.ty).into_iter().filter(|w| kept.contains_key(w.as_str())).collect();
            let mut i = 0;
            while i < types.len() {
                for w in crate::fasl::symbols_in(kept[types[i].as_str()]) {
                    if kept.contains_key(w.as_str()) && !types.contains(&w) {
                        types.push(w);
                    }
                }
                i += 1;
            }
            d.types = types;
        }
        // The definitions' types as one rep, what they share there once (as
        // the text's abbreviations are), each definition its place in it;
        // and the abbreviations' types too, so that where a definition's type
        // has one's, the load gives that part the abbreviation's own type, as
        // a run from source does (and printing names it so).
        let alias_reps: Vec<Option<Vec<u8>>> = aliases
            .iter()
            .map(|(n, _, _)| {
                let a = self.checker.interner.intern(n);
                let t = self.checker.type_named(a)?;
                self.checker.export_ty(t).ok().filter(|ex| ex.holes.is_empty()).map(|ex| fixpt_reps::binary::encode(&ex.rep))
            })
            .collect();
        let n_defs = def_reps.len();
        let (reps, places) = combined_reps(&[def_reps, alias_reps].concat());
        for (d, a) in defs.iter_mut().zip(&places) {
            d.rep_at = *a;
        }
        let rep_aliases: Vec<(String, usize)> = aliases.iter().zip(&places[n_defs..]).filter_map(|((n, _, _), a)| Some((n.clone(), (*a)?))).collect();
        let mut header = crate::fasl::Header {
            build: crate::fasl::build(),
            arch: std::env::consts::ARCH.to_string(),
            native: self.native_convention,
            cellular: self.fasl_cellular,
            kind: crate::fasl::Kind::Program,
            source: crate::fasl::digest(&text),
            stamp: 0,
            deps: Vec::new(),
            ty: String::new(),
            made: String::new(),
            defs,
            aliases,
            reps,
            rep_aliases,
            globals: Vec::new(),
            inlines: Vec::new(),
        };
        let (image, globals) = self.released(|s| s.program_image(&names)).map_err(|e| format!("`{path}`'s definitions cannot be kept: {e}"))?;
        header.globals = globals;
        let fasl = crate::fasl::path_for(&at);
        let tmp = fasl.with_extension(format!("fasl-tmp{}", std::process::id()));
        std::fs::write(&tmp, header.file(&image)).map_err(|e| format!("cannot write `{}`: {e}", tmp.display()))?;
        std::fs::rename(&tmp, &fasl).map_err(|e| format!("cannot write `{}`: {e}", fasl.display()))?;
        Ok(fasl)
    }

    /// What a program's `.fasl` keeps of binding `b` (name, type, value) of
    /// a definition, if it can (`compile_program_file`): its name, its type,
    /// the expression its declaration has the type by (a `define-rec`'s,
    /// `rec`, a `lambda`), and the globals its code uses with their types.
    /// None for a binding of no procedure (but a value made of what is kept
    /// alone, reading the globals `value` says), of a name the file defines more
    /// than once (`counts`), of a type that does not read back as itself,
    /// or that uses a load's hidden global, which the forms that load it
    /// make as they are checked.
    fn kept_binding(&mut self, b: (Sym, crate::ast::TyId, crate::ast::ExpId), counts: &fixpt_hash::HashMap<Sym, usize>, rec: bool, value: Option<&[Sym]>) -> Option<(String, String, String, Vec<(String, String, u64)>)> {
        let (name, tid, exp) = b;
        if counts.get(&name) != Some(&1) || !(value.is_some() || Self::names_its_word(&self.checker, exp)) {
            return None;
        }
        let ty = checking(&mut self.checker, &mut self.scheme, |c| c.fasl_program_type(tid)).ok()?;
        if checking(&mut self.checker, &mut self.scheme, |c| c.fasl_reads_back(&ty)).as_deref() != Some(ty.as_str()) {
            return None;
        }
        let used = self.checker.uses_of(name);
        if used.iter().any(|u| self.checker.interner.name(*u).starts_with("§shared:")) {
            return None;
        }
        let uses = self.checker.with_fasl_selects(|c| {
            used.into_iter()
                .filter_map(|u| {
                    let g = c.global_type(u)?;
                    Some((c.interner.name(u).to_string(), c.fasl_program_type(g).ok()?, c.fasl_use_digest(g)))
                })
                .collect()
        });
        // The type, its `poly`s and procedures taken apart: as printed, if
        // that shows them, else written out (an abbreviation of a `poly`,
        // say), which can be much longer.
        let shaped = |t: &str| t.starts_with("(poly ") || (rec && t.starts_with("(subr "));
        let text = match shaped(&ty) || (!rec && ty.starts_with('(')) {
            true => ty.clone(),
            false => {
                let kept = self.checker.print_aliases.borrow_mut().take();
                let expanded = checking(&mut self.checker, &mut self.scheme, |c| c.fasl_program_type(tid));
                *self.checker.print_aliases.borrow_mut() = kept;
                match expanded.ok()? {
                    e if shaped(&e) => e,
                    _ => ty.clone(),
                }
            }
        };
        let init = checking(&mut self.checker, &mut self.scheme, |c| {
            let ty = c.read_in(FileId(0), &text).ok()?.pop()?;
            c.syn_ref(|c| match rec {
                false => Some(crate::fasl::fasl_value_at(ty.get(), &c.interner)),
                true => crate::fasl::fasl_lambda_at(ty.get(), &c.interner),
            })
        })?;
        // A value's making read globals, which its declaration reads too,
        // to have its effect; not under a `plambda`, which must be pure.
        let init = match value.filter(|_| !Self::names_its_word(&self.checker, exp)) {
            Some([]) | None => init,
            Some(_) if init.starts_with("(plambda") => return None,
            Some(reads) => format!("(begin {} {init})", reads.iter().map(|g| self.checker.interner.name(*g)).collect::<Vec<_>>().join(" ")),
        };
        Some((self.checker.interner.name(name).to_string(), ty, init, uses))
    }

    /// The values of globals `names`, in a list, as a `.fasl`'s image
    /// (`crate::fasl::image`).
    fn program_image(&mut self, names: &[String]) -> Result<crate::fasl::Image, String> {
        let mut cells = Vec::new();
        for n in names {
            cells.push(self.global_cell(n).map_err(|e| e.message)?.ok_or_else(|| format!("`{n}` has no global"))?);
        }
        let adapter = self.native_keeping.as_ref().map(|k| k.adapter_code);
        let mut r = Err(String::new());
        let cellular = self.fasl_cellular;
        self.scheme.make(|m| {
            let values: Vec<fixpt_heap::Value> = cells.iter().map(|c| { let c = m.get(*c); m.heap().bloblet_slot(c, GLOBAL_VALUE) }).collect();
            let heap = m.heap();
            let mut list = fixpt_heap::Value::NULL;
            for v in values.iter().rev() {
                list = heap.cons(*v, list);
            }
            let adapter = adapter.and_then(|a| a(heap).ok());
            r = crate::fasl::image(heap, list, &[], adapter, cellular);
            fixpt_heap::Value::FALSE
        });
        r
    }

    /// The value of hidden global `name` as a `.fasl`'s image, each of
    /// `deps` (the hidden globals of the files its file loads) linked by its
    /// place (`crate::fasl::image`).
    fn fasl_image(&mut self, name: &Sym, deps: &[String]) -> Result<crate::fasl::Image, String> {
        let shown = self.checker.interner.name(*name).to_string();
        let cell = self.global_cell(&shown).map_err(|e| e.message)?.ok_or_else(|| format!("`{shown}` has no global"))?;
        let mut cells = Vec::new();
        for d in deps {
            cells.push(self.global_cell(d).map_err(|e| e.message)?.ok_or_else(|| format!("`{d}` has no global"))?);
        }
        let adapter = self.native_keeping.as_ref().map(|k| k.adapter_code);
        let mut r = Err(String::new());
        let cellular = self.fasl_cellular;
        self.scheme.make(|m| {
            let value = { let c = m.get(cell); m.heap().bloblet_slot(c, GLOBAL_VALUE) };
            let deps: Vec<(String, fixpt_heap::Value)> = deps.iter().zip(&cells).map(|(d, c)| { let c = m.get(*c); (d.clone(), m.heap().bloblet_slot(c, GLOBAL_VALUE)) }).collect();
            let heap = m.heap();
            let adapter = adapter.and_then(|a| a(heap).ok());
            r = crate::fasl::image(heap, value, &deps, adapter, cellular);
            fixpt_heap::Value::FALSE
        });
        r
    }

    /// Read `text` with the reader written in FX-26, loading it into this
    /// session the first time, rather than with the Rust reader. Reading a
    /// whole file is long work for it, so it reads with no step limit: it
    /// is licensed code, and a text ends.
    pub fn read_with_own_reader(&mut self, text: &str) -> R<Vec<Form>> {
        self.load_own_reader()?;
        self.scheme.set_step_limit(None);
        let forms = crate::syn::read_with_fx26_reader(self.scheme.lowered(), &mut self.checker, FileId(0), text);
        self.scheme.set_step_limit(self.step_limit);
        let forms = forms?;
        checking(&mut self.checker, &mut self.scheme, |c| c.expand_forms(forms))
    }

    /// Parse `text` with the parser written in FX-26 (and its reader),
    /// loading them the first time: each form's tree, as text.
    pub fn parse_with_own_parser(&mut self, text: &str) -> R<Vec<String>> {
        self.parse_with_own_parser_from(text).map(|(trees, _)| trees)
    }

    /// The same, and how many expressions the parser had walked before it
    /// (`syn::parse_with_fx26_parser_from`).
    pub fn parse_with_own_parser_from(&mut self, text: &str) -> R<(Vec<String>, i64)> {
        if !crate::entries::bound(&self.scheme, "parse-program") {
            load_eager_reader(self.scheme.lowered()).map_err(crate::front_end_failure)?;
        }
        self.scheme.set_step_limit(None);
        let r = crate::syn::parse_with_fx26_parser_from(&mut self.scheme, FileId(0), text);
        self.scheme.set_step_limit(self.step_limit);
        r
    }

    /// Run `text` with the evaluator written in FX-26, reading and parsing
    /// it with the reader and the parser written in FX-26: its value as
    /// Scheme would write it, or `!! ` and its error.
    pub fn eval_with_own_evaluator(&mut self, text: &str) -> R<String> {
        self.shared_made.clear();
        self.processes_forgotten();
        self.own_pieces()?;
        let standard = self.standard26()?;
        // A whole program: the checker begins again.
        self.own_begun = false;
        self.scheme.set_step_limit(None);
        let r = crate::syn::eval_with_fx26_evaluator(&mut self.scheme, standard, FileId(0), text);
        self.scheme.set_step_limit(self.step_limit);
        r
    }

    /// `text`, one form or more, as the next of this session's program, by
    /// the evaluator written in FX-26: checked after the forms before, and
    /// run with the globals they made, once (`run-checked-more`); its
    /// positions past every text's before. As the compiler's forms are
    /// (`compile_form_showing`), where the evaluator once ran every
    /// definition before again with each form (`TODO.md` §96).
    fn eval_form(&mut self, input: Input<'_>) -> R<String> {
        self.own_pieces()?;
        let standard = self.next_standard()?;
        if standard.is_some() {
            self.eval_base = 0;
        }
        // A text's places past every text's before; `syn`'s where they are.
        let base = self.eval_base;
        if let Input::Text(text) = input {
            self.eval_base += text.chars().count() as i64 + 1;
        }
        let mark = self.scheme.root_mark();
        let handed = self.handed(input);
        let given = input.given(&handed, base);
        self.scheme.set_step_limit(None);
        let mut state = self.read_state(&standard);
        let r = crate::syn::eval_more_with_fx26_evaluator(&mut self.scheme, standard, FileId(0), given, &mut state);
        self.scheme.release_to(mark);
        self.keep_state(state);
        self.scheme.set_step_limit(self.step_limit);
        self.own_begun |= !matches!(&r, Ok(out) if out.starts_with("!! check:"));
        r
    }

    /// The prelude whole, for lowered code to call: what a session begun
    /// not lowering left out (`with_backend_preloaded_in`).
    /// The Scheme session, made ready to run lowered code: the whole
    /// prelude, and FX-26's run-time environment (`runtime.scm`), loaded
    /// the first time. Every run of lowered code goes through here, so a
    /// session that runs none loads neither (`tests/scheme_free.rs`).
    pub fn lowered(&mut self) -> &mut Session {
        self.scheme.lowered()
    }

    pub fn whole_prelude(&mut self) {
        self.lowered();
    }

    /// The initial environment as the FX-26 reader reads it, read once.
    fn standard26(&mut self) -> R<fixpt_scheme::Handle> {
        if let Some(h) = self.standard26 {
            return Ok(h);
        }
        // Outside any scope, so it lasts as the session does.
        let h = crate::syn::read_standard(&mut self.scheme)?;
        self.standard26 = Some(h);
        self.stage_settings();
        Ok(h)
    }

    /// A phase-1 namespace in this session's runtime (`phase1.rs`): the
    /// front end loaded and the standard environment read first, as the
    /// namespace's front end is made of the one and given the other.
    pub fn phase1(&mut self) -> R<crate::phase1::Phase1> {
        self.phase1_ready()?;
        crate::phase1::Phase1::new(self.scheme.runtime_unrooted()).map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e))
    }

    /// What a phase-1 namespace is made of, ready in this session's
    /// runtime: the front end loaded and the standard environment read.
    pub(crate) fn phase1_ready(&mut self) -> R<()> {
        self.own_pieces()?;
        self.standard26()?;
        Ok(())
    }

    /// What `stage` checks and compiles with, as this program's forms are
    /// (`stage.rs`), once the standard environment is read: where the
    /// front end is compiled.
    fn stage_settings(&mut self) {
        let (Some(standard), true) = (self.standard26, self.front_end_compiled) else { return };
        let mut value = fixpt_heap::Value::NULL;
        self.scheme.make(|m| {
            value = m.get(standard);
            value
        });
        crate::stage::settings(self.scheme.runtime_unrooted(), value, self.native_convention, self.register_code);
        if self.native_keeping.is_some() && self.front_end_native && self.strategy == Strategy::Cellular {
            self.scheme.runtime_unrooted().dump_heap = Some(dump_heap);
        }
    }

    /// Make the program's convention native, or cellular: what every
    /// subroutine type that names none has, the standard environment's
    /// included, in both checkers. Before any form is checked.
    pub fn set_native_convention(&mut self, on: bool) {
        let syscalls = self.checker.syscalls;
        self.native_convention = on;
        // A checker of that convention already, as one is made for it
        // (`with_backend_preloaded_in`), kept: nothing is checked yet.
        let conv = if on { crate::ast::Conv::Native } else { crate::ast::Conv::Cellular };
        if self.checker.conv_default != conv {
            self.checker = Checker::in_heap(conv, &mut self.scheme.runtime_unrooted().heap);
        }
        self.checker.globals_effects = self.globals_effects;
        self.checker.defer_reruns = self.defer_reruns;
        self.checker.syscalls = syscalls;
    }

    /// Whether a redefinition that makes a new global leaves the
    /// definitions that use the name out of date, as they were, for
    /// [`rerun_outdated`](Self::rerun_outdated) to run again when asked,
    /// rather than running them again at once: in both checkers
    /// (`Checker::defer_reruns`). What the REPL does, so that a load does
    /// not run again what it is about to define again.
    pub fn set_defer_reruns(&mut self, on: bool) {
        self.defer_reruns = on;
        self.checker.defer_reruns = on;
    }

    /// The definitions out of date (`set_defer_reruns`), oldest first: the
    /// names each defines, and those it uses that were defined again since.
    pub fn outdated(&self) -> Vec<(Vec<String>, Vec<String>)> {
        let names = |ns: &[Sym]| ns.iter().map(|n| self.checker.interner.name(*n).to_string()).collect();
        self.checker.outdated().iter().map(|(ns, since, _)| (names(ns), names(since))).collect()
    }

    /// Each definition out of date run again, oldest first, as though
    /// written again, until none is left that has not been tried: one may
    /// leave others out of date in its turn. Each one's names, and what
    /// running it did; one that does not check stays out of date.
    pub fn rerun_outdated(&mut self) -> Vec<(Vec<String>, R<Outcome>)> {
        let mut tried: Vec<Vec<Sym>> = Vec::new();
        let mut outs = Vec::new();
        while let Some((ns, _, form)) = self.checker.outdated().into_iter().find(|(ns, _, _)| !tried.contains(ns)) {
            let out = self.untold(|s| s.run(&form));
            outs.push((ns.iter().map(|n| self.checker.interner.name(*n).to_string()).collect(), out));
            tried.push(ns);
        }
        outs
    }

    /// Whether naming a global reads it, `(read (globals g))`, in both
    /// checkers (`Checker::globals_effects`).
    pub fn set_globals_effects(&mut self, on: bool) {
        self.globals_effects = on;
        self.checker.globals_effects = on;
    }

    /// `f` on this session's checker, with the session's heap lent for its
    /// syntax ([`checking`]).
    pub fn checking<T>(&mut self, f: impl FnOnce(&mut Checker) -> T) -> T {
        // An entry: what it reads is expanded (a program's macros are
        // expanded as it is read), its phase-1 namespace its own.
        self.expansion(|s| checking(&mut s.checker, &mut s.scheme, f))
    }

    /// `f` of a checker with no program in it yet, set as this session's is
    /// ([`Self::fresh_checker`]), its syntax in this session's heap and the
    /// session's runtime lent around `f`: so that its procedural macros'
    /// transformers run in the session's phase-1 namespace, which the
    /// expander written in FX-26 calls them in too (`phase1.rs`; `TODO.md`
    /// §280). A program's expansion: the namespace of the one before ended
    /// first. What it held of its syntax let go after, whole.
    pub fn fresh<T>(&mut self, f: impl FnOnce(Checker) -> T) -> T {
        let conv = if self.native_convention { crate::ast::Conv::Native } else { crate::ast::Conv::Cellular };
        // Of the session heap's names, whose syntax it reads.
        let mut c = Checker::in_heap(conv, &mut self.scheme.runtime_unrooted().heap);
        self.set_fresh(&mut c);
        let kept = c.own_kept();
        crate::phase1::Phase1::end_current(self.scheme.runtime_unrooted());
        let out = self.expansion(|s| {
            let rt = s.scheme.runtime_unrooted();
            if rt.heap.collection_due() {
                rt.heap.collect_due(&mut []);
            }
            c.in_runtime(rt, f)
        });
        crate::heap_syn::kept_release(&mut self.scheme.runtime_unrooted().heap, kept);
        out
    }

    /// A checker with no program in it yet, set as this session's is, of a
    /// heap of its own: its procedural macros' transformers run in the
    /// transformers' session. Where a session's runtime cannot be lent
    /// around its uses ([`Self::fresh`] otherwise).
    pub fn fresh_checker(&self) -> Checker {
        let mut c = Checker::with_convention(if self.native_convention { crate::ast::Conv::Native } else { crate::ast::Conv::Cellular });
        self.set_fresh(&mut c);
        c
    }

    /// A fresh checker set as this session's is.
    fn set_fresh(&self, c: &mut Checker) {
        c.globals_effects = self.globals_effects;
        c.base_dir = self.checker.base_dir.clone();
        c.syscalls = self.checker.syscalls;
    }

    /// The front end's entry points the Rust side calls by name
    /// (`READER_PREFIX`), each rebound by [`Self::front_end_as_register_code`].
    pub const FRONT_ENTRIES: [&'static str; 77] = [
        "read-text-at", "own-reading!", "stale-fasl-answer", "stale-fasl-policy!", "check-program", "check-more", "checked-tops", "checked-extracts", "checked-effects", "check-conv-native!", "checked-withs!", "checked-reshapes!",
        "check-globals-effects!", "check-defer-reruns!", "check-hold-breaks!", "check-break!", "check-lines!", "parse-program", "loaded-files!", "includes-given!", "standard-names!", "check-macro-uses!", "keys-mirrored!", "expansions-made", "macro-source", "run-checked", "run-checked-more", "compile-program", "compile-checked", "compile-registers!", "compile-conv-native!",
        "compile-global-cell", "compile-new-global", "compile-adopt-globals!", "compile-adopt-broken?", "compile-name-word!", "compile-defining!", "compile-keep-global!", "compile-note-inline!", "compile-note-loaded!", "compile-forget-globals!", "native-assemble", "eval-session!", "eval-session-sync!",
        "check-built-in!", "check-syscalls!", "checked-settings", "make-stage-check", "make-eval-stage!", "make-session-compiler",
        "native-assemble-x64", "native-assemble-x64-regs", "native-adapter-x64", "native-compile-x64-proc",
        "checked-reps", "checked-reps-again", "check-more-typed", "import-types", "check-text-typed",
        "native-assemble-arm64-regs", "native-adapter-arm64",
        "native-compile-arm64-proc", "program-walked", "program-shaped", "elaborator-said", "check-global-shapes!",
        // The eager reader's (`crate::eager`), run compiled with the rest.
        "eager-start-fx26", "eager-feed", "eager-feed-string", "eager-status", "eager-state-kind", "eager-state-position",
        "eager-state-message", "eager-state-data", "eager-context", "eager-hole-closers", "eager-state-syntax",
    ];

    /// The front end's checker and compilers run as register code, not as
    /// lowered Scheme on the engine (about 28 times as fast): the front
    /// end compiled by the Rust compiler, with register code, and run once
    /// to give its entry points; each `READER_PREFIX` global the Rust side
    /// calls then calls its entry point by `§run-front-end` (the runtime's
    /// `front_end_run_word`, which the caller installs: a machine that
    /// runs register code). The reader lowered is loaded only for an eager
    /// reader (`load_own_reader`).
    /// Where `front_end_native`, checked in the native convention, so that
    /// the closures it makes are native procedures, compiled as they are
    /// made (`TODO.md` §126).
    fn front_end_as_register_code(&mut self) -> R<()> {
        // Checked and compiled once for this executable and this front end,
        // then kept (`front_end_cache`); read back from there after.
        self.as_register_code("the front end", &crate::front_end(), &Self::FRONT_ENTRIES, "fx26-native:", "fx26-reader:", true, crate::front_end_error)
            .map_err(crate::front_end_failure)
    }

    /// Program `text` compiled by the Rust compiler, with register code, and
    /// run once, as the front end is (`front_end_as_register_code`): each of
    /// its globals `entries`, a procedure, then called by `PREFIX:NAME` from
    /// Scheme, run on the runtime's `front_end_run_word`. For a test that
    /// calls a program written in FX-26 many times (lowered, on the
    /// bytecode VM, some 30 times as slow). Not kept between runs.
    pub fn program_as_register_code(&mut self, text: &str, entries: &[&str], prefix: &str) -> R<()> {
        let fail = |m: String| FxError::at(Span::new(FileId(0), 0, 0), m);
        self.as_register_code("the program", text, entries, &format!("{prefix}-native:"), &format!("{prefix}:"), false, |e| e).map_err(fail)
    }

    /// The two above: `text` (`what`) and its `entries` as a product, checked
    /// (its errors said by `read_error`), compiled, kept in the cache if
    /// `keep`, and run; each entry in global `{native}{name}`, and called by
    /// `{prefix}{name}`.
    #[allow(clippy::too_many_arguments)]
    fn as_register_code(
        &mut self,
        what: &str,
        text: &str,
        entries: &[&str],
        native: &str,
        prefix: &str,
        keep: bool,
        read_error: fn(FxError) -> FxError,
    ) -> Result<(), String> {
        crate::heap_syn::own_texts(|| self.as_register_code_own(what, text, entries, native, prefix, keep, read_error))
    }

    /// [`Self::as_register_code`], its texts the front end's own
    /// (`heap_syn::own_texts`).
    #[allow(clippy::too_many_arguments)]
    fn as_register_code_own(
        &mut self,
        what: &str,
        text: &str,
        entries: &[&str],
        native: &str,
        prefix: &str,
        keep: bool,
        read_error: fn(FxError) -> FxError,
    ) -> Result<(), String> {
        let text = register_text(text, entries);
        // The front end's own: from no source of the program's.
        fixpt_heap::regcode::set_source(0);
        // The front end in the native convention where its closures are
        // made native code, kept apart from the cellular one.
        let mut as_native = keep && self.front_end_native;
        // Native only as read back, unless this session may make it
        // (`makes_native_front_end`); if not, cellular, here and after.
        if as_native && !self.makes_native_front_end && self.scheme.runtime_unrooted().preloaded.is_none() {
            let readable = front_end_cache(&text, true).is_some_and(|(p, key)| {
                fixpt_heap::Mapped::open(&p).ok().is_some_and(|b| b.get(..8).is_some_and(|k| k == key.to_le_bytes()))
            });
            if !readable {
                as_native = false;
                self.front_end_native = false;
            }
        }
        let cache = if keep { front_end_cache(&text, as_native) } else { None };
        let image = cache.as_ref().and_then(|(p, key)| {
            let b = fixpt_heap::Mapped::open(p).ok()?;
            (b.get(..8)? == key.to_le_bytes()).then_some(b)
        });
        // Native, the cache keeps the front end as its first run left it,
        // native code and all (`TODO.md` §126): neither checked, compiled
        // nor run again, where it can be read back.
        let keeping = self.native_keeping.filter(|_| as_native);
        // Read in already, before the runtime was (`with_backend_preloaded`).
        if keeping.is_some()
            && let Some(r) = self.scheme.runtime_unrooted().preloaded.take()
        {
            let standard = self.scheme.make(|m| {
                let both = m.heap().root_at(r);
                let (pieces, st) = (m.heap().car(both), m.heap().cdr(both));
                set_entries(m.heap(), pieces, entries, native);
                st
            });
            self.keep_standard(standard);
            return self.define_entries(entries, native, prefix);
        }
        let (cached, kept) = match keeping {
            Some(_) => (None, image),
            // One that reads as an image; otherwise the front end is made.
            None => (image.filter(|b| b.get(CACHE_IMAGE_AT..).is_some_and(|i| fixpt_heap::image::parts(i, false).is_ok())), None),
        };
        if let (Some(from), Some(k)) = (&kept, &keeping) {
            let mut loaded = false;
            let standard = self.scheme.make(|_| fixpt_heap::Value::FALSE);
            self.scheme.scope(|sc| {
                sc.replace(standard, |m| {
                    let Some(both) = load_native_front_end(k, m.heap(), from) else { return fixpt_heap::Value::FALSE };
                    let (pieces, st) = (m.heap().car(both), m.heap().cdr(both));
                    set_entries(m.heap(), pieces, entries, native);
                    loaded = true;
                    st
                })
            });
            if loaded {
                self.keep_standard(standard);
                return self.define_entries(entries, native, prefix);
            }
        }
        let mut checked = None;
        if cached.is_none() {
            let mut c = if as_native { Checker::with_convention(crate::ast::Conv::Native) } else { Checker::new() };
            let forms = c.read_in(FileId(0), &text).map_err(|e| read_error(e).message)?;
            let done = c.declare_ahead(&forms).map_err(|e| read_error(e).message)?;
            let mut tops = Vec::new();
            for (f, done) in forms.iter().zip(done) {
                if !done {
                    tops.extend(c.top_all(f).map_err(|e| read_error(e).message)?);
                }
            }
            checked = Some((c, tops));
        }
        let limit = self.step_limit();
        self.scheme.set_step_limit(None);
        // The pieces the front end's run made, kept past the scope: the
        // cache is saved once the entries can read the standard environment.
        let made = self.scheme.make(|_| fixpt_heap::Value::FALSE);
        let pieces: Result<(), String> = self.scheme.scope(|sc| {
            let mut compiled = Err(String::new());
            let word = sc.make(|m| {
                // Spliced into the static area, as the cache was written
                // for (`save_image`), not copied into the old space, where
                // every major collection would copy it again.
                // (Copied, if the static area has no room for it.)
                if let Some(b) = &cached {
                    let img = b.get(CACHE_IMAGE_AT..).expect("checked above");
                    let parts = fixpt_heap::image::parts(img, false).expect("checked above");
                    compiled = match m.heap().splice_image(&parts, &[]) {
                        Ok(roots) => Ok(roots[0]),
                        Err(_) => fixpt_heap::image::load_trusted(img).map(|from| m.heap().copy_graph_from(&from, from.roots_slice()[0])).map_err(|e| e.to_string()),
                    };
                } else if let Some((c, tops)) = &checked {
                    let mut comp = crate::cellular::Compiler::new(m.heap(), c, &text);
                    comp.registers = true;
                    compiled = comp.program(tops);
                    // Each lambda left without register code, and why, said
                    // with `FIXPT_NATIVE_DECLINES` set: native code is made
                    // from register code, so these stay cellular.
                    if std::env::var_os("FIXPT_NATIVE_DECLINES").is_some() {
                        for (n, why) in &comp.register_report {
                            if let Some(why) = why {
                                eprintln!("fixpt: register code: declined `{n}`: {why}");
                            }
                        }
                    }
                    if let (Ok(w), Some((path, key)), None) = (&compiled, &cache, keeping) {
                        save_front_end(m.heap(), *w, path, *key);
                    }
                }
                compiled.clone().unwrap_or(fixpt_heap::Value::FALSE)
            });
            compiled.map_err(|e| format!("{what} as register code: {e}"))?;
            let pieces = sc.run_front_end(word, &[]).map_err(|e| e.to_string())?;
            sc.replace(made, |m| {
                let p = m.get(pieces);
                set_entries(m.heap(), p, entries, native);
                p
            });
            Ok(())
        });
        self.scheme.set_step_limit(limit);
        pieces?;
        self.define_entries(entries, native, prefix)?;
        if let (Some((path, key)), Some(_)) = (&cache, &keeping) {
            let standard = self.standard26().map_err(|e| e.message)?;
            // A phase-1 namespace made ahead, kept with it (`TODO.md` §326,
            // 5): none if it cannot be made, each then made when wanted.
            let _ = crate::phase1::made_to_save(self.scheme.runtime_unrooted());
            self.scheme.make(|m| {
                let (p, st) = (m.get(made), m.get(standard));
                save_native_front_end(m.heap(), p, st, path, *key);
                fixpt_heap::Value::NULL
            });
            crate::phase1::saved(self.scheme.runtime_unrooted());
        }
        self.scheme.replace(made, |_| fixpt_heap::Value::NULL);
        Ok(())
    }

    /// Take `standard`, read back with the front end, as the standard
    /// environment read (`standard26`), if the cache kept one.
    fn keep_standard(&mut self, standard: fixpt_scheme::Handle) {
        if self.standard26.is_none() && self.scheme.view(|v| !v.get(standard).is_false()) {
            self.standard26 = Some(standard);
        }
    }

    /// The names the Rust side calls, `{prefix}{name}`, made to call each
    /// entry point in its global (`set_entries`).
    /// Not the front end's own: Rust enters `fx26-native:NAME` itself, with no
    /// Scheme between (`crate::entries`).
    fn define_entries(&mut self, entries: &[&str], native: &str, prefix: &str) -> Result<(), String> {
        if prefix == READER_PREFIX && native == "fx26-native:" {
            return Ok(());
        }
        self.scheme.lowered().eval_str("<register code>", &entry_defines(entries, native, prefix)).map_err(|e| e.to_string())?;
        Ok(())
    }

    /// The reader written in FX-26, for an eager reader to attach to: the
    /// reader alone if the checker and compilers run as register code (they
    /// are loaded at the first form), else the whole front end lowered, as
    /// the session will run it. Not again if it is loaded.
    pub fn load_own_reader(&mut self) -> R<()> {
        if self.scheme.is_bound(&format!("{READER_PREFIX}eager-start-fx26")) {
            return Ok(());
        }
        let load = if self.front_end_compiled { load_reader_alone } else { load_eager_reader };
        load(self.scheme.lowered()).map_err(crate::front_end_failure)?;
        // Loaded after the front end's register code, whose entries it
        // shares names with (`read-text-at`, `parse-program`): those still
        // called, `crate::entries` entering `fx26-native:NAME` first.
        Ok(())
    }

    /// The pieces written in FX-26 (reader, checker, compilers), loaded if
    /// they are not yet.
    pub fn load_own_pieces(&mut self) -> R<()> {
        self.own_pieces()
    }

    /// This session's heap dumped to `path` (`TODO.md` §189): the front end
    /// as the program's load left it, which holds the program, and what a
    /// resumed session calls, the global `start` as it is then (`fixpt
    /// dump`); keyed by the machine and the program's `sources` (each file's
    /// path and text), what `fixpt resume` checks. Only where the front end
    /// is native code kept as its run left it (`native_keeping`).
    pub fn dump_image(&mut self, path: &std::path::Path, start: &str, machine: &str, sources: &[(String, String)]) -> Result<(), String> {
        if self.native_keeping.is_none() || !self.front_end_native {
            return Err("this machine cannot dump a program: its front end is not native code".into());
        }
        if self.strategy != Strategy::Cellular {
            return Err("this machine cannot dump a program: the compilers written in FX-26 do not compile it".into());
        }
        self.own_pieces().map_err(|e| e.message)?;
        if self.global_cell(start).map_err(|e| e.message)?.is_none() {
            return Err(format!("the program defines no `{start}`"));
        }
        let standard = self.standard26().map_err(|e| e.message)?;
        let mut bytes = Err(String::new());
        self.scheme.make(|m| {
            let st = m.get(standard);
            let heap = m.heap();
            let start = heap.intern(start);
            bytes = dump_bytes(heap, st, start, machine, sources);
            fixpt_heap::Value::NULL
        });
        write_dump(path, &bytes?)
    }

    /// The machine and the sources (each file's path and text) of the
    /// program this session runs, for a dump it makes of itself
    /// (`dump-heap!`) to be keyed by, as [`dump_image`](Self::dump_image)'s
    /// is.
    pub fn dump_sources(&mut self, machine: &str, sources: Vec<(String, String)>) {
        DUMP_SOURCES.with(|d| *d.borrow_mut() = Some((machine.to_string(), sources)));
    }

    /// A resumed session's start (`resume_from`), once the front end is in
    /// place and `files` (each a path and its text) checked and run as more
    /// of the program: called with no arguments, its value written; or why
    /// not. A start that is a name is its global's value then, so that a
    /// file may define it again.
    pub fn resumed_start(&mut self, files: &[(String, String)]) -> Result<String, String> {
        self.own_pieces().map_err(|e| e.message)?;
        if !self.scheme.is_bound(DUMP_START) {
            return Err("this session was not resumed from a dump".into());
        }
        // The checker and the compilers written in FX-26 hold the program as
        // its load left them: what more forms are checked after. The
        // checker written in Rust knows nothing of it.
        self.own_begun = true;
        for (path, text) in files {
            self.checker.base_dir = std::path::Path::new(path).parent().map(std::path::Path::to_path_buf);
            let (out, _) = self.compile_form_showing(Input::Text(text), false).map_err(|e| format!("{path}: {}", e.message))?;
            if let Some(m) = out.strip_prefix("!! ") {
                return Err(format!("{path}: {m}"));
            }
        }
        let rt = self.scheme.runtime_unrooted();
        let sym = rt.heap.intern(DUMP_START);
        let mut start = rt.heap.global_of(sym);
        if rt.heap.is_interned_symbol(start) {
            let name = rt.heap.symbol_name(start);
            let cell = self.global_cell(&name).map_err(|e| e.message)?.ok_or_else(|| format!("the program defines no `{name}`"))?;
            self.scheme.make(|m| {
                let c = m.get(cell);
                start = m.heap().bloblet_slot(c, fixpt_heap::layout::cellular::GLOBAL_VALUE);
                start
            });
        }
        let rt = self.scheme.runtime_unrooted();
        let v = fixpt_runtime::prim::call_closure(rt, start, &[])?;
        Ok(fixpt_runtime::write_value_fx26(&rt.heap, v))
    }

    /// The pieces written in FX-26, loaded if they are not yet, and told the
    /// program's convention.
    fn own_pieces(&mut self) -> R<()> {
        let fail = crate::front_end_failure;
        // A `load-module`'s path is from where the Rust checker's is.
        crate::syn::set_load_base(self.checker.base_dir.clone());
        crate::syn::set_shared_made(self.shared_made.clone());
        let fasls = self.checker.shared_files.values().filter_map(|f| Some((f.key.clone(), f.fasl.as_ref()?.1.clone()))).collect();
        crate::syn::set_fasl_used(fasls);
        // The reader lowered is the eager reader's alone, loaded when it is
        // wanted (`load_own_reader`): the register code reads.
        if self.front_end_compiled {
            if !self.scheme.is_bound("fx26-native:check-program") {
                self.front_end_as_register_code()?;
            }
        } else if !crate::entries::bound(&self.scheme, "check-program") {
            load_eager_reader(self.scheme.lowered()).map_err(fail)?;
        }
        // The handles below are this call's: released at its end (what
        // was loaded above stays, made before the mark).
        let mark = self.scheme.root_mark();
        let r = (|| {
            let on = self.scheme.make(|_| fixpt_heap::Value::boolean(self.native_convention));
            crate::entries::call(&mut self.scheme, "check-conv-native!", &[on]).map_err(|e| fail(e.to_string()))?;
            crate::entries::call(&mut self.scheme, "compile-conv-native!", &[on]).map_err(|e| fail(e.to_string()))?;
            let on = self.scheme.make(|_| fixpt_heap::Value::boolean(self.globals_effects));
            crate::entries::call(&mut self.scheme, "check-globals-effects!", &[on]).map_err(|e| fail(e.to_string()))?;
            let on = self.scheme.make(|_| fixpt_heap::Value::boolean(self.defer_reruns));
            crate::entries::call(&mut self.scheme, "check-defer-reruns!", &[on]).map_err(|e| fail(e.to_string()))?;
            let on = self.scheme.make(|_| fixpt_heap::Value::boolean(self.checker.syscalls));
            crate::entries::call(&mut self.scheme, "check-syscalls!", &[on]).map_err(|e| fail(e.to_string()))?;
            self.stage_settings();
            Ok(())
        })();
        self.scheme.release_to(mark);
        r
    }

    /// The value of the global `name`, as the forms defined so far make it,
    /// compiled by the compiler written in FX-26 with register code: given
    /// to `f`, with the runtime (see [`crate::syn::with_last_value`]).
    pub fn with_global_value<T>(&mut self, name: &str, f: impl FnOnce(&mut fixpt_runtime::Runtime, fixpt_heap::Value) -> T) -> R<Result<T, String>> {
        self.with_last_value(Input::Text(&format!("{name}\n")), None, f)
    }

    /// The same for the value of expression `exp` (text) as a procedure of
    /// no arguments that computes it.
    pub fn with_thunk<T>(&mut self, exp: &str, f: impl FnOnce(&mut fixpt_runtime::Runtime, fixpt_heap::Value) -> T) -> R<Result<T, String>> {
        self.with_last_value(Input::Text(&format!("(lambda () {exp})\n")), None, f)
    }

    /// The same, for the native runner, of the Rust checker's expression,
    /// handed over: the thunk compiled first by the compiler written in
    /// FX-26, if it compiles them (`native_fx`).
    fn with_native_thunk<T>(&mut self, exp: &Exp, f: impl FnOnce(&mut fixpt_runtime::Runtime, fixpt_heap::Value) -> T) -> R<Result<T, String>> {
        let native = self.native_fx;
        match exp {
            Exp::Text(exp) => self.with_last_value(Input::Text(&format!("(lambda () {exp})\n")), native, f),
            Exp::Form(exp) => {
                let thunk = checking(&mut self.checker, &mut self.scheme, |c| c.thunk_form(exp));
                self.with_last_value(Input::Forms(std::slice::from_ref(&thunk)), native, f)
            }
        }
    }

    /// Whether a definition of `x` names its word for its global, as the
/// compilers do (`name_word_for`, `c-name-for!`): a `lambda`, through a
/// `the` or a convention, not a region's.
fn names_its_word(c: &Checker, mut x: crate::ast::ExpId) -> bool {
    use crate::ast::Exp;
    loop {
        match c.arena.exp_at(x) {
            Exp::PLambda { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => x = *body,
            Exp::Lambda { .. } => return true,
            _ => return false,
        }
    }
}

/// `form` (text), a definition of `name` whose value is `init` (text),
    /// in the native convention: checked, as the next form; `name`'s global
    /// made by the compiler written in FX-26; `init` run as a procedure of
    /// no arguments, by `run`; and its value put in the global. What `run`
    /// did instead, if anything else.
    fn native_define(&mut self, name: &str, form: &Form, init: &Exp, lambda: bool, run: NativeRunner, in_file: Option<(&BuiltInLoad, Span)>) -> R<Result<(), NativeRun>> {
        self.own_pieces()?;
        let standard = self.next_standard()?;
        // What is loaded is loaded, above; the handles below are this
        // definition's, released at its end: kept, the global's cell would
        // keep each old definition alive, its code with it.
        let mark = self.scheme.root_mark();
        let handed = self.hand(std::slice::from_ref(form));
        let r = self.native_define_in(standard, name, crate::syn::Given::Syn(&handed), init, lambda, run, in_file);
        self.scheme.release_to(mark);
        r
    }

    fn native_define_in(
        &mut self,
        standard: Option<fixpt_scheme::Handle>,
        name: &str,
        form: crate::syn::Given<'_>,
        init: &Exp,
        lambda: bool,
        run: NativeRunner,
        in_file: Option<(&BuiltInLoad, Span)>,
    ) -> R<Result<(), NativeRun>> {
        // The Rust checker took the form: the checker written in FX-26
        // refusing it is the two disagreeing, said, not a reason to run it
        // another way, which would hide it (`TODO.md` §97).
        let mut state = self.read_state(&standard);
        let checked = crate::syn::check_only(&mut self.scheme, standard, &mut state, FileId(0), form)?;
        self.keep_state(state);
        if let Err(why) = checked {
            return Err(FxError::at(Span::new(FileId(0), 0, 0), format!("the checkers disagree: the Rust checker takes `{name}`'s definition, and the one written in FX-26 refuses it: {why}")));
        }
        // The value is checked again below, as an expression (and, if the
        // native compiler declines it, the definition as cellular code):
        // under the breaks as this check began, so that a definition this
        // one broke is not refused where its new body calls it.
        self.hold_breaks(true)?;
        self.own_begun = true;
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        let sym = self.scheme.make(|m| m.heap().intern(name));
        let cell = crate::entries::call(&mut self.scheme, "compile-new-global", &[sym]).map_err(fail)?;
        // The global, kept where a collection updates it while `init` runs.
        let mut at = 0;
        self.scheme.make(|m| {
            let c = m.get(cell);
            at = m.heap().push_root(c);
            c
        });
        let fuel = self.step_limit.unwrap_or(u64::MAX >> 1);
        // A lambda's word named for the global, as a definition compiled
        // is (`c-define-lambda`), not for where it is in the thunk: so that
        // a profile, a disassembly or a fault says which procedure. The
        // thunk's, compiled first, `define NAME`, whatever the value: the
        // lambdas inside one that is not a lambda (a module's members) are
        // named within it, `define NAME/member` (`TODO.md` §255), not
        // `lambda/…`. The names let go after, if nothing took them. The
        // lambda so named is the definition's (`compile-defining!`), whose
        // global is written once after: so its calls of itself in tail
        // position loop, as they do in a definition compiled whole.
        let name_word = |s: &mut Self, named: bool| {
            let ns = s.scheme.make(|m| {
                let h = m.heap();
                if named {
                    let thunk = h.intern(&format!("define {name}"));
                    let tail = if lambda { h.intern(name) } else { fixpt_heap::Value::NULL };
                    let tail = if lambda { h.cons(tail, fixpt_heap::Value::NULL) } else { tail };
                    h.cons(thunk, tail)
                } else {
                    fixpt_heap::Value::NULL
                }
            });
            crate::entries::call(&mut s.scheme, "compile-name-word!", &[ns])?;
            let defining = s.scheme.make(|m| {
                let h = m.heap();
                if named && lambda {
                    let n = h.intern(name);
                    h.cons(n, fixpt_heap::Value::NULL)
                } else {
                    fixpt_heap::Value::NULL
                }
            });
            crate::entries::call(&mut s.scheme, "compile-defining!", &[defining]).map(|_| ())
        };
        name_word(self, true).map_err(fail)?;
        let r = self.with_native_thunk(init, |rt, clo| match {
            let (start, compiled) = (std::time::Instant::now(), rt.compile_nanos);
            let ran = run(rt, clo, fuel);
            rt.run_nanos += (start.elapsed().as_nanos() as u64).saturating_sub(rt.compile_nanos - compiled);
            ran
        } {
            NativeRun::Ran(Ok(v)) => {
                let g = rt.heap.root_at(at);
                rt.heap.set_bloblet_slot(g, GLOBAL_VALUE, v);
                // A write, as `global!`'s, which the guards count: the
                // global may be one kept, defined again.
                let n = rt.heap.bloblet_slot(g, GLOBAL_WRITES).as_fixnum();
                rt.heap.set_bloblet_slot(g, GLOBAL_WRITES, fixpt_heap::Value::fixnum(n + 1));
                Ok(())
            }
            other => Err(other),
        });
        self.scheme.runtime_unrooted().heap.pop_roots_to(at);
        // An error in a built-in file's text, said in that file, at its
        // load: not at a place in the program, past its end.
        let r = match (r, in_file) {
            (Err(e), Some((b, at))) => Err(b.said_in(e, at)),
            (r, _) => r,
        };
        name_word(self, false).map_err(fail)?;
        if matches!(r, Ok(Ok(Ok(())))) {
            // A lambda, noted for inlining, as a definition compiled is.
            let sym = self.scheme.make(|m| m.heap().intern(name));
            crate::entries::call(&mut self.scheme, "compile-note-inline!", &[sym]).map_err(fail)?;
        }
        Ok(match r? {
            Ok(done) => done,
            Err(why) => Err(NativeRun::Declined(why)),
        })
    }

    /// Global `name`'s value, if a cellular closure, compiled by `compile`
    /// to a native closure, which the global then holds; or why not.
    /// The globals whose code has a call of global `name` inlined, behind
    /// a guard that `name` still holds what it held when they were
    /// compiled (`,inliners`): what a redefinition of `name` sends back to
    /// calling it. Nothing need be compiled again; it is for knowing.
    pub fn inliners(&mut self, name: &str) -> R<Result<Vec<String>, String>> {
        if self.strategy != Strategy::Cellular {
            return Ok(Err("only compiled code inlines: not on rs-scheme-vm or fx-ast-eval".into()));
        }
        self.own_pieces()?;
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        let cell_of = |s: &mut Self, n: &str| -> R<Option<fixpt_scheme::Handle>> {
            let sym = s.scheme.make(|m| m.heap().intern(n));
            let cells = crate::entries::call(&mut s.scheme, "compile-global-cell", &[sym]).map_err(fail)?;
            let mut found = false;
            let g = s.scheme.make(|m| {
                let cells = m.get(cells);
                found = cells.is_pair();
                if found { m.heap().car(cells) } else { fixpt_heap::Value::FALSE }
            });
            Ok(found.then_some(g))
        };
        let Some(target) = cell_of(self, name)? else { return Ok(Err(format!("`{name}` has no global"))) };
        let mut out = Vec::new();
        let names: Vec<String> = self.checker.value_names().into_iter().map(|n| self.checker.interner.name(n).to_string()).collect();
        // Its own calls of itself, guarded too, are not counted: redefined,
        // it is not called by what it was.
        for n in names.into_iter().filter(|n| n != name) {
            let Some(g) = cell_of(self, &n)? else { continue };
            let mut inlines = false;
            self.scheme.make(|m| {
                let (g, t) = (m.get(g), m.get(target));
                let heap = m.heap();
                inlines = fixpt_runtime::disasm::inlines_global(heap, heap.bloblet_slot(g, GLOBAL_VALUE), t);
                fixpt_heap::Value::FALSE
            });
            if inlines {
                out.push(n);
            }
        }
        out.sort();
        Ok(Ok(out))
    }

    /// Global `name`'s procedure compiled natively, if it holds one:
    /// whether it did (a value of no procedure, such as a module, is let be),
    /// or why it could not be.
    fn compile_global_natively(&mut self, name: Sym, compile: NativeCompiler) -> R<Result<bool, String>> {
        self.released(|s| {
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        let text = s.checker.interner.name(name).to_string();
        let sym = s.scheme.make(|m| m.heap().intern(&text));
        let cells = crate::entries::call(&mut s.scheme, "compile-global-cell", &[sym]).map_err(fail)?;
        let (mut r, mut nanos, mut fx) = (Ok(false), 0, None);
        s.scheme.make(|m| {
            let cells = m.get(cells);
            if !cells.is_pair() {
                r = Err(format!("`{text}` has no global"));
                return fixpt_heap::Value::FALSE;
            }
            let heap = m.heap();
            let g = heap.car(cells);
            let v = heap.bloblet_slot(g, GLOBAL_VALUE);
            // A cellular closure; or, in the native convention, what
            // cellular code makes, a native closure that adapts one
            // (`nclosure`), which the compiler sees through (any other
            // native closure it gives back as it is).
            let kind = |k| v.is_bloblet() && heap.bloblet_kind(v) == fixpt_heap::layout::kind(k);
            if !(kind("cellular-closure") || kind("native-closure")) {
            } else if s.native_fx.is_some() {
                // By the compiler written in FX-26, below: the global and
                // its value rooted while it runs.
                fx = Some((g, v));
            } else {
                let start = std::time::Instant::now();
                let compiled = compile(heap, v);
                nanos = start.elapsed().as_nanos() as u64;
                // The same procedure, in the other convention: not counted
                // as a write, so that what was compiled assuming the global
                // holds it still holds (`global-guard`).
                match compiled {
                    Ok(native) => {
                        heap.set_bloblet_slot(g, GLOBAL_VALUE, native);
                        r = Ok(true);
                    }
                    Err(why) => r = Err(why),
                }
            }
            fixpt_heap::Value::FALSE
        });
        if let (Some(compile_fx), Some((g, v))) = (s.native_fx, fx) {
            let (g, v) = (s.scheme.make(|_| g), s.scheme.make(|_| v));
            let start = std::time::Instant::now();
            let compiled = compile_fx(&mut s.scheme, v);
            nanos = start.elapsed().as_nanos() as u64;
            match compiled {
                Ok(native) => {
                    s.scheme.make(|m| {
                        let (g, native) = (m.get(g), m.get(native));
                        m.heap().set_bloblet_slot(g, GLOBAL_VALUE, native);
                        fixpt_heap::Value::FALSE
                    });
                    r = Ok(true);
                }
                Err(why) => r = Err(why),
            }
        }
        s.scheme.runtime_unrooted().compile_nanos += nanos;
        Ok(r)
        })
    }

    /// Run `f`, then release the handles it made (and the roots it pushed):
    /// for work done for one form, whose handles would otherwise root what
    /// they hold for the rest of the session. Anything that must last (what
    /// a lazy load makes, `standard26`) is made before.
    /// What a type of `p`'s rep naming abbreviations `names` is given of
    /// them: each one's place among its rep's types, and its type here,
    /// where it means what it meant.
    fn fasl_seeds(&mut self, p: &ProgramFasl, names: &[String]) -> Vec<(usize, crate::ast::TyId)> {
        let mut out = Vec::new();
        for n in names {
            let Some(&(_, i)) = p.rep_aliases.iter().find(|(m, _)| m == n) else { continue };
            let known = p.alias_types.borrow().get(n).copied();
            let t = match known {
                Some(t) => t,
                None => {
                    let t = self.checker.with_fasl_selects(|c| {
                        let a = c.interner.intern(n);
                        let digest = p.alias_digests.get(n)?;
                        c.fasl_alias_is(a, *digest).then_some(())?;
                        c.type_named(a)
                    });
                    p.alias_types.borrow_mut().insert(n.clone(), t);
                    t
                }
            };
            if let Some(t) = t {
                out.push((i, t));
            }
        }
        out
    }

    /// The types of `p`'s rep in the checker written in FX-26, by id,
    /// imported once (`import-types`); none if they could not be.
    fn fasl_fx_types(&mut self, p: &ProgramFasl) {
        if p.fx_types.borrow().is_some() {
            return;
        }
        let ids = p.reps.as_ref().and_then(|b| crate::syn::import_types(&mut self.scheme, b).ok()).filter(|ids| !ids.is_empty());
        *p.fx_types.borrow_mut() = Some(ids);
    }

    fn released<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.scheme.root_mark();
        let r = f(self);
        self.scheme.release_to(mark);
        r
    }

    /// `text` checked and compiled as the next form of this session's
    /// program, and run: its value, to `f`.
    fn with_last_value<T>(&mut self, input: Input<'_>, native: Option<NativeFx>, f: impl FnOnce(&mut fixpt_runtime::Runtime, fixpt_heap::Value) -> T) -> R<Result<T, String>> {
        self.own_pieces()?;
        self.scheme.set_step_limit(None);
        let standard = self.next_standard()?;
        self.released(|s| {
        let on = s.scheme.make(|_| fixpt_heap::Value::TRUE);
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        crate::entries::call(&mut s.scheme, "compile-registers!", &[on]).map_err(fail)?;
        // Its register code said to come from this session's texts, a
        // source (`crate::sources`): what this compile queues, made after,
        // too, so until the next.
        fixpt_heap::regcode::set_source(s.source());
        let handed = s.handed(input);
        let given = input.given(&handed, 0);
        let mut state = s.read_state(&standard);
        let r = crate::syn::with_last_value(&mut s.scheme, standard, &mut state, FileId(0), given, native, f);
        s.keep_state(state);
        s.own_begun |= !matches!(&r, Ok(Err(m)) if m.starts_with("check:"));
        let off = s.scheme.make(|_| fixpt_heap::Value::boolean(s.register_code));
        crate::entries::call(&mut s.scheme, "compile-registers!", &[off]).map_err(fail)?;
        s.scheme.set_step_limit(s.step_limit);
        r
        })
    }

    /// Check `text` with the checker written in FX-26 (read and parsed in
    /// FX-26 too): see [`crate::syn::check_with_fx26_checker`].
    pub fn check_with_own_checker(&mut self, text: &str) -> R<crate::syn::Checked26> {
        self.shared_made.clear();
        self.own_pieces()?;
        // Generous, but a checker that loops is an error, not a hang.
        self.scheme.set_step_limit(Some(2_000_000_000));
        let standard = self.standard26()?;
        let r = crate::syn::check_with_fx26_checker(&mut self.scheme, standard, FileId(0), text);
        self.scheme.set_step_limit(self.step_limit);
        r
    }

    /// Each name the program the checker written in FX-26 checked last
    /// defines, and its type's rep in its binary form (`checked-reps`,
    /// `docs/research/heap-types.md`): for comparing the two checkers by
    /// reps.
    pub fn own_checked_reps(&mut self) -> R<Vec<(String, Vec<u8>)>> {
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        let reps = crate::entries::call(&mut self.scheme, "checked-reps", &[]).map_err(fail)?;
        let mut out = Vec::new();
        self.scheme.make(|m| {
            let l = m.get(reps);
            let heap = m.heap();
            for p in heap.list_to_vec(l).unwrap_or_default() {
                let name = heap.symbol_name(heap.product_field(p, 1));
                let b = heap.product_field(p, 2);
                out.push((name, (0..heap.bytevector_len(b)).map(|i| heap.bytevector_ref(b, i)).collect()));
            }
            fixpt_heap::Value::NULL
        });
        Ok(out)
    }

    /// The same, each rep imported by the checker written in FX-26 and
    /// exported again (`checked-reps-again`): each name, the rep, and the
    /// rep again.
    pub fn own_checked_reps_again(&mut self) -> R<Vec<(String, Vec<u8>, Vec<u8>)>> {
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        let reps = crate::entries::call(&mut self.scheme, "checked-reps-again", &[]).map_err(fail)?;
        let mut out = Vec::new();
        self.scheme.make(|m| {
            let l = m.get(reps);
            let heap = m.heap();
            let bytes = |b: fixpt_heap::Value| (0..heap.bytevector_len(b)).map(|i| heap.bytevector_ref(b, i)).collect::<Vec<u8>>();
            for p in heap.list_to_vec(l).unwrap_or_default() {
                out.push((heap.symbol_name(heap.product_field(p, 1)), bytes(heap.product_field(p, 2)), bytes(heap.product_field(p, 3))));
            }
            fixpt_heap::Value::NULL
        });
        Ok(out)
    }

    /// What the checker written in FX-26 noted of the effects of what it
    /// last checked (`checked-effects`): each expression's start, end (in
    /// characters) and effect summary, newest first; two at one span apart.
    pub fn own_effect_summaries(&mut self) -> R<Vec<(i64, i64, i64)>> {
        self.released(|s| {
        let fail = |e: fixpt_scheme::SessionError| FxError::at(Span::new(FileId(0), 0, 0), e.to_string());
        let notes = crate::entries::call(&mut s.scheme, "checked-effects", &[]).map_err(fail)?;
        let mut out = Vec::new();
        s.scheme.make(|m| {
            let mut l = m.get(notes);
            let heap = m.heap();
            while l.is_pair() {
                let p = heap.car(l);
                // Its expression's identity (`k-at`), and the summary
                // (`n-summary`, a sum, its value a product of one field).
                let (at, noted) = (heap.product_field(p, 1), heap.product_field(p, 2));
                let summary = heap.product_field(heap.sum_payload(noted), 1).as_fixnum();
                out.push((heap.product_field(at, 1).as_fixnum(), heap.product_field(at, 2).as_fixnum(), summary));
                l = heap.cdr(l);
            }
            fixpt_heap::Value::FALSE
        });
        Ok(out)
        })
    }

    /// Compile `text` to a cellular word with the compiler written in FX-26
    /// (read and parsed in FX-26 too), and run it on the cellular machine:
    /// its value as Scheme would write it, or `!! ` and why not.
    pub fn compile_with_own_compiler(&mut self, text: &str) -> R<String> {
        self.compile_with_own_compiler_showing(text, false).map(|(out, _)| out)
    }

    /// The checker's start for the next form of this session's program:
    /// the initial environment, if it has not begun; else none, so that the
    /// form is checked after the ones before.
    fn next_standard(&mut self) -> R<Option<fixpt_scheme::Handle>> {
        if self.own_begun { Ok(None) } else { self.standard26().map(Some) }
    }

    /// The state a call that read left (`syn.rs`).
    fn keep_state(&mut self, state: crate::ids::State) {
        self.own_state = state.at;
    }

    /// What the checker written in FX-26 reads the next text in, as this
    /// session keeps it ([`Self::read_state`]).
    pub fn own_reading_state(&self) -> crate::ids::State {
        self.read_state(&None)
    }

    /// Program forms `text`, after expansion, each with its local value
    /// binders renamed as the FX-26 expander's walk finds their scopes
    /// (`macros-walk.fx`'s `walked-forms`): for holding the two walks to
    /// one another (`tests/scopes.rs`).
    pub fn own_program_walked(&mut self, text: &str) -> R<Vec<String>> {
        self.own_strings_of("program-walked", text)
    }

    /// Program forms `text`, after expansion, each with what each module it
    /// opens was relied on for written in, as the FX-26 expander finds it
    /// (`macros-shapes.fx`'s `shaped-forms`): for holding the two
    /// expanders' records to one another (`tests/scopes.rs`).
    /// The files its loads read are read from `dir`.
    pub fn own_program_shaped(&mut self, text: &str, dir: Option<std::path::PathBuf>) -> R<Vec<String>> {
        self.own_pieces()?;
        crate::syn::set_load_base(dir);
        let supplied = crate::syn::supply_loaded(&mut self.scheme, FileId(0), text);
        crate::syn::set_load_base(None);
        supplied?;
        self.own_strings_of("program-shaped", text)
    }

    /// One checker for macros, step 2b: the kernel's forms as constructors
    /// over worlds, as the FX-26 expander says them (`macros-templates.fx`'s
    /// `kernel-worlds`), for holding them to the Rust one's.
    pub fn own_kernel_worlds(&mut self) -> R<Vec<String>> {
        self.own_strings_of("elaborator-said", "")
    }

    /// The library of step 2b as the FX-26 expander writes it
    /// (`macros-templates.fx`'s `kernel-library`), and each constructor it
    /// cannot write yet, and why.
    pub fn own_kernel_library(&mut self) -> R<(String, Vec<String>)> {
        let mut out = self.own_strings_of("elaborator-said", "library")?;
        let lib = if out.is_empty() { String::new() } else { out.remove(0) };
        Ok((lib, out))
    }

    /// What FX-26 global `entry` makes of `text`: a list of strings.
    fn own_strings_of(&mut self, entry: &str, text: &str) -> R<Vec<String>> {
        self.own_pieces()?;
        let mark = self.scheme.root_mark();
        let t = self.scheme.make(|m| m.heap().make_string(text));
        // Told whether `text` is the front end's own (`syn::told_own`).
        let r = crate::syn::told_own(&mut self.scheme, |s| Ok(crate::entries::call(s, entry, &[t])))?;
        let out = r.map(|r| {
            self.scheme.view(|v| v.get(r).list().unwrap_or_default().into_iter().map(|x| x.string().unwrap_or_default()).collect::<Vec<String>>())
        });
        self.scheme.release_to(mark);
        out.map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e.to_string()))
    }

    /// The switches the checker written in FX-26 is set to, as it writes
    /// them itself (`checked-settings`): [`crate::ids::Settings::text`]'s.
    pub fn own_settings_text(&mut self) -> R<String> {
        self.own_pieces()?;
        let mark = self.scheme.root_mark();
        let r = crate::entries::call(&mut self.scheme, "checked-settings", &[]);
        let text = r.map(|r| self.scheme.view(|v| v.get(r).string().unwrap_or_default()));
        self.scheme.release_to(mark);
        text.map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e.to_string()))
    }

    /// What the checker written in FX-26 reads the next text in: the
    /// standard environment's if it begins again (`standard`,
    /// [`crate::ids::standard_state`]), else the state the texts it kept before
    /// left; and the switches it is set to (`own_pieces`, `check_built_in`).
    /// Each call that reads leaves the state after in it, kept as
    /// `own_state` (`syn.rs`, [`crate::ids::State`]).
    fn read_state(&self, standard: &Option<fixpt_scheme::Handle>) -> crate::ids::State {
        crate::ids::State {
            at: if standard.is_some() { crate::ids::standard_state() } else { self.own_state },
            settings: crate::ids::Settings {
                native: self.native_convention,
                globals_effects: self.globals_effects,
                defer_reruns: self.defer_reruns,
                syscalls: self.checker.syscalls,
                built_in: self.built_in_depth > 0,
            },
        }
    }

    /// `text`, one form, as the next of this session's program: checked
    /// after the forms before, compiled against the globals they made, and
    /// run; as [`compile_with_own_compiler_showing`](Self::compile_with_own_compiler_showing).
    fn compile_form_showing(&mut self, input: Input<'_>, show: bool) -> R<(String, Option<String>)> {
        self.own_pieces()?;
        let standard = self.next_standard()?;
        let r = self.compile_showing_in(standard, input, show);
        self.own_begun |= !matches!(&r, Ok((out, _)) if out.starts_with("!! check:"));
        r
    }

    /// The same, and, if `show`, the words it made, disassembled. A whole
    /// program: the checker begins again.
    pub fn compile_with_own_compiler_showing(&mut self, text: &str, show: bool) -> R<(String, Option<String>)> {
        self.shared_made.clear();
        self.processes_forgotten();
        self.own_pieces()?;
        let standard = self.standard26()?;
        self.own_begun = false;
        // The compiler, too, sees none of the globals made before.
        crate::entries::call(&mut self.scheme, "compile-forget-globals!", &[])
            .map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e.to_string()))?;
        self.compile_showing_in(Some(standard), Input::Text(text), show)
    }

    fn compile_showing_in(&mut self, standard: Option<fixpt_scheme::Handle>, input: Input<'_>, show: bool) -> R<(String, Option<String>)> {
        self.own_pieces()?;
        self.released(|s| {
        s.scheme.set_step_limit(None);
        let on = s.scheme.make(|_| fixpt_heap::Value::boolean(s.register_code));
        crate::entries::call(&mut s.scheme, "compile-registers!", &[on])
            .map_err(|e| FxError::at(Span::new(FileId(0), 0, 0), e.to_string()))?;
        let handed = s.handed(input);
        let given = input.given(&handed, 0);
        let mut state = s.read_state(&standard);
        let r = crate::syn::compile_with_fx26_compiler_showing(&mut s.scheme, standard, &mut state, FileId(0), given, show, s.step_limit);
        s.keep_state(state);
        s.scheme.set_step_limit(s.step_limit);
        r
        })
    }

    /// [`run_program`](Self::run_program), reading with the reader written
    /// in FX-26: nothing of the Rust reader on the way.
    pub fn run_program_read_by_fx26(&mut self, text: &str) -> R<Result<String, String>> {
        let forms = self.read_with_own_reader(text)?;
        let mut last = Ok(String::new());
        for out in self.run_forms(&forms)? {
            let out = out?;
            match out.value {
                Ok(Some(v)) => last = Ok(v),
                Ok(None) => {}
                Err(e) => return Ok(Err(e)),
            }
        }
        Ok(last)
    }

    /// A REPL's entry `text`, named `name`, read as the session's next: its
    /// forms' places are in the session's text, past every entry before.
    pub fn read_entry(&mut self, name: &str, text: &str) -> R<Vec<Form>> {
        let start = self.session_text.len();
        self.entries.push((self.session_text.chars().count(), name.to_string()));
        self.session_text.push_str(text);
        self.session_text.push('\n');
        // A new expansion (`expansion`), the namespace of the one before ended.
        crate::phase1::Phase1::end_current(self.scheme.runtime_unrooted());
        let whole = self.session_text.clone();
        self.expansion(|s| checking(&mut s.checker, &mut s.scheme, |c| c.read_in_from(FileId(0), &whole, start)))
    }

    /// `text` read as the next entry would be, the session left as it was
    /// (the REPL's reading as one types): its forms, and where it starts,
    /// in characters, as spans are (`crate::chars`).
    pub fn read_trial(&mut self, text: &str) -> R<(Vec<Form>, usize)> {
        let start = self.session_text.len();
        let whole = format!("{}{text}", self.session_text);
        let chars = self.session_text.chars().count();
        Ok((checking(&mut self.checker, &mut self.scheme, |c| c.read_in_from(FileId(0), &whole, start))?, chars))
    }

    /// Where `span`, of what an entry read, is: the entry's name, and the
    /// line and column there, each from 1.
    pub fn place(&self, span: fixpt_read::Span) -> (String, usize, usize) {
        let at = span.start as usize;
        let k = self.entries.partition_point(|(s, _)| *s <= at).max(1) - 1;
        let Some((start, name)) = self.entries.get(k) else { return (String::from("<fx26>"), 1, 1) };
        let text = &self.session_text[crate::chars::byte_at(&self.session_text, *start)..];
        let (line, col) = crate::chars::line_col(text, at - start);
        (name.clone(), line, col)
    }

    /// The text of `span`, of what an entry read.
    pub fn session_text_at(&self, span: fixpt_read::Span) -> &str {
        crate::chars::slice(&self.session_text, span)
    }

    /// Where the entry that `span` is in starts in the session's text, in
    /// characters, as spans are (`crate::chars`).
    pub fn entry_start(&self, span: fixpt_read::Span) -> usize {
        let k = self.entries.partition_point(|(s, _)| *s <= span.start as usize).max(1) - 1;
        self.entries.get(k).map_or(0, |(s, _)| *s)
    }

    /// Run a whole program, and the value of its last expression. Its
    /// definitions may refer to each other in any order: see
    /// `Checker::declare_ahead`.
    pub fn run_program(&mut self, text: &str) -> R<Result<String, String>> {
        let forms = self.read_program(FileId(0), text)?;
        let mut last = Ok(String::new());
        for out in self.run_forms(&forms)? {
            let out = out?;
            match out.value {
                Ok(Some(v)) => last = Ok(v),
                Ok(None) => {}
                Err(e) => return Ok(Err(e)),
            }
        }
        Ok(last)
    }
}

/// A built-in module file's text as a `module`, if `init` loads one that
/// takes no parameters (`(load-module "fx26:processes.fx")`): what a
/// hidden global of a load is defined as natively, so that the file's
/// procedures are in the convention the program's are. Loaded, they would
/// be compiled apart, as cellular code, and a continuation captured in one
/// called from the program (a process's `receive`) could not be taken
/// across the call between the conventions.
///
/// Its items as a module file's are read (`Checker::built_in_items`): if it
/// defines macros of its own, expanded where it uses them and their
/// definitions left out, as its load on any other machine reads it; else
/// its text as written, so that a place in it is the file's.
fn built_in_load(init: &Form, c: &mut Checker) -> R<Option<BuiltInLoad>> {
    let Some(items) = c.items_of(init) else { return Ok(None) };
    let [head, path] = &items[..] else { return Ok(None) };
    if !c.sym_of(head).is_some_and(|h| c.interner.name(h) == "load-module") {
        return Ok(None);
    }
    let Some(path) = c.string_of(path) else { return Ok(None) };
    let Some(text) = crate::built_in_module(&path) else { return Ok(None) };
    built_in_load_of(&path, text, init.span(), c)
}

/// [`built_in_load`] of the built-in file `path`, its text `text`, loaded at
/// `at`.
fn built_in_load_of(path: &str, text: &str, at: Span, c: &mut Checker) -> R<Option<BuiltInLoad>> {
    if text.contains("(module-parameters") {
        return Ok(None);
    }
    let said = |e: FxError| FxError::at(at, format!("in `{path}`: {}", e.message));
    let items = c.syn(|c| Ok::<_, FxError>(c.built_in_items(text)?.map(|items| items.iter().map(|i| i.written(&c.interner)).collect::<Vec<_>>())));
    let (body, expanded) = match items.map_err(said)? {
        None => (text.to_string(), false),
        Some(items) => (items.join("\n"), true),
    };
    Ok(Some(BuiltInLoad { path: path.to_string(), text: format!("(module\n{body}\n)"), expanded }))
}

/// A built-in module file's load, defined natively (`built_in_load`): its
/// path, the `module` its items are, and whether they are its own macros'
/// expansions, not its text as written.
struct BuiltInLoad {
    path: String,
    text: String,
    expanded: bool,
}

impl BuiltInLoad {
    /// Error `e` of the `module` this load is defined as, said in its file,
    /// at `at`, the load: a place in the file as written, `line:column`,
    /// unless its items are its macros' expansions, which have none of its.
    fn said_in(&self, e: FxError, at: Span) -> FxError {
        if self.expanded {
            return FxError::at(at, format!("in `{}` (its own macros expanded): {}", self.path, e.message));
        }
        // Past `(module` and its line.
        let skip = "(module\n".chars().count();
        let k = (e.span.start as usize).saturating_sub(skip);
        let before: String = self.text.chars().skip(skip).take(k).collect();
        let line = before.matches('\n').count() + 1;
        let col = before.chars().rev().take_while(|c| *c != '\n').count() + 1;
        FxError::at(at, format!("in `{}`, {line}:{col}: {}", self.path, e.message))
    }
}

/// A definition's type, if it says one, and initializer, when `form` is
/// `(define name [type] init)` of `name`; not one of the forms that define
/// names of their own (`define-generative`'s coercions, say).
fn definition_init(form: &Form, c: &mut Checker, name: Sym) -> Option<(Option<Form>, Form)> {
    let mut items = c.items_of(form)?;
    let is = |c: &Checker, s: &Form, n: &str| c.sym_of(s).is_some_and(|x| c.interner.name(x) == n);
    if !((is(c, items.first()?, "define") || is(c, items.first()?, "define*")) && is(c, items.get(1)?, c.interner.name(name))) {
        return None;
    }
    match items.len() {
        3 => items.pop().map(|init| (None, init)),
        4 => {
            let init = items.pop()?;
            Some((items.pop(), init))
        }
        _ => None,
    }
}

/// The path of `(compile-file "path")`, if `form` is one, and whether it
/// is `(compile-file "path" program)`, a program's file.
fn compile_file_form(form: &Form, c: &mut Checker) -> Option<(String, bool)> {
    let items = c.items_of(form)?;
    let is = |c: &Checker, s: &Form, n: &str| c.sym_of(s).is_some_and(|x| c.interner.name(x) == n);
    let (head, path, program) = match &items[..] {
        [head, path] => (head, path, false),
        [head, path, kind] if is(c, kind, "program") => (head, path, true),
        _ => return None,
    };
    if !is(c, head, "compile-file") {
        return None;
    }
    Some((c.string_of(path)?, program))
}

/// Reps `each` (binary forms, some none) as one rep of the types of those
/// that are (`fixpt_reps::fill::combine`, its root `reps.rs`'s
/// `FASL_TYPES`), and each one's place in it; none and none if none is.
fn combined_reps(each: &[Option<Vec<u8>>]) -> (Option<Vec<u8>>, Vec<Option<usize>>) {
    let decoded: Vec<Option<fixpt_reps::Rep>> = each.iter().map(|b| b.as_ref().and_then(|b| fixpt_reps::binary::decode(b, false).ok())).collect();
    let mut at = Vec::with_capacity(each.len());
    let mut parts = Vec::new();
    for r in &decoded {
        at.push(r.as_ref().map(|r| {
            parts.push(r);
            parts.len() - 1
        }));
    }
    match fixpt_reps::fill::combine(crate::reps::FASL_TYPES, &parts) {
        Ok(r) if !parts.is_empty() => (Some(fixpt_reps::binary::encode(&r)), at),
        _ => (None, vec![None; each.len()]),
    }
}

/// A definition's form's text's digest, as its stamp takes it
/// (`definition_stamps`).
fn form_digest(form: &Form, c: &Checker) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    c.written(form).hash(&mut h);
    h.finish()
}


#[cfg(test)]
mod built_in_tests {
    use super::*;

    /// A built-in file with a macro of its own, hidden, defined natively
    /// (`built_in_load`): its uses expanded, its definition left out, as a
    /// module file is read on every other machine (`TODO.md` §248).
    #[test]
    fn a_built_in_files_own_macros_are_expanded_and_left_out() {
        let text = "(hide (define-syntax twice (macro (_ expr) expr) (syntax-rules ((_ e) (let ((v e)) (+ v v))))))\n(define four int (twice 2))\n";
        let mut c = Checker::new();
        let load = built_in_load_of("fx26:own.fx", text, Span::new(FileId(0), 0, 0), &mut c).expect("reads").expect("a load");
        assert!(load.expanded, "{}", load.text);
        assert!(!load.text.contains("define-syntax") && !load.text.contains("twice"), "{}", load.text);
        assert!(load.text.starts_with("(module\n") && load.text.contains("(define four int"), "{}", load.text);
        // None of its own: its text as written.
        let plain = built_in_load_of("fx26:plain.fx", "(define four int 4)\n", Span::new(FileId(0), 0, 0), &mut c).expect("reads").expect("a load");
        assert!(!plain.expanded && plain.text == "(module\n(define four int 4)\n\n)", "{}", plain.text);
    }

    /// An error in a built-in file's text, defined natively, said in that
    /// file at its line and column, not at a place in the program
    /// (`TODO.md` §248).
    #[test]
    fn an_error_in_a_built_in_file_is_said_in_it() {
        let load = BuiltInLoad { path: "fx26:x.fx".into(), text: "(module\n(define a int 1)\n  (oops)\n)".into(), expanded: false };
        let at = "(module\n(define a int 1)\n  ".chars().count() as u32;
        let e = load.said_in(FxError::at(Span::new(FileId(0), at, at + 6), "bad"), Span::new(FileId(0), 0, 3));
        assert_eq!(e.message, "in `fx26:x.fx`, 2:3: bad");
        assert_eq!((e.span.start, e.span.end), (0, 3));
        let expanded = BuiltInLoad { expanded: true, ..load };
        let e = expanded.said_in(FxError::at(Span::new(FileId(0), at, at + 6), "bad"), Span::new(FileId(0), 0, 3));
        assert_eq!(e.message, "in `fx26:x.fx` (its own macros expanded): bad");
    }
}

#[cfg(test)]
mod sweep_tests {
    use super::*;

    /// A sweep keeps every cache of this build, however long since it was
    /// written, and files still being written, however many; of other
    /// builds, the `CACHE_BUILDS` most recently used, whole.
    #[test]
    fn a_sweep_keeps_this_builds_caches_and_files_being_written() {
        let dir = std::env::temp_dir().join(format!("fixpt-sweep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("made");
        let this = env!("FIXPT_BUILD_HASH");
        let ago = |s: u64| std::time::SystemTime::now() - std::time::Duration::from_secs(s);
        let file = |name: &str, at: std::time::SystemTime| {
            let p = dir.join(name);
            std::fs::write(&p, b"x").expect("written");
            let f = std::fs::File::options().write(true).open(&p).expect("opened");
            f.set_times(std::fs::FileTimes::new().set_accessed(at).set_modified(at)).expect("timed");
        };
        // This build's, the oldest of all.
        file(&format!("front-end-{this}-native.img"), ago(3600 * 20));
        file(&format!("front-end-{this}-reader-0000000000000001.code"), ago(3600 * 20));
        // Other builds', the one `i` hours old, two files each.
        for i in 1..=CACHE_BUILDS + 2 {
            file(&format!("front-end-{i:016x}-native.img"), ago(3600 * i as u64));
            file(&format!("front-end-{i:016x}-cellular.img"), ago(3600 * i as u64));
        }
        // Many being written at once, by as many processes.
        for pid in 0..20 {
            file(&format!("front-end-{this}-native.tmp{pid}"), ago(0));
        }
        sweep_cache(&dir);
        let left = |name: &str| dir.join(name).exists();
        assert!(left(&format!("front-end-{this}-native.img")) && left(&format!("front-end-{this}-reader-0000000000000001.code")));
        assert!((0..20).all(|pid| left(&format!("front-end-{this}-native.tmp{pid}"))));
        for i in 1..=CACHE_BUILDS + 2 {
            let kept = i <= CACHE_BUILDS;
            assert_eq!(left(&format!("front-end-{i:016x}-native.img")), kept, "build {i}");
            assert_eq!(left(&format!("front-end-{i:016x}-cellular.img")), kept, "build {i}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
