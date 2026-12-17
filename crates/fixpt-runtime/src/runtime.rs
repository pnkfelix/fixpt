//! Session-wide state: the heap, the interners, and the handful of well-known
//! objects the primitives need to reach.

use crate::error::{Outcome, Thrown};
use fixpt_heap::{Heap, ObjType, Value};
use fixpt_read::{Interner, SourceMap};

/// Where `display` and `write` go.
pub enum Sink {
    /// Straight to the process's standard output — the REPL.
    Stdout,
    /// Accumulated in a buffer — tests, and `with-output-to-string`.
    Buffer(String),
}

pub struct Runtime {
    pub heap: Heap,
    /// Compile-time symbol names. Distinct from the heap's symbol table, which
    /// holds runtime symbol *objects*; this one is unaffected by collection.
    pub interner: Interner,
    pub sources: SourceMap,
    pub out: Sink,
    /// The world an FX-26 program's I/O primitives touch (`TODO.md` §84).
    pub world: crate::world::World,
    /// Data descriptions compiled (`data::PlanCache`).
    pub data_plans: crate::data::PlanCache,
    /// Where `%open-input-file` resolves a relative path.
    pub file_base: std::path::PathBuf,

    /// Root index of the record type used for R7RS error objects. Held as a
    /// root index rather than a `Value` so it survives collection — and so it
    /// survives a heap image, since roots are dumped in order and indices stay
    /// valid.
    error_rtd_root: usize,

    /// How `%run-word` runs a cellular word: the cellular machine lives in
    /// `fixpt-engine`, above this crate, which installs it.
    pub run_word: Option<RunWord>,
    /// How `%run-front-end` runs the FX-26 front end compiled
    /// (`Fx26Session::front_end_as_register_code`): a machine that runs
    /// register code, whatever machine runs the program; `run_word` if none.
    pub front_end_run_word: Option<RunWord>,
    /// How a word's machine code, made by the compiler written in FX-26
    /// (`native.fx`), is placed in the native machine that `run_word` runs
    /// on (`fixpt-native` installs it). None: that machine, if it compiles,
    /// makes its own, with the compiler written in Rust.
    pub place_code: Option<PlaceCode>,
    /// How that machine shows a word's machine code, or what stands for it
    /// (`,disassemble-asm`); none for a machine that has none.
    pub machine_code: Option<MachineCode>,
    /// Whether `%disassemble` shows it too.
    pub show_machine_code: bool,
    /// How a closure of code in the native convention is shown: its machine
    /// code (`fixpt-native`, above this crate, installs it).
    pub native_code: Option<MachineCode>,
    /// How a cellular machine calls a closure of code in the native
    /// convention (`fixpt-native` installs it): its value, or why it
    /// stopped. None: such a call is a type error.
    pub call_native: Option<CallNative>,
    /// How `%fx26-convert` makes an adapter (`fixpt-native` installs it):
    /// a procedure of the other convention that calls the one given.
    /// None: no procedure of the other convention can be made here.
    pub adapt: Option<Adapt>,
    /// How `%fx26-type-at` checks a text (`fixpt-fx26` installs it): the
    /// checker is above this crate. None: it says there is no checker.
    pub type_at: Option<TypeAt>,
    /// How `%fx26-stage` checks and compiles code a program gives
    /// (`stage`, `docs/research/eval.md`; `fixpt-fx26` installs it): the
    /// front end is above this crate. None: it says it cannot.
    pub stage: Option<Stage>,
    /// How `%fx26-stage-lower` checks and lowers code a program gives
    /// (`stage` lowered: `fixpt-fx26` installs it): a datum, or the
    /// refusal. None: it says it cannot.
    pub stage_lower: Option<StageLower>,
    /// How `%fx26-stage-wrap` wraps code a program gives, for the
    /// evaluator written in FX-26 to check and run (`fixpt-fx26` installs it).
    pub stage_wrap: Option<StageWrap>,
    /// How sessions' primitives (`%fx26-session-…`) do what needs a
    /// checker (`fixpt-fx26` installs it): by the operation's name.
    pub sessions: Option<Sessions>,
    /// How `%fx26-call-procedural` calls a procedural macro's transformer
    /// for the expander written in FX-26, in the expansion's phase-1
    /// namespace (`fixpt-fx26` installs it: `phase1::call_procedural`).
    pub procedural: Option<Procedural>,
    /// How the procedure staged code makes is compiled as the program's
    /// own procedures are, where they are native code (`stage`, Heist's
    /// request, `TODO.md` §201; the CLI installs it, by the machine's
    /// native compiler, Rust's or FX-26's): a native closure, or why not,
    /// when it stays cellular. None: staged code runs as the cellular code
    /// it is compiled to, as the program's does.
    pub stage_native: Option<StageNative>,
    /// Where a path a staged `load-module` names is from, if relative
    /// (`stage-directory!`; the CLI's, the directory of the program run).
    /// None: the working directory's.
    pub stage_dir: Option<std::path::PathBuf>,
    /// How `%fx26-dump-heap` dumps the heap to a file, with the procedure a
    /// resumed run starts at (`TODO.md` §189; `fixpt-fx26` installs it,
    /// where its front end is native code). None: it says it cannot.
    pub dump_heap: Option<DumpHeap>,
    /// How many steps (cells, or polls in machine code) a run of a word by
    /// `run_word` may take before it stops; unlimited unless set, as the
    /// FX-26 REPL sets it from its step limit for the run of a form.
    pub word_fuel: u64,
    /// Nanoseconds spent running forms' code, as the FX-26 REPL runs it
    /// (natively, or a cellular word), checking and compiling left out:
    /// what `,time` reports.
    pub run_nanos: u64,
    /// Nanoseconds spent compiling them: by the compiler written in FX-26,
    /// and to machine code.
    pub compile_nanos: u64,
    /// The root of what a preload put in the heap before anything else
    /// (`new_preloaded`), if it put anything.
    pub preloaded: Option<usize>,
}

/// Run cellular word `word` with `args` on its data stack; its value, or
/// why it stopped.
pub type RunWord = fn(&mut Runtime, Value, &[Value]) -> Result<Value, String>;

/// Place `code`, a word's machine code, in a machine's code space, and make
/// the word's entry name it; `starts[i]` is where cell `i`'s code starts,
/// in bytes, or -1. Bytes, since instructions are 4 bytes on arm64 and of
/// any length on x86_64.
pub type PlaceCode = fn(&mut Heap, Value, &[u8], &[i64]) -> Result<(), String>;

/// Call native closure `closure` with `args`: its value, or how it left.
/// Every value the caller holds must be rooted, since the call may collect.
pub type CallNative = fn(&mut Runtime, Value, &[Value]) -> Result<Value, NativeExit>;

/// An adapter of procedure `f`, of `arity` arguments, as `AdaptTo` says:
/// a procedure of that convention that calls `f`; or why none could be
/// made.
pub type Adapt = fn(&mut Runtime, Value, usize, AdaptTo) -> Result<Value, String>;

/// What an adapter (`Adapt`) makes of a procedure (`TODO.md` §352,
/// `docs/research/convention-states.md`).
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum AdaptTo {
    /// A cellular closure, of a native one.
    Cellular,
    /// A native closure, of a cellular one.
    Native,
    /// A native closure of the other state, its heap's next word and limit
    /// in registers, of a native closure of the program's own state: it
    /// gives the next word back to its home, calls, and takes both again.
    IntoHeld,
    /// A native closure of the program's own state, of one of the other:
    /// it takes the next word and limit from their homes, calls, and gives
    /// the next word back.
    OutOfHeld,
}

/// What `%fx26-convert` is given (its second operand) for a conversion:
/// the procedure's arity times `CONVERT_ARITY`, plus what it is converted
/// to (`docs/research/native-conventions.md`, "Conventions in types";
/// `TODO.md` §352). The checkers say it (`NodeFacts::conversion_code`,
/// `k-convert-at`), the compilers pass it on.
pub mod convert {
    /// The procedure's arity, times this.
    pub const ARITY: i64 = 8;
    /// To the cellular convention, from the program's own state.
    pub const CELLULAR: i64 = 1;
    /// To the native convention, from the program's own state.
    pub const NATIVE: i64 = 2;
    /// To the other state's native convention, from the program's own.
    pub const HELD: i64 = 3;
    /// To the cellular convention, from the other state's.
    pub const HELD_TO_CELLULAR: i64 = 5;
    /// To the native convention (or `fx`), from the other state's.
    pub const HELD_TO_NATIVE: i64 = 6;
}
/// How FX-26's `type-at` asks the checker (Heist's, `FIXPT-CHANGES.md` F3):
/// of program text, the innermost expression at a character, and its type,
/// as `%fx26-type-at` says it.
pub type TypeAt = fn(&str, i64) -> String;
/// How FX-26's `stage` makes code (`docs/research/eval.md`): of module `m`
/// and what the compilers made of the form's text, the sum the form takes
/// apart; or why it could not try, which the program sees as a refusal.
pub type Stage = fn(&mut Runtime, Value, Value, Value) -> Result<Value, String>;
/// How `stage` lowered makes code: of what the lowering made of the form's
/// code (the product `Stage` is given), a list of the Scheme datum that
/// makes the procedure of the module, or the sum `(failed why)`.
pub type StageLower = fn(&mut Runtime, Value, Value) -> Result<Value, String>;
/// How `stage` on the evaluator written in FX-26 checks code: of the
/// module's type, the effect, the result type and the code, as text, the
/// sum `(checked text)`, the code as checked, or `(failed why)`.
pub type StageWrap = fn(&mut Runtime, &str, &crate::evidence::Given, Option<fixpt_reps::Rep>) -> Value;
/// A session's operation, by name, on its arguments: what the primitive
/// gives, or why it could not try, which the program sees as a refusal.
pub type Sessions = fn(&mut Runtime, &str, &[Value]) -> Result<Value, String>;
/// [`Runtime::procedural`]: the primitive's arguments, its value.
pub type Procedural = fn(&mut Runtime, &[Value]) -> Result<Value, String>;

/// See [`Runtime::stage_native`]: the cellular closure, compiled.
pub type StageNative = fn(&mut Runtime, Value) -> Result<Value, String>;

/// See [`Runtime::dump_heap`]: the file's path, and the start.
pub type DumpHeap = fn(&mut Runtime, &str, Value) -> Result<(), String>;

/// How a call between machines left, if not with a value.
#[derive(Debug)]
pub enum NativeExit {
    /// It stopped, for this reason.
    Failed(String),
    /// A whole continuation taken by the machine that called was given a
    /// value: the call's frames are gone, and that machine goes on from
    /// the continuation. Nothing has collected since, so the values are as
    /// they were.
    Throw { k: Value, v: Value },
    /// An abort to prompt tag `tag`, with value `v`, that found no prompt
    /// for it in the call: the call's frames are gone, and the machine
    /// that called goes on looking in its own.
    Abort { tag: Value, v: Value },
}

/// A word's machine code, shown, as the machine that runs it has it; or
/// none, if it has none for this word.
pub type MachineCode = fn(&fixpt_heap::Heap, Value) -> Option<String>;

/// Root 0 of any runtime's heap is the error-object record type.
///
/// Positional, and therefore a real invariant rather than a coincidence:
/// [`Runtime::new`] pushes it first, and [`Runtime::from_heap`] relies on that
/// to resume a heap loaded from an image.
pub const ERROR_RTD_ROOT: usize = 0;

impl Runtime {
    pub fn new() -> Runtime {
        Runtime::new_preloaded(|_| None)
    }

    /// A runtime whose heap `preload` fills first, before anything is in it
    /// or is interned there, so that what it puts in may be put where it
    /// was made and the runtime's symbols are its (an image's: the front
    /// end's, `TODO.md` §161). What it gives is a root, the one after the
    /// error-object record type's (`preloaded`). Nothing collects between.
    pub fn new_preloaded(preload: impl FnOnce(&mut Heap) -> Option<Value>) -> Runtime {
        let mut heap = Heap::new();
        let given = preload(&mut heap);
        // Of the heap's names: a name kept once for both.
        let mut interner = Interner::of_names(heap.names());
        interner.intern("error-object");

        // `[name:Symbol, field-names:Vector]`
        let name = heap.intern("error-object");
        let msg = heap.intern("message");
        let irritants = heap.intern("irritants");
        let fields = heap.vector_from(&[msg, irritants]);
        let rtd = heap.alloc(ObjType::RecordType, 2, Value::UNSPECIFIED);
        heap.obj_set(rtd, 0, name);
        heap.obj_set(rtd, 1, fields);
        let error_rtd_root = heap.push_root(rtd);
        debug_assert_eq!(error_rtd_root, ERROR_RTD_ROOT, "root order is part of the image format");
        let preloaded = given.map(|v| heap.push_root(v));

        Runtime {
            heap,
            interner,
            sources: SourceMap::new(),
            out: Sink::Stdout,
            world: crate::world::World::default(),
            data_plans: crate::data::PlanCache::default(),
            file_base: std::path::PathBuf::from("."),
            error_rtd_root,
            run_word: None,
            front_end_run_word: None,
            place_code: None,
            machine_code: None,
            show_machine_code: false,
            native_code: None,
            call_native: None,
            adapt: None,
            type_at: None,
            stage: None,
            stage_lower: None,
            stage_wrap: None,
            sessions: None,
            procedural: None,
            dump_heap: None,
            stage_native: None,
            stage_dir: None,
            word_fuel: u64::MAX,
            run_nanos: 0,
            compile_nanos: 0,
            preloaded,
        }
    }

    pub fn error_rtd(&self) -> Value {
        self.heap.root_at(self.error_rtd_root)
    }

    /// Build an R7RS error object: `[rtd, message:String, irritants:list]`.
    pub fn error_object(&mut self, message: &str, irritants: &[Value]) -> Value {
        let msg = self.heap.make_string(message);
        let irr = self.heap.list_from(irritants);
        let rtd = self.error_rtd();
        let obj = self.heap.alloc(ObjType::Record, 3, Value::UNSPECIFIED);
        self.heap.obj_set(obj, 0, rtd);
        self.heap.obj_set(obj, 1, msg);
        self.heap.obj_set(obj, 2, irr);
        obj
    }

    pub fn is_error_object(&self, v: Value) -> bool {
        self.heap.is_a(v, ObjType::Record)
            && self.heap.obj_len(v) == 3
            && self.heap.obj_ref(v, 0) == self.error_rtd()
    }

    /// Signal an error, as a primitive would.
    pub fn fail<T>(&mut self, message: &str, irritants: &[Value]) -> Outcome<T> {
        let obj = self.error_object(message, irritants);
        Err(Thrown::raise(obj))
    }

    /// The common shape: "`what` expected, got `v`".
    pub fn type_error<T>(&mut self, what: &str, v: Value) -> Outcome<T> {
        self.fail(&format!("expected {what}"), &[v])
    }

    // --------------------------------------------------------------- output
    pub fn emit(&mut self, s: &str) {
        match &mut self.out {
            Sink::Stdout => {
                use std::io::Write as _;
                let mut so = std::io::stdout().lock();
                crate::world::note_stdout(s.as_bytes());
                let _ = so.write_all(s.as_bytes());
                let _ = so.flush();
            }
            Sink::Buffer(b) => b.push_str(s),
        }
    }

    /// Redirect output to a buffer and return the previous sink.
    pub fn capture(&mut self) -> Sink {
        std::mem::replace(&mut self.out, Sink::Buffer(String::new()))
    }
    pub fn restore(&mut self, sink: Sink) -> String {
        match std::mem::replace(&mut self.out, sink) {
            Sink::Buffer(b) => b,
            Sink::Stdout => String::new(),
        }
    }
}

impl Runtime {
    /// Resume a heap loaded from an image.
    ///
    /// The interner is *not* part of an image — it is compile-time state — so a
    /// resumed runtime starts with an empty one. That is enough to call the
    /// procedures the image already holds; expanding new source needs a fresh
    /// front end on top.
    pub fn from_heap(heap: fixpt_heap::Heap) -> Runtime {
        Runtime {
            interner: Interner::of_names(heap.names()),
            heap,
            sources: SourceMap::new(),
            out: Sink::Stdout,
            world: crate::world::World::default(),
            data_plans: crate::data::PlanCache::default(),
            file_base: std::path::PathBuf::from("."),
            error_rtd_root: ERROR_RTD_ROOT,
            run_word: None,
            front_end_run_word: None,
            place_code: None,
            machine_code: None,
            show_machine_code: false,
            native_code: None,
            call_native: None,
            adapt: None,
            type_at: None,
            stage: None,
            stage_lower: None,
            stage_wrap: None,
            sessions: None,
            procedural: None,
            dump_heap: None,
            stage_native: None,
            stage_dir: None,
            word_fuel: u64::MAX,
            run_nanos: 0,
            compile_nanos: 0,
            preloaded: None,
        }
    }
}

impl Default for Runtime {
    fn default() -> Runtime {
        Runtime::new()
    }
}
