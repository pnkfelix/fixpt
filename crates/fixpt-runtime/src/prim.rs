//! The primitive table.
//!
//! Primitives come in three kinds, and the split is what keeps the engines
//! simple. A [`PrimKind::Simple`] primitive is a leaf: it takes values, returns
//! a value or raises, and cannot re-enter the evaluator; it runs no code and
//! never collects, so a machine calls it with its own values where they lie
//! (allocation never collects). A [`PrimKind::Reenters`] primitive runs code
//! on the same heap, whose safepoints may collect: every machine calls it with
//! its stacks, registers and marks kept where the collector finds them, and
//! puts them back after (`TODO.md` §261). Anything that *must* call back into
//! the engine itself — `apply`, `call/cc`, `dynamic-wind`, `call-with-values`
//! — is a [`PrimKind::Engine`] operation the engine recognises and implements
//! against its own stack.
//!
//! Derived list and control operations that could be primitives (`map`,
//! `for-each`, `assoc`, `member`, `list-copy`, the `caar`…`cddddr` family) are
//! deliberately *not* here. They are written in Scheme in the prelude, where
//! they are shorter, obviously correct, and automatically get proper tail calls
//! and the right behaviour under `call/cc` without any special pleading.

use crate::equal::{eq, equal, eqv};
use crate::error::Outcome;
use crate::num::{N, NumError, RoundMode};
use crate::print::{display_value, write_value};
use crate::runtime::Runtime;
use fixpt_heap::{ObjType, Value};

/// Operations the engine implements itself, because they re-enter evaluation.
///
/// Deliberately few. `dynamic-wind`, `call/cc`'s winding,
/// `with-exception-handler`, `raise`, `raise-continuable` and `force` are all
/// *prelude Scheme* built on top of a raw, winding-unaware `%call/cc` — the
/// classic Dybvig arrangement. Written that way they are a dozen readable lines
/// each, they automatically get proper tail calls, and the engine never has to
/// reason about the interaction between winders and its own frame stack.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum EngineOp {
    Apply,
    /// `(%hole POSITION TOTAL)` — describe the evaluation context and stop.
    ///
    /// Not a computation but a question: *what is going on here?* It needs the
    /// engine because the answer is the engine's own pending work — which
    /// application is collecting arguments, what the earlier ones evaluated to,
    /// what the result would have been used for. A `Simple` primitive sees its
    /// arguments and nothing else.
    Hole,
    /// Raw continuation capture: no `dynamic-wind` awareness at all.
    CallCC,
    Values,
    CallWithValues,

    // ---- continuation marks, prompts and composable continuations ----
    //
    // SRFI 226's control features, in the engine because each one either
    // attaches something to the *current continuation* or cuts it. The winding
    // and handler disciplines built on them stay in the prelude, as before.
    /// `(%wcm key val thunk)` — mark the current continuation, then call
    /// `thunk` in it. `with-continuation-mark` expands to this; the thunk is
    /// called in tail position, so a mark in tail position replaces rather
    /// than accumulates.
    WithMark,
    /// `(%sro kind limit)`: Larceny's SRO, which needs the engine's stacks
    /// as roots.
    Sro,
    /// `(%wind (before . after) thunk)` — enter a `dynamic-wind` extent.
    Wind,
    /// `(%prompt tag handler thunk)` — install a prompt, then call `thunk`.
    Prompt,
    /// `(%current-marks tag)` — this continuation's marks, delimited by `tag`.
    CurrentMarks,
    /// `(%first-mark key default tag)` — the innermost value for `key`.
    FirstMark,
    /// `(%current-winders)` — every live `(before . after)`, innermost first.
    CurrentWinders,
    /// `(%prompt-available? tag)`.
    PromptAvailable,
    /// `(%abort tag vals step)` — cut to the prompt for `tag`, running the
    /// `after` thunk of each extent on the way out through `step`.
    Abort,
    /// `(%call/comp f tag)` — capture the continuation up to the prompt for
    /// `tag`, as a composable continuation, and call `f` with it.
    CallComposable,
    /// `(%throw k vals)` — reinstate a continuation raw, with no winding.
    Throw,
    /// `(%host request …)` — pause the machine and hand `(request …)` to the
    /// native code that called it, which answers by resuming. How a macro
    /// transformer's `rename` and `compare` reach the expander, whose
    /// environment a primitive cannot see.
    Host,
}

/// What a primitive the machines call is: a function of its arguments.
pub type PrimFn = fn(&mut Runtime, &mut [Value]) -> Outcome<Value>;

/// Leaf primitive `f` (`PrimKind::Simple`) called with `args`: marked as
/// one while it runs, in a build with debug assertions, so that it running
/// code or collecting fails loudly (`Heap::assert_not_in_leaf`), not leaves
/// its caller's values stale. Every machine calls a leaf so.
#[inline(always)]
pub fn call_leaf(rt: &mut Runtime, f: PrimFn, args: &mut [Value]) -> Outcome<Value> {
    rt.heap.leaf_enter();
    let out = f(rt, args);
    rt.heap.leaf_leave();
    out
}

pub enum PrimKind {
    Simple(fn(&mut Runtime, &mut [Value]) -> Outcome<Value>),
    /// One that runs code on the same heap (through `run_word`, a native
    /// call, or a session's or a stage's hook), which may collect: called
    /// with the caller's values rooted. Its own locals across the code it
    /// runs are its to root.
    Reenters(fn(&mut Runtime, &mut [Value]) -> Outcome<Value>),
    Engine(EngineOp),
}

/// `call`, which may collect (a [`PrimKind::Reenters`] primitive's), with
/// every value in `roots` (a machine's stacks and registers, as it lies)
/// kept where the collector finds them meanwhile, and put back after, moved
/// on as it moved them.
pub fn rooted_across<T>(rt: &mut Runtime, roots: &mut [&mut [Value]], call: impl FnOnce(&mut Runtime) -> T) -> T {
    let held: Vec<Value> = roots.iter().flat_map(|r| r.iter().copied()).collect();
    let kept = rt.heap.vector_from(&held);
    let at = rt.heap.push_root(kept);
    let out = call(rt);
    let kept = rt.heap.root_at(at);
    rt.heap.pop_roots_to(at);
    let mut i = 0;
    for v in roots.iter_mut().flat_map(|r| r.iter_mut()) {
        *v = rt.heap.obj_ref(kept, i);
        i += 1;
    }
    out
}

impl PrimKind {
    /// The function of a primitive the machines call, and whether it runs
    /// code (`Reenters`); none for an engine's operation.
    pub fn function(&self) -> Option<(fn(&mut Runtime, &mut [Value]) -> Outcome<Value>, bool)> {
        match *self {
            PrimKind::Simple(f) => Some((f, false)),
            PrimKind::Reenters(f) => Some((f, true)),
            PrimKind::Engine(_) => None,
        }
    }
}

pub struct PrimDef {
    pub name: &'static str,
    pub min: usize,
    /// `None` means variadic.
    pub max: Option<usize>,
    pub kind: PrimKind,
}

impl PrimDef {
    pub fn accepts(&self, n: usize) -> bool {
        n >= self.min && self.max.is_none_or(|m| n <= m)
    }
}

// ---------------------------------------------------------------- helpers

fn num(rt: &mut Runtime, v: Value) -> Outcome<N> {
    match N::load(&rt.heap, v) {
        Some(n) => Ok(n),
        None => rt.type_error("a number", v),
    }
}

fn int(rt: &mut Runtime, v: Value) -> Outcome<i64> {
    if v.is_fixnum() {
        return Ok(v.as_fixnum());
    }
    rt.type_error("an exact integer that fits a machine word", v)
}

/// `op` on two fixnums, a fixnum or "integer overflow".
/// FX-26's `int` operation `op` (`crate::num::int_op`): on exact integers,
/// a bignum past a fixnum (PLAN.md, Q2).
fn fx26_int(rt: &mut Runtime, a: &[Value], op: &str) -> Outcome<Value> {
    // Fixnums, the common case, at once.
    if a[0].is_fixnum() && a[1].is_fixnum() {
        let (x, y) = (a[0].as_fixnum(), a[1].as_fixnum());
        let fast = match op {
            "add" => x.checked_add(y).and_then(Value::try_fixnum),
            "sub" => x.checked_sub(y).and_then(Value::try_fixnum),
            "mul" => x.checked_mul(y).and_then(Value::try_fixnum),
            "less" => Some(Value::boolean(x < y)),
            "eq" => Some(Value::boolean(x == y)),
            _ => None,
        };
        if let Some(v) = fast {
            return Ok(v);
        }
    }
    if matches!(op, "quotient" | "modulo" | "remainder") && a[1] == Value::fixnum(0) {
        return rt.fail("division by zero", &[a[0], a[1]]);
    }
    match crate::num::int_op(&mut rt.heap, op, a[0], a[1]) {
        Some(v) => Ok(v),
        None => rt.type_error("an exact integer", if a[0].is_fixnum() { a[1] } else { a[0] }),
    }
}

/// The name of the word `%run-word` makes to call a closure, run once: a
/// machine that compiles what it runs compiles what this reaches, not it,
/// whose code would never be freed.
pub const CALL_CLOSURE: &str = "call-closure";

/// `%run-word`'s work, by the machine `run`.
/// `%run-front-end`: an entry of the front end called. A native closure
/// (the front end native, `TODO.md` §126) called as native code at once
/// (`call_native`), not by a word a cellular machine runs, which made that
/// machine for nothing at a session's first call: some 1 ms of a start
/// (`TODO.md` §177). The front end's entries catch what they raise (each
/// in a prompt of its own), so a continuation thrown or a prompt aborted to
/// past one is a failure, as no prompt above would take it. Else as
/// `%run-word`, on the front end's machine.
fn run_front_end(rt: &mut Runtime, a: &[Value]) -> Outcome<Value> {
    // Never preempted for the program's tasks (`quiet_front_end`).
    rt.heap.quiet_enter();
    let out = run_front_end_quietly(rt, a);
    rt.heap.quiet_leave();
    out
}

/// What `%run-word` does with `f`, a cellular word or closure, and `args`,
/// called from Rust, with no engine between (`fixpt_fx26::front`): its
/// value, or the message its failure says as `%run-word`'s does. Every
/// value the caller holds must be rooted.
pub fn enter_word(rt: &mut Runtime, f: Value, args: &[Value]) -> Result<Value, String> {
    let (word, args) = if is_closure(rt, f) {
        (closure_word(rt, f, args).map_err(|e| format!("{e}: {}", crate::write_value(&rt.heap, f)))?, Vec::new())
    } else if rt.heap.is_cellular_word(f) {
        (f, args.to_vec())
    } else {
        return Err(format!("a cellular word or closure is expected: {}", crate::write_value(&rt.heap, f)));
    };
    let run = rt.run_word.ok_or("no cellular machine is installed")?;
    let started = std::env::var_os("FIXPT_TIME_WORDS").map(|_| std::time::Instant::now());
    let out = run(rt, word, &args);
    if let Some(t) = started {
        eprintln!("run-word: {:.6} s", t.elapsed().as_secs_f64());
    }
    out.map_err(|e| format!("cellular word: {e}"))
}

/// What `%run-front-end` does with entry `f` and `args`, called from Rust,
/// with no engine between (`TODO.md` §252, `fixpt_fx26::entries`): its
/// value, or the message its failure says as `%run-front-end`'s does. Every
/// value the caller holds must be rooted.
pub fn enter_front_end(rt: &mut Runtime, f: Value, args: &[Value]) -> Result<Value, String> {
    rt.heap.quiet_enter();
    let out = enter_front_end_quietly(rt, f, args);
    rt.heap.quiet_leave();
    out
}

fn enter_front_end_quietly(rt: &mut Runtime, f: Value, args: &[Value]) -> Result<Value, String> {
    let native = f.is_bloblet() && rt.heap.bloblet_kind(f) == const { fixpt_heap::layout::kind("native-closure") };
    if let (true, Some(call)) = (native, rt.call_native) {
        return call(rt, f, args).map_err(|e| match e {
            crate::NativeExit::Failed(m) => format!("cellular word: {m}"),
            _ => "cellular word: the front end escaped its entry".to_string(),
        });
    }
    let (word, args) = if is_closure(rt, f) {
        (closure_word(rt, f, args)?, Vec::new())
    } else if rt.heap.is_cellular_word(f) {
        (f, args.to_vec())
    } else {
        return Err("a cellular word or closure is expected".to_string());
    };
    let run = rt.front_end_run_word.or(rt.run_word).ok_or("no cellular machine is installed")?;
    run(rt, word, &args).map_err(|e| format!("cellular word: {e}"))
}

fn run_front_end_quietly(rt: &mut Runtime, a: &[Value]) -> Outcome<Value> {
    let native = a[0].is_bloblet() && rt.heap.bloblet_kind(a[0]) == const { fixpt_heap::layout::kind("native-closure") };
    if let (true, Some(call)) = (native, rt.call_native) {
        let Some(args) = rt.heap.list_to_vec(a[1]) else { return rt.type_error("a list of arguments", a[1]) };
        return match call(rt, a[0], &args) {
            Ok(v) => Ok(v),
            Err(crate::NativeExit::Failed(m)) => rt.fail(&format!("cellular word: {m}"), &[]),
            Err(_) => rt.fail("cellular word: the front end escaped its entry", &[]),
        };
    }
    let run = rt.front_end_run_word.or(rt.run_word);
    run_word_by(rt, a, run)
}

fn run_word_by(rt: &mut Runtime, a: &[Value], run: Option<crate::RunWord>) -> Outcome<Value> {
    let Some(args) = rt.heap.list_to_vec(a[1]) else { return rt.type_error("a list of arguments", a[1]) };
    let (word, args) = if is_closure(rt, a[0]) {
        match closure_word(rt, a[0], &args) {
            Ok(w) => (w, Vec::new()),
            Err(e) => return rt.fail(&e, &[a[0]]),
        }
    } else if rt.heap.is_cellular_word(a[0]) {
        (a[0], args)
    } else {
        return rt.type_error("a cellular word or closure", a[0]);
    };
    let Some(run) = run else { return rt.fail("no cellular machine is installed", &[]) };
    // With `FIXPT_TIME_WORDS` set, how long each run took: the machine
    // alone, without the front end around it.
    let started = std::env::var_os("FIXPT_TIME_WORDS").map(|_| std::time::Instant::now());
    let out = run(rt, word, &args);
    if let Some(t) = started {
        eprintln!("run-word: {:.6} s", t.elapsed().as_secs_f64());
    }
    // A failure as the program's own, not the word's that ran it
    // (`DONE.md` §85).
    match out {
        Ok(v) => Ok(v),
        Err(e) => rt.fail(&format!("cellular word: {e}"), &[]),
    }
}

fn is_closure(rt: &Runtime, f: Value) -> bool {
    let closure = [const { fixpt_heap::layout::kind("cellular-closure") }, const { fixpt_heap::layout::kind("native-closure") }];
    f.is_bloblet() && closure.contains(&rt.heap.bloblet_kind(f))
}

/// The word that calls closure `f` with `args`, run with no arguments:
/// `lit a1 … lit an lit closure call n exit`. A word's frame starts above
/// what it is run on, so the arguments are the word's to push. Allocation
/// does not collect here.
fn closure_word(rt: &mut Runtime, f: Value, args: &[Value]) -> Result<Value, String> {
    use fixpt_heap::layout::cellular::routine;
    let n = |n: u64| Value::fixnum(n as i64);
    let mut cells = Vec::with_capacity(2 * args.len() + 5);
    for x in args {
        cells.extend([n(const { routine("lit") }), *x]);
    }
    cells.extend([n(const { routine("lit") }), f, n(const { routine("call") }), n(args.len() as u64), n(const { routine("exit") })]);
    let name = rt.heap.intern(CALL_CLOSURE);
    // Only run, never a closure's: in the heap.
    rt.heap.make_transient_word(name, &cells)
}

/// Closure `f`, of either convention, called with `args` by `run` (a
/// cellular one), or as native code (a native one): its value, or why it
/// stopped. Every value the caller holds must be rooted.
fn call_closure_by(rt: &mut Runtime, f: Value, args: &[Value], run: Option<crate::RunWord>) -> Result<Value, String> {
    let native = f.is_bloblet() && rt.heap.bloblet_kind(f) == const { fixpt_heap::layout::kind("native-closure") };
    if let (true, Some(call)) = (native, rt.call_native) {
        return call(rt, f, args).map_err(|e| match e {
            crate::NativeExit::Failed(m) => m,
            _ => "a call escaped its caller".to_string(),
        });
    }
    if !is_closure(rt, f) {
        return Err("not a procedure".to_string());
    }
    let word = closure_word(rt, f, args)?;
    let run = run.ok_or("no cellular machine is installed")?;
    run(rt, word, &[])
}

/// [`call_closure_by`] on the machine that runs the program: for code a
/// program made as it ran (`stage`).
pub fn call_closure(rt: &mut Runtime, f: Value, args: &[Value]) -> Result<Value, String> {
    let run = rt.run_word;
    call_closure_by(rt, f, args, run)
}

/// [`call_closure_by`] on the front end's machine, as `%run-front-end`
/// calls an entry of it.
///
/// The front end runs quiet: it is not the program's, and shares only the
/// runtime with it, so a poll in it never hands the program's scheduler a
/// task to switch to. That would run the program's tasks on the front
/// end's machine, which may not run their code (register code, under
/// native code that calls it as cellular: `TODO.md` §187).
pub fn call_front_end(rt: &mut Runtime, f: Value, args: &[Value]) -> Result<Value, String> {
    // Its phase (`TODO.md` §252).
    let _phase = fixpt_memmgmt::phases::enter("fx:front-end");
    let run = rt.front_end_run_word.or(rt.run_word);
    rt.heap.quiet_enter();
    let out = call_closure_by(rt, f, args, run);
    rt.heap.quiet_leave();
    out
}

/// A fixed-width integer type: its bits, and whether it is signed.
#[derive(Clone, Copy)]
pub(crate) enum Width {
    I8,
    U8,
    I32,
    U32,
    I64,
    U64,
}

impl Width {
    fn bits(self) -> u32 {
        match self {
            Width::I8 | Width::U8 => 8,
            Width::I32 | Width::U32 => 32,
            Width::I64 | Width::U64 => 64,
        }
    }
    fn signed(self) -> bool {
        matches!(self, Width::I8 | Width::I32 | Width::I64)
    }
    fn name(self) -> &'static str {
        match self {
            Width::I8 => "an i8",
            Width::U8 => "a u8",
            Width::I32 => "an i32",
            Width::U32 => "a u32",
            Width::I64 => "an i64",
            Width::U64 => "a u64",
        }
    }
    /// `x` wrapped to this width: its low bits, sign-extended if signed.
    fn wrap(self, x: i128) -> i128 {
        let b = self.bits();
        let low = x & ((1i128 << b) - 1);
        if self.signed() && low >> (b - 1) == 1 { low - (1i128 << b) } else { low }
    }
}

/// An exact integer, as an `i128`, if it is one that fits.
fn exact_i128(rt: &Runtime, v: Value) -> Option<i128> {
    if v.is_fixnum() {
        return Some(v.as_fixnum() as i128);
    }
    crate::num::bignum_i128(&rt.heap, v)
}

/// A value of width `w`: the integer it stands for.
pub(crate) fn fixed_in(rt: &mut Runtime, v: Value, w: Width) -> Outcome<i128> {
    match exact_i128(rt, v) {
        Some(x) if w.wrap(x) == x => Ok(x),
        _ => rt.type_error(w.name(), v),
    }
}

/// The integer `x`, as the runtime keeps it: a fixnum where it fits.
fn exact_out(rt: &mut Runtime, x: i128) -> Value {
    crate::num::store_i128(&mut rt.heap, x)
}

/// The integer `x` as the runtime keeps it: a fixnum where it fits, else a
/// bignum. For native code's `i64` and `u64`, boxed.
/// Whether `v` is a word the `%tword-…` primitives look at: a cellular
/// word, or a register word.
fn is_tword(rt: &Runtime, v: Value) -> bool {
    rt.heap.is_cellular_word(v) || rt.heap.is_register_word(v)
}

pub fn integer_value(rt: &mut Runtime, x: i128) -> Value {
    exact_out(rt, x)
}

/// An exact integer's low 64 bits, two's complement: an `i64` or `u64`
/// raw, or `int->u64` wrapping. 0 for what is no exact integer.
pub fn low_64_bits(rt: &Runtime, v: Value) -> u64 {
    if v.is_fixnum() {
        return v.as_fixnum() as u64;
    }
    crate::num::bignum_low_64(&rt.heap, v).unwrap_or(0)
}

/// An `f64`: a flonum's double.
fn f64_in(rt: &mut Runtime, v: Value) -> Outcome<f64> {
    if rt.heap.obj_type(v) == Some(ObjType::Flonum) { Ok(rt.heap.flonum_value(v)) } else { rt.type_error("an f64", v) }
}

/// FX-26's `f64` operation `op` (`docs/fx26.md`, "Floats"): IEEE binary64,
/// round to nearest even, nothing trapping; each result a new flonum.
fn f64_op(rt: &mut Runtime, a: &[Value], op: &str) -> Outcome<Value> {
    let x = f64_in(rt, a[0])?;
    let unary = match op {
        "abs" => Some(x.abs()),
        "neg" => Some(-x),
        "sqrt" => Some(x.sqrt()),
        "floor" => Some(x.floor()),
        "ceiling" => Some(x.ceil()),
        "truncate" => Some(x.trunc()),
        "round" => Some(x.round_ties_even()),
        "exp" => Some(x.exp()),
        "log" => Some(x.ln()),
        "sin" => Some(x.sin()),
        "cos" => Some(x.cos()),
        "tan" => Some(x.tan()),
        "asin" => Some(x.asin()),
        "acos" => Some(x.acos()),
        "atan" => Some(x.atan()),
        _ => None,
    };
    if let Some(r) = unary {
        return Ok(rt.heap.make_flonum(r));
    }
    match op {
        "nan?" => return Ok(Value::boolean(x.is_nan())),
        "infinite?" => return Ok(Value::boolean(x.is_infinite())),
        "finite?" => return Ok(Value::boolean(x.is_finite())),
        "->string" => {
            let s = crate::num::format_flonum(x);
            return Ok(rt.heap.make_string(&s));
        }
        // An integral value, exactly: a bignum past a fixnum.
        "->int" => {
            if !(x.is_finite() && x.fract() == 0.0) {
                return rt.fail("f64->int: not an integer", &[a[0]]);
            }
            let b = <num_bigint::BigInt as num_traits::FromPrimitive>::from_f64(x).expect("finite and integral");
            return Ok(crate::num::N::big(b).store(&mut rt.heap));
        }
        _ => {}
    }
    let y = f64_in(rt, a[1])?;
    let r = match op {
        "add" => x + y,
        "sub" => x - y,
        "mul" => x * y,
        "div" => x / y,
        "min" => x.min(y),
        "max" => x.max(y),
        "atan2" => x.atan2(y),
        "expt" => x.powf(y),
        "lt" => return Ok(Value::boolean(x < y)),
        "le" => return Ok(Value::boolean(x <= y)),
        "gt" => return Ok(Value::boolean(x > y)),
        "ge" => return Ok(Value::boolean(x >= y)),
        "eq" => return Ok(Value::boolean(x == y)),
        _ => unreachable!("an f64 operation"),
    };
    Ok(rt.heap.make_flonum(r))
}

/// An `f32`: an immediate's binary32.
fn f32_in(rt: &mut Runtime, v: Value) -> Outcome<f32> {
    if v.is_f32() { Ok(v.as_f32()) } else { rt.type_error("an f32", v) }
}

/// FX-26's `f32` operation `op`: IEEE binary32, round to nearest even,
/// nothing trapping; each result an immediate, allocating nothing (`->string`
/// and a bignum from `->int` excepted).
fn f32_op(rt: &mut Runtime, a: &[Value], op: &str) -> Outcome<Value> {
    let x = f32_in(rt, a[0])?;
    let unary = match op {
        "abs" => Some(x.abs()),
        "neg" => Some(-x),
        "sqrt" => Some(x.sqrt()),
        "floor" => Some(x.floor()),
        "ceiling" => Some(x.ceil()),
        "truncate" => Some(x.trunc()),
        "round" => Some(x.round_ties_even()),
        _ => None,
    };
    if let Some(r) = unary {
        return Ok(Value::f32(r));
    }
    match op {
        "nan?" => return Ok(Value::boolean(x.is_nan())),
        "infinite?" => return Ok(Value::boolean(x.is_infinite())),
        "finite?" => return Ok(Value::boolean(x.is_finite())),
        "->string" => {
            let s = crate::num::format_f32(x);
            return Ok(rt.heap.make_string(&s));
        }
        "->f64" => return Ok(rt.heap.make_flonum(x as f64)),
        "->int" => {
            if !(x.is_finite() && x.fract() == 0.0) {
                return rt.fail("f32->int: not an integer", &[a[0]]);
            }
            let b = <num_bigint::BigInt as num_traits::FromPrimitive>::from_f32(x).expect("finite and integral");
            return Ok(crate::num::N::big(b).store(&mut rt.heap));
        }
        _ => {}
    }
    let y = f32_in(rt, a[1])?;
    let r = match op {
        "add" => x + y,
        "sub" => x - y,
        "mul" => x * y,
        "div" => x / y,
        "min" => x.min(y),
        "max" => x.max(y),
        "lt" => return Ok(Value::boolean(x < y)),
        "le" => return Ok(Value::boolean(x <= y)),
        "gt" => return Ok(Value::boolean(x > y)),
        "ge" => return Ok(Value::boolean(x >= y)),
        "eq" => return Ok(Value::boolean(x == y)),
        _ => unreachable!("an f32 operation"),
    };
    Ok(Value::f32(r))
}

/// A value of a flat array's element layout (`fixpt_heap::layout::FLAT_*`),
/// as the bits the array keeps.
fn flat_bits_of(rt: &mut Runtime, code: i64, v: Value) -> Outcome<u64> {
    use fixpt_heap::layout::*;
    Ok(match code {
        FLAT_I32 | FLAT_U32 => fixed_in(rt, v, if code == FLAT_I32 { Width::I32 } else { Width::U32 })? as u64 & 0xffff_ffff,
        FLAT_I64 | FLAT_U64 => fixed_in(rt, v, if code == FLAT_I64 { Width::I64 } else { Width::U64 })? as u64,
        FLAT_F32 => f32_in(rt, v)?.to_bits() as u64,
        _ => f64_in(rt, v)?.to_bits(),
    })
}

/// The value bits of layout `code` stand for.
fn flat_value(rt: &mut Runtime, code: i64, bits: u64) -> Value {
    use fixpt_heap::layout::*;
    match code {
        FLAT_I32 => Value::fixnum(bits as u32 as i32 as i64),
        FLAT_U32 => Value::fixnum(bits as u32 as i64),
        FLAT_I64 => exact_out(rt, bits as i64 as i128),
        FLAT_U64 => exact_out(rt, bits as i128),
        FLAT_F32 => Value::f32(f32::from_bits(bits as u32)),
        _ => rt.heap.make_flonum(f64::from_bits(bits)),
    }
}

/// A flat array, and index `i` in its range.
fn flat_at(rt: &mut Runtime, a: Value, i: Value) -> Outcome<usize> {
    if !(a.is_bloblet() && rt.heap.bloblet_kind(a) == const { fixpt_heap::layout::kind("flat-array") }) {
        return rt.type_error("a flat array", a);
    }
    let n = rt.heap.flat_array_len(a);
    match i.is_fixnum().then(|| i.as_fixnum()) {
        Some(k) if k >= 0 && (k as usize) < n => Ok(k as usize),
        _ => rt.fail("flatarray: index out of range", &[a, i]),
    }
}

/// Whether primitive `name` never collects, and so may be called from
/// code whose live values are in registers, not in a frame (register code's
/// `prim1`, `prim2`, `prim2imm`): FX-26's `*`, `quotient` and `modulo`, and
/// the fixed-width integers' operations, and an `eqtable`'s that take one or
/// two (a rehash relinks what it has). It may allocate (an `i64` past a
/// fixnum is a bignum), since allocation never collects: a collection waits
/// for the next point that may. It may fail, which ends the run.
pub fn never_collects(name: &str) -> bool {
    matches!(name, "%fx26-mul" | "%fx26-quotient" | "%fx26-remainder" | "modulo" | "%fx26-string->f64" | "%fx26-flatarray-ref" | "%fx26-flatarray-length")
        // A shift: a bignum it makes is an allocation, which never collects.
        || name == "%fx26-arithmetic-shift"
        // A bloblet's count of fields (`array-length`), which only looks.
        || name == "%bloblet-fields"
        // What an `nclosure`'s adapter calls: a field read.
        || name == "%fx26-adapted"
        // A bytevector's length and a byte of it (`TODO.md` §84).
        || matches!(name, "bytevector-length" | "bytevector-u8-ref")
        || matches!(name, "%fx26-eqtable-has?" | "%fx26-eqtable-count" | "%fx26-eqtable-delete!")
        // A mapping's lookup, and what a `tagcase` on one reads instead
        // (`TODO.md` §324): a sum made, or a symbol interned, allocates.
        || matches!(
            name,
            "%fx26-mapping-lookup" | "%fx26-mapping-entry" | "%fx26-mapping-entry-tag" | "%fx26-mapping-entry-payload"
                | "%fx26-mapping-entry-sum" | "%fx26-mapping-clear!" | "%fx26-mapping-entry-value"
                | "%fx26-mapping-walk-next!" | "%fx26-mapping-walk-key" | "%fx26-mapping-walk-value" | "%fx26-ordered-mapping->mapping"
        )
        // A blobref's read, owner, offset and step (`TODO.md` §77): an `f64`
        // read allocates its box, which never collects.
        || matches!(name, "%fx26-suffix-ref-get" | "%suffix-ref-owner" | "%suffix-ref-offset" | "%suffix-ref+" | "%suffix-ref" | "%fx26-suffix-fits")
        // A flat array's length (`blobref-length`): a fixnum.
        || name == "%fx26-suffix-ref-length"
        // A flat sum's tag (`TODO.md` §77): a number, or an owner's field;
        // and a `tagcase` with no arm for it, which only fails.
        || matches!(name, "%fx26-flat-tag" | "%fx26-flat-no-arm")
        // Of three (`prim3imm`): an element's ref, a scalar written, a flat
        // sum's variant set.
        || matches!(name, "%fx26-blobref-index" | "%fx26-suffix-ref-set!" | "%fx26-flat-variant!")
        // A flat array's element read (`prim3imm`) and written (`prim4imm`),
        // its layout given: raw bits, an `i64` past a fixnum a bignum.
        || matches!(name, "%fx26-flatarray-ref-at" | "%fx26-flatarray-set-at!")
        // Multi-byte integers in bytes (`TODO.md` §337, 1), the compilers'
        // forms: a 64-bit one past a fixnum allocates, which never collects.
        || matches!(name, "%fx26-bytevector-int-ref-at" | "%fx26-bytevector-int-set-at!" | "%fx26-bytes-int-ref-at")
        // Characters and strings looked at, never made (strings compared in
        // place, `Heap::string_cmp`): each of a fixed arity, as `pure_call`
        // passes by the primitive's.
        || matches!(
            name,
            "char->integer" | "integer->char" | "string-length" | "string-ref" | "%string-hash" | "%symbol-hash"
                | "%fx26-string-compare" | "%fx26-symbol-compare"
                | "%fx26-string<?" | "%fx26-string<=?" | "%fx26-string>?" | "%fx26-string>=?"
                | "%fx26-char<?" | "%fx26-char<=?" | "%fx26-char>?" | "%fx26-char>=?"
        )
        // The shape predicates, which only look.
        || matches!(
            name,
            "null?"
                | "pair?"
                | "exact-integer?"
                | "char?"
                | "boolean?"
                | "string?"
                | "symbol?"
                | "%fx26-procedure?"
                | "%fx26-array?"
                | "%fx26-f32?"
                | "%fx26-box?"
                | "%fx26-sum?"
                | "%fx26-product?"
                | "%fx26-keyword?"
        )
        // A keyword's name: a field read.
        || name == "%fx26-keyword->symbol"
        // UTF-8 text looked at, never made (`TODO.md` §306): its predicate,
        // its lengths, a character and the offset after it, two compared.
        // Unit's shape (`TODO.md` §371): its tag looked at.
        || name == "%fx26-unit?"
        || matches!(name, "%fx26-utf8?" | "%fx26-utf8-length" | "%fx26-utf8-byte-length" | "%fx26-utf8-ref" | "%fx26-utf8-next" | "%fx26-utf8=?")
        // Two data compared (`TODO.md` §321): read, no heap allocated.
        || name == "%fx26-equal?"
        // Two values compared as a table's keys (`TODO.md` §322): likewise.
        || name == "%fx26-eqv-by?"
        // Views read (`TODO.md` §310).
        || matches!(
            name,
            "%fx26-bytes-length" | "%fx26-bytes-u8-ref" | "%fx26-bytes=?" | "%fx26-str-length" | "%fx26-str-ref" | "%fx26-str=?" | "%fx26-str<?"
        )
        || ["%fx26-i8", "%fx26-u8", "%fx26-i32", "%fx26-u32", "%fx26-i64", "%fx26-u64", "%fx26-f64", "%fx26-f32", "%fx26-int->"].iter().any(|p| name.starts_with(p))
}

/// Operation `op` of the fixed-width integers of width `w`.
fn fixed_op(rt: &mut Runtime, a: &[Value], op: &str, w: Width) -> Outcome<Value> {
    match op {
        // `int->T`: any exact integer, wrapped.
        "from" => {
            let x = match exact_bigint(rt, a[0]) {
                Some(b) => b,
                None => return rt.type_error("an exact integer", a[0]),
            };
            let m = num_bigint::BigInt::from(1u8) << w.bits();
            let low = ((x % &m) + &m) % &m;
            let low = i128::try_from(low).expect("under 2^64");
            return Ok(exact_out(rt, w.wrap(low)));
        }
        "to" => {
            let x = fixed_in(rt, a[0], w)?;
            return Ok(exact_out(rt, x));
        }
        _ => {}
    }
    let x = fixed_in(rt, a[0], w)?;
    if op == "not" {
        return Ok(exact_out(rt, w.wrap(!x)));
    }
    if op == "shl" || op == "shr" {
        // The count, any integer, modulo the width: its low bits, as two's
        // complement has them, a bignum's too (kayak's report: a count past
        // a fixnum was refused here, and natively shifted by a pointer's bits).
        let k = match a[1] {
            c if c.is_fixnum() => (c.as_fixnum() as u32) & (w.bits() - 1),
            c => match exact_bigint(rt, c) {
                Some(c) => {
                    let b = num_bigint::BigInt::from(w.bits());
                    u32::try_from(((c % &b) + &b) % &b).expect("under the width")
                }
                None => return rt.type_error("an exact integer", c),
            },
        };
        // Signed: arithmetic; unsigned: logical (`x` is non-negative).
        let r = if op == "shl" { x << k } else { x >> k };
        return Ok(exact_out(rt, w.wrap(r)));
    }
    let y = fixed_in(rt, a[1], w)?;
    let r = match op {
        "add" => x + y,
        "sub" => x - y,
        "mul" => x.wrapping_mul(y),
        "quot" | "rem" => {
            if y == 0 {
                return rt.fail("division by zero", &[a[0], a[1]]);
            }
            if op == "quot" { x / y } else { x % y }
        }
        "and" => x & y,
        "or" => x | y,
        "xor" => x ^ y,
        "lt" => return Ok(Value::boolean(x < y)),
        "le" => return Ok(Value::boolean(x <= y)),
        "gt" => return Ok(Value::boolean(x > y)),
        "ge" => return Ok(Value::boolean(x >= y)),
        "eq" => return Ok(Value::boolean(x == y)),
        _ => unreachable!("a fixed-width operation"),
    };
    Ok(exact_out(rt, w.wrap(r)))
}

/// FX-26's bitwise operations on `int`s (SRFI 151's): two's complement,
/// of any size; `shift` left by a positive count, right (floor) by a
/// negative one.
fn bitwise(rt: &mut Runtime, a: &[Value], op: &str) -> Outcome<Value> {
    // Fixnums, the common case, without a big integer.
    if a.iter().all(|v| v.is_fixnum()) {
        let x = a[0].as_fixnum() as i128;
        let r = match op {
            "and" => x & a[1].as_fixnum() as i128,
            "ior" => x | a[1].as_fixnum() as i128,
            "xor" => x ^ a[1].as_fixnum() as i128,
            "not" => !x,
            _ => match a[1].as_fixnum() {
                k if k <= -127 => x >> 127,
                k if k < 0 => x >> -k,
                k if k <= 64 => x << k,
                _ => return bitwise_big(rt, a, op),
            },
        };
        return Ok(exact_out(rt, r));
    }
    bitwise_big(rt, a, op)
}

fn bitwise_big(rt: &mut Runtime, a: &[Value], op: &str) -> Outcome<Value> {
    let Some(x) = exact_bigint(rt, a[0]) else { return rt.type_error("an exact integer", a[0]) };
    let r = if op == "not" {
        !x
    } else if op == "shift" {
        // A count past a fixnum: right, all of `x` gone but its sign; left,
        // nothing of 0, and too large for anything else.
        if !a[1].is_fixnum() {
            let Some(k) = exact_bigint(rt, a[1]) else { return rt.type_error("an exact integer", a[1]) };
            let zero = num_bigint::BigInt::from(0);
            return if k < zero {
                Ok(exact_out(rt, if x < zero { -1 } else { 0 }))
            } else if x == zero {
                Ok(Value::fixnum(0))
            } else {
                rt.fail("arithmetic-shift: the count is too large", &[a[0], a[1]])
            };
        }
        let k = int(rt, a[1])?;
        if k > 1 << 24 && x != num_bigint::BigInt::from(0) {
            return rt.fail("arithmetic-shift: the count is too large", &[a[0], a[1]]);
        }
        if k >= 0 { x << k as usize } else { x >> (k.unsigned_abs().min(1 << 32)) as usize }
    } else {
        let Some(y) = exact_bigint(rt, a[1]) else { return rt.type_error("an exact integer", a[1]) };
        match op {
            "and" => x & y,
            "ior" => x | y,
            "xor" => x ^ y,
            _ => unreachable!("a bitwise operation"),
        }
    };
    Ok(crate::num::N::big(r).store(&mut rt.heap))
}

/// Any exact integer, as a big integer.
fn exact_bigint(rt: &Runtime, v: Value) -> Option<num_bigint::BigInt> {
    if v.is_fixnum() {
        return Some(num_bigint::BigInt::from(v.as_fixnum()));
    }
    crate::num::N::load(&rt.heap, v).filter(|n| matches!(n, crate::num::N::Big(_))).and_then(|n| n.to_bigint())
}

/// A radix, 2 to 36.
fn radix(rt: &mut Runtime, v: Value) -> Outcome<u32> {
    match int(rt, v)? {
        r @ 2..=36 => Ok(r as u32),
        _ => rt.fail("a radix is from 2 to 36", &[v]),
    }
}

/// `%sro`'s work, given the engine's stacks as extra roots.
pub fn sro(rt: &mut Runtime, kind: Value, limit: Value, extra: &[&[Value]]) -> Outcome<Value> {
    let kind = if kind.is_false() {
        fixpt_heap::SroKind::Any
    } else if rt.heap.is_a(kind, ObjType::Symbol) {
        let name = rt.heap.symbol_name(kind);
        if name == "pair" {
            fixpt_heap::SroKind::Pair
        } else {
            match fixpt_heap::layout::KINDS.iter().find(|k| k.name == name) {
                Some(k) => fixpt_heap::SroKind::Kind(k.code),
                None => return rt.fail("%sro: no such kind", &[kind]),
            }
        }
    } else {
        return rt.type_error("a kind's name, `pair`, or #f", kind);
    };
    let limit = if limit.is_false() { None } else { Some(int(rt, limit)?.max(1) as usize) };
    let found = rt.heap.sro(kind, limit, extra);
    Ok(rt.heap.vector_from(&found))
}

/// The kind of a bloblet made by `%make-bloblet`.
const PLAIN_BLOBLET: u8 = fixpt_heap::layout::kind("bloblet");
const SUM_KIND: u8 = fixpt_heap::layout::kind("sum");
const PRODUCT_KIND: u8 = fixpt_heap::layout::kind("product");

fn bloblet(rt: &mut Runtime, v: Value) -> Outcome<Value> {
    if v.is_bloblet() { Ok(v) } else { rt.type_error("a bloblet", v) }
}

/// Whether native code a program makes runs here (`seal-code`,
/// `native-code?`): wherever native code runs at all, on arm64 and on
/// x86_64, the code to the convention `native-convention` says.
fn runs_made_code(rt: &Runtime) -> bool {
    rt.call_native.is_some() && cfg!(any(target_arch = "aarch64", target_arch = "x86_64"))
}

/// A bloblet of kind `bloblet`: one the program made, so one it may change.
fn plain_bloblet(rt: &mut Runtime, v: Value) -> Outcome<Value> {
    if v.is_bloblet() && rt.heap.bloblet_kind(v) == PLAIN_BLOBLET {
        Ok(v)
    } else {
        rt.type_error("a bloblet the program made", v)
    }
}

/// A flat array's length and element's size, from `blobref-index`'s code
/// (`layout::array_operand`): `n` as the checker knew it, or, for an array that runs
/// to the end of the suffix (`FLAT_TO_THE_END`), the whole elements left of
/// it after suffix ref `r` (`TODO.md` §77).
fn flat_index_bound(rt: &Runtime, r: Value, code: i64) -> (i64, i64) {
    let (n, size) = fixpt_heap::layout::array_operand_parts(code);
    if n == fixpt_heap::layout::FLAT_TO_THE_END && size > 0 {
        return (rt.heap.suffix_ref_room(r) as i64 / size, size);
    }
    (n, size)
}

fn suffix_ref(rt: &mut Runtime, v: Value) -> Outcome<Value> {
    if v.is_suffix_ref() { Ok(v) } else { rt.type_error("a suffix ref", v) }
}

/// The `width` bytes suffix ref `r` points at.
fn suffix_read(rt: &mut Runtime, r: Value, width: usize) -> Outcome<u64> {
    let r = suffix_ref(rt, r)?;
    match rt.heap.suffix_ref_read(r, width) {
        Ok(bits) => Ok(bits),
        Err(e) => rt.fail(&format!("suffix ref: {e}"), &[r]),
    }
}

/// The `width` bytes suffix ref `r` points at := `bits`: only into a
/// bloblet the program may change (its own, or a flat array), as
/// `%bloblet-set-byte!`, and not a frozen suffix.
fn suffix_write(rt: &mut Runtime, r: Value, width: usize, bits: u64) -> Outcome<Value> {
    let r = suffix_ref(rt, r)?;
    let o = rt.heap.suffix_ref_owner(r);
    let kind = rt.heap.bloblet_kind(o);
    if kind != PLAIN_BLOBLET && kind != const { fixpt_heap::layout::kind("flat-array") } {
        return rt.type_error("a suffix ref into a bloblet the program may change", r);
    }
    match rt.heap.suffix_ref_write(r, width, bits) {
        Ok(()) => Ok(Value::UNSPECIFIED),
        Err(e) => rt.fail(&format!("suffix ref: {e}"), &[r]),
    }
}

fn index(rt: &mut Runtime, v: Value, len: usize, what: &str) -> Outcome<usize> {
    let i = int(rt, v)?;
    if i < 0 || i as usize >= len {
        return rt.fail(&format!("{what} index out of range (length {len})"), &[v]);
    }
    Ok(i as usize)
}

fn numeric_error<T>(rt: &mut Runtime, e: NumError, irritants: &[Value]) -> Outcome<T> {
    rt.fail(&e.to_string(), irritants)
}

fn fold_num(
    rt: &mut Runtime,
    args: &mut [Value],
    init: N,
    f: impl Fn(&N, &N) -> N,
) -> Outcome<Value> {
    let mut acc = init;
    for v in args.iter().copied() {
        let n = num(rt, v)?;
        acc = f(&acc, &n);
    }
    Ok(acc.store(&mut rt.heap))
}

fn compare_chain(
    rt: &mut Runtime,
    args: &mut [Value],
    ok: impl Fn(std::cmp::Ordering) -> bool,
) -> Outcome<Value> {
    for i in 0..args.len().saturating_sub(1) {
        let a = num(rt, args[i])?;
        let b = num(rt, args[i + 1])?;
        match a.cmp_num(&b) {
            Some(o) if ok(o) => {}
            // NaN compares false against everything, including itself.
            _ => return Ok(Value::FALSE),
        }
    }
    Ok(Value::TRUE)
}

/// Strings `a` and `b` compared in the heap (`Heap::string_cmp`), each
/// checked a string first.
fn string_cmp(rt: &mut Runtime, a: Value, b: Value) -> Outcome<std::cmp::Ordering> {
    for s in [a, b] {
        if !rt.heap.is_a(s, ObjType::String) {
            return rt.type_error("a string", s);
        }
    }
    Ok(rt.heap.string_cmp(a, b))
}

/// `(sum tag v)`, as FX-26 makes one.
/// `stage`'s refusal, `(sum failed why)`, a `stage-failure` of kind `kind`
/// placed at characters `start` to `end` of the code.
pub fn stage_failed(rt: &mut Runtime, kind: &str, why: &str, start: i64, end: i64) -> Value {
    let kind = fx26_sum(rt, kind, Value::UNIT);
    let message = rt.heap.make_string(why);
    let failure = rt.heap.make_frozen(PRODUCT_KIND, &[kind, message, Value::fixnum(start), Value::fixnum(end)]);
    fx26_sum(rt, "failed", failure)
}

/// Session operation `op` on `a`, by the checker's side (`sessions`): its
/// value, or a refusal saying why it could not.
fn session_op(rt: &mut Runtime, op: &str, a: &[Value]) -> Outcome<Value> {
    let made = match rt.sessions {
        Some(f) => f(rt, op, a),
        None => Err("this machine cannot keep sessions yet".to_string()),
    };
    Ok(match made {
        Ok(v) => v,
        Err(why) => stage_refused(rt, &why),
    })
}

/// The elements of `lists`, each a proper list, in order, in one vector
/// made at its size: what `append` puts before its last argument. Or the
/// first that is not a proper list.
fn fronts(rt: &Runtime, lists: &[Value]) -> Result<Vec<Value>, Value> {
    let mut n = 0;
    for &v in lists {
        n += rt.heap.list_len(v).ok_or(v)?;
    }
    let mut out = Vec::with_capacity(n);
    for &v in lists {
        let mut l = v;
        while l.is_pair() {
            out.push(rt.heap.car(l));
            l = rt.heap.cdr(l);
        }
    }
    Ok(out)
}

fn stage_refused(rt: &mut Runtime, why: &str) -> Value {
    stage_failed(rt, "refused", why, 0, 0)
}

/// What `mapping-lookup` gives of entry `e` (`crate::eqtable::entry`: the
/// value found, or `Value::ABSENT`): `(sum some v)`, or the one `(sum none
/// #u)`, kept in a global made the first time, so that a lookup that finds
/// nothing allocates nothing.
/// `key`'s value in mapped table `t` (`mapfile`), if it has one; a file
/// found malformed fails the run.
fn mapped_lookup(rt: &mut Runtime, t: Value, key: Value) -> Outcome<Option<Value>> {
    match crate::mapfile::lookup(&mut rt.data_plans, &mut rt.heap, t, key) {
        Ok(v) => Ok(v),
        Err(why) => rt.fail(&why, &[]),
    }
}

/// `key`'s value in mapping `t`, or `Value::ABSENT` (`eqtable::entry`).
fn mapping_entry(rt: &mut Runtime, t: Value, key: Value) -> Outcome<Value> {
    if crate::mapfile::is_mapped(&rt.heap, t) {
        return Ok(mapped_lookup(rt, t, key)?.unwrap_or(Value::ABSENT));
    }
    Ok(crate::eqtable::entry(&mut rt.heap, t, key))
}

/// That mapping `t` is not one read from a file, which nothing writes: its
/// type is at `const`, so this never fails a checked program.
fn unwritten(rt: &mut Runtime, t: Value) -> Outcome<()> {
    if crate::mapfile::is_mapped(&rt.heap, t) {
        return rt.fail("a mapping read from a file is never written", &[]);
    }
    Ok(())
}

fn mapping_entry_sum(rt: &mut Runtime, e: Value) -> Value {
    if e != Value::ABSENT {
        return fx26_sum(rt, "some", e);
    }
    let sym = rt.heap.intern("%fx26-mapping-none");
    let none = rt.heap.global_of(sym);
    if none != Value::UNBOUND {
        return none;
    }
    let none = fx26_sum(rt, "none", Value::UNIT);
    rt.heap.set_global_of(sym, none);
    none
}

fn fx26_sum(rt: &mut Runtime, tag: &str, v: Value) -> Value {
    let tag = rt.heap.intern(tag);
    rt.heap.make_frozen(SUM_KIND, &[tag, v])
}

/// What an I/O primitive gives: `(sum done #u)`, or `(sum failed e)`, `e`
/// an `io-error` (`check::IO_ERROR`): its kind, a sum of units, and its
/// description.
fn fx26_io_result(rt: &mut Runtime, r: std::io::Result<()>) -> Value {
    match r {
        Ok(()) => fx26_sum(rt, "done", Value::UNIT),
        Err(e) => {
            let kind = fx26_sum(rt, crate::world::error_kind(&e), Value::UNIT);
            let detail = rt.heap.make_string(&e.to_string());
            let error = rt.heap.make_frozen(PRODUCT_KIND, &[kind, detail]);
            fx26_sum(rt, "failed", error)
        }
    }
}

/// `s`, a string, written to `stream`.
fn fx26_write(rt: &mut Runtime, s: Value, stream: crate::world::Stream) -> Outcome<Value> {
    let text = get_string(rt, s)?;
    let r = rt.world.write(stream, text.as_bytes());
    Ok(fx26_io_result(rt, r))
}

/// A bytevector's length, or a type error.
fn bytevector_in(rt: &mut Runtime, v: Value) -> Outcome<usize> {
    if !rt.heap.is_a(v, ObjType::Bytevector) {
        return rt.type_error("a bytevector", v);
    }
    Ok(rt.heap.bytevector_len(v))
}

/// Bytes `start` to `end` of bytevector `v`, checked: `start` no more than
/// `end`, `end` no more than its length.
fn bytevector_span(rt: &mut Runtime, v: Value, start: Value, end: Value) -> Outcome<(usize, usize)> {
    let n = bytevector_in(rt, v)?;
    let e = index(rt, end, n + 1, "bytevector")?;
    let s = index(rt, start, e + 1, "bytevector")?;
    Ok((s, e))
}

fn string_in(rt: &mut Runtime, v: Value) -> Outcome<usize> {
    if !rt.heap.is_a(v, ObjType::String) {
        return rt.type_error("a string", v);
    }
    Ok(rt.heap.string_len(v))
}

/// Characters `start` to `end` of string `v`, checked as a bytevector's
/// span is.
fn string_span(rt: &mut Runtime, v: Value, start: Value, end: Value) -> Outcome<(usize, usize)> {
    let n = string_in(rt, v)?;
    let e = index(rt, end, n + 1, "string")?;
    let s = index(rt, start, e + 1, "string")?;
    Ok((s, e))
}

fn get_string(rt: &mut Runtime, v: Value) -> Outcome<String> {
    if rt.heap.is_a(v, ObjType::String) {
        return Ok(rt.heap.string_to_rust(v));
    }
    // A slice of one (`TODO.md` §310): a `str` is read wherever a
    // `string` is, its operation's type saying which.
    if rt.heap.str_span(v).is_some() {
        return Ok(rt.heap.str_chars(v).into_iter().collect());
    }
    rt.type_error("a string", v)
}

/// A bytes view (`TODO.md` §310), a whole bytevector or a slice of one:
/// the bytevector holding its bytes, where they start, and how many; or a
/// type error.
fn bytes_view(rt: &mut Runtime, v: Value) -> Outcome<(Value, usize, usize)> {
    match rt.heap.bytes_span(v) {
        Some(s) => Ok(s),
        None => rt.type_error("bytes", v),
    }
}

/// A string view, so.
fn str_view(rt: &mut Runtime, v: Value) -> Outcome<(Value, usize, usize)> {
    match rt.heap.str_span(v) {
        Some(s) => Ok(s),
        None => rt.type_error("a str", v),
    }
}

/// Elements `start` to `end` of a view of `n`, checked as a bytevector's
/// span is; `what` names it in a refusal.
fn view_span(rt: &mut Runtime, n: usize, start: Value, end: Value, what: &str) -> Outcome<(usize, usize)> {
    let e = index(rt, end, n + 1, what)?;
    let s = index(rt, start, e + 1, what)?;
    Ok((s, e))
}

/// A `utf8`'s text, or a type error.
fn get_utf8(rt: &mut Runtime, v: Value) -> Outcome<String> {
    if rt.heap.is_utf8(v) {
        return Ok(rt.heap.utf8_string(v));
    }
    rt.type_error("a utf8", v)
}

/// Byte offset `v` of `utf8` `u`, where a character starts (or, if
/// `end`, its length too), checked: else an error, saying which.
fn utf8_offset(rt: &mut Runtime, u: Value, v: Value, end: bool) -> Outcome<usize> {
    if !rt.heap.is_utf8(u) {
        return rt.type_error("a utf8", u);
    }
    let n = rt.heap.utf8_len(u);
    let k = index(rt, v, n + end as usize, "utf8")?;
    if !rt.heap.utf8_boundary(u, k) {
        return rt.fail("utf8: the offset is inside a character", &[v]);
    }
    Ok(k)
}

/// The character of `utf8` `u` starting at byte offset `v`, and the offset
/// after it: read at once where it is one (its text found once), else
/// `utf8_offset`'s error, saying which.
fn utf8_char(rt: &mut Runtime, u: Value, v: Value) -> Outcome<(char, usize)> {
    if rt.heap.is_utf8(u) && v.is_fixnum() && v.as_fixnum() >= 0 {
        if let Some(read) = rt.heap.utf8_char_at(u, v.as_fixnum() as usize) {
            return Ok(read);
        }
    }
    utf8_offset(rt, u, v, false)?;
    unreachable!("an offset where a character starts reads one")
}

fn get_char(rt: &mut Runtime, v: Value) -> Outcome<char> {
    if v.is_char() {
        return Ok(v.as_char());
    }
    rt.type_error("a character", v)
}

/// A procedure is a closure, a primitive object, or a continuation.
/// Whether `v` is a procedure of FX-26's, made by any machine: Scheme's, or a
/// cellular or native closure, or a continuation of either.
fn fx26_procedure(rt: &Runtime, v: Value) -> bool {
    use fixpt_heap::layout::kind;
    is_procedure(rt, v)
        || (v.is_bloblet()
            && [const { kind("cellular-closure") }, const { kind("native-closure") }, const { kind("cellular-continuation") }].contains(&rt.heap.bloblet_kind(v)))
}

pub fn is_procedure(rt: &Runtime, v: Value) -> bool {
    matches!(
        rt.heap.obj_type(v),
        Some(ObjType::Closure) | Some(ObjType::Primitive) | Some(ObjType::Continuation)
    )
}

// ------------------------------------------------------------------ table

macro_rules! prims {
    ($($name:literal, $min:literal, $max:expr, $kind:expr;)*) => {
        pub static PRIMITIVES: &[PrimDef] = &[
            $(PrimDef { name: $name, min: $min, max: $max, kind: $kind }),*
        ];
    };
}

macro_rules! simple {
    (|$rt:ident, $a:ident| $body:expr) => {
        PrimKind::Simple(|$rt: &mut Runtime, $a: &mut [Value]| -> Outcome<Value> { $body })
    };
}

/// A primitive that runs code ([`PrimKind::Reenters`]).
macro_rules! reenters {
    (|$rt:ident, $a:ident| $body:expr) => {
        PrimKind::Reenters(|$rt: &mut Runtime, $a: &mut [Value]| -> Outcome<Value> { $body })
    };
}

prims! {
    // ---- equivalence ----
    "eq?",     2, Some(2), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(eq(a[0], a[1]))) });
    "eqv?",    2, Some(2), simple!(|rt, a| Ok(Value::boolean(eqv(&rt.heap, a[0], a[1]))));
    "equal?",  2, Some(2), simple!(|rt, a| Ok(Value::boolean(equal(&rt.heap, a[0], a[1]))));
    "not",     1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(a[0].is_false())) });

    // ---- type predicates ----
    "pair?",      1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(a[0].is_pair())) });
    "null?",      1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(a[0].is_null())) });
    "boolean?",   1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(a[0].is_boolean())) });
    "symbol?",    1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Symbol))));
    "string?",    1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::String))));
    "char?",      1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(a[0].is_char())) });
    "vector?",    1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Vector))));
    "bytevector?",1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Bytevector))));
    "procedure?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(is_procedure(rt, a[0]))));
    "number?",    1, Some(1), simple!(|rt, a| Ok(Value::boolean(N::load(&rt.heap, a[0]).is_some())));
    "eof-object?",1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(a[0].is_eof())) });
    "eof-object", 0, Some(0), simple!(|rt, a| { let _ = (&rt, &a); Ok(Value::EOF) });

    "integer?", 1, Some(1), simple!(|rt, a|
        Ok(Value::boolean(N::load(&rt.heap, a[0]).is_some_and(|n| n.is_integer()))));
    "rational?", 1, Some(1), simple!(|rt, a|
        Ok(Value::boolean(N::load(&rt.heap, a[0]).is_some_and(|n| n.is_exact() || n.to_f64().is_finite()))));
    "real?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(N::load(&rt.heap, a[0]).is_some())));
    "exact?", 1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(Value::boolean(n.is_exact())) });
    "inexact?", 1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(Value::boolean(!n.is_exact())) });
    "exact-integer?", 1, Some(1), simple!(|rt, a|
        Ok(Value::boolean(N::load(&rt.heap, a[0]).is_some_and(|n| n.is_exact() && n.is_integer()))));
    "nan?", 1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(Value::boolean(n.to_f64().is_nan())) });

    // ---- arithmetic ----
    "+", 0, None, simple!(|rt, a| fold_num(rt, a, N::Fix(0), |x, y| x.add(y)));
    "*", 0, None, simple!(|rt, a| fold_num(rt, a, N::Fix(1), |x, y| x.mul(y)));
    "-", 1, None, simple!(|rt, a| {
        let first = num(rt, a[0])?;
        if a.len() == 1 { return Ok(first.neg().store(&mut rt.heap)); }
        fold_num(rt, &mut a[1..], first, |x, y| x.sub(y))
    });
    "/", 1, None, simple!(|rt, a| {
        let first = num(rt, a[0])?;
        let mut acc = if a.len() == 1 {
            match N::Fix(1).div(&first) { Ok(v) => v, Err(e) => return numeric_error(rt, e, &[a[0]]) }
        } else { first };
        for (i, v) in a.iter().copied().enumerate().skip(1) {
            let n = num(rt, v)?;
            acc = match acc.div(&n) { Ok(v) => v, Err(e) => return numeric_error(rt, e, &[a[i]]) };
        }
        Ok(acc.store(&mut rt.heap))
    });
    "=",  1, None, simple!(|rt, a| compare_chain(rt, a, |o| o == std::cmp::Ordering::Equal));
    "<",  1, None, simple!(|rt, a| compare_chain(rt, a, |o| o == std::cmp::Ordering::Less));
    ">",  1, None, simple!(|rt, a| compare_chain(rt, a, |o| o == std::cmp::Ordering::Greater));
    "<=", 1, None, simple!(|rt, a| compare_chain(rt, a, |o| o != std::cmp::Ordering::Greater));
    ">=", 1, None, simple!(|rt, a| compare_chain(rt, a, |o| o != std::cmp::Ordering::Less));

    "quotient",  2, Some(2), simple!(|rt, a| {
        let (x, y) = (num(rt, a[0])?, num(rt, a[1])?);
        match x.quotient(&y) { Ok(v) => Ok(v.store(&mut rt.heap)), Err(e) => numeric_error(rt, e, &[a[0], a[1]]) }
    });
    "remainder", 2, Some(2), simple!(|rt, a| {
        let (x, y) = (num(rt, a[0])?, num(rt, a[1])?);
        match x.remainder(&y) { Ok(v) => Ok(v.store(&mut rt.heap)), Err(e) => numeric_error(rt, e, &[a[0], a[1]]) }
    });
    "modulo",    2, Some(2), simple!(|rt, a| {
        let (x, y) = (num(rt, a[0])?, num(rt, a[1])?);
        match x.modulo(&y) { Ok(v) => Ok(v.store(&mut rt.heap)), Err(e) => numeric_error(rt, e, &[a[0], a[1]]) }
    });
    "abs", 1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(n.abs().store(&mut rt.heap)) });
    "gcd", 0, None, simple!(|rt, a| {
        let mut acc = N::Fix(0);
        for (i, v) in a.iter().copied().enumerate() {
            let n = num(rt, v)?;
            acc = match acc.gcd(&n) { Ok(v) => v, Err(e) => return numeric_error(rt, e, &[a[i]]) };
        }
        Ok(acc.abs().store(&mut rt.heap))
    });
    "expt", 2, Some(2), simple!(|rt, a| {
        let (x, y) = (num(rt, a[0])?, num(rt, a[1])?);
        match x.expt(&y) { Ok(v) => Ok(v.store(&mut rt.heap)), Err(e) => numeric_error(rt, e, &[a[0], a[1]]) }
    });
    "%numerator", 1, Some(1), simple!(|rt, a| {
        let n = num(rt, a[0])?;
        Ok(n.numerator().store(&mut rt.heap))
    });
    "%denominator", 1, Some(1), simple!(|rt, a| {
        let n = num(rt, a[0])?;
        Ok(n.denominator().store(&mut rt.heap))
    });
    "sqrt", 1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(n.sqrt().store(&mut rt.heap)) });
    "floor",    1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(n.round_with(RoundMode::Floor).store(&mut rt.heap)) });
    "ceiling",  1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(n.round_with(RoundMode::Ceiling).store(&mut rt.heap)) });
    "truncate", 1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(n.round_with(RoundMode::Truncate).store(&mut rt.heap)) });
    "round",    1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(n.round_with(RoundMode::Round).store(&mut rt.heap)) });
    "exact",    1, Some(1), simple!(|rt, a| {
        let n = num(rt, a[0])?;
        match n.exact() { Ok(v) => Ok(v.store(&mut rt.heap)), Err(e) => numeric_error(rt, e, &[a[0]]) }
    });
    "inexact",  1, Some(1), simple!(|rt, a| { let n = num(rt, a[0])?; Ok(n.inexact().store(&mut rt.heap)) });
    "number->string", 1, Some(2), simple!(|rt, a| {
        let n = num(rt, a[0])?;
        let radix = if a.len() > 1 { int(rt, a[1])? as u32 } else { 10 };
        let s = n.to_string_radix(radix);
        Ok(rt.heap.make_string(&s))
    });
    "string->number", 1, Some(2), simple!(|rt, a| {
        let s = get_string(rt, a[0])?;
        let radix = if a.len() > 1 { int(rt, a[1])? as u32 } else { 10 };
        match fixpt_read::reader::parse_number(&s, radix, None) {
            Some(n) => Ok(crate::num_from_literal(rt, &n)),
            None => Ok(Value::FALSE),
        }
    });

    // ---- pairs and lists ----
    "cons", 2, Some(2), simple!(|rt, a| Ok(rt.heap.cons(a[0], a[1])));
    "car",  1, Some(1), simple!(|rt, a| {
        if a[0].is_pair() { Ok(rt.heap.car(a[0])) } else { rt.type_error("a pair", a[0]) }
    });
    "cdr",  1, Some(1), simple!(|rt, a| {
        if a[0].is_pair() { Ok(rt.heap.cdr(a[0])) } else { rt.type_error("a pair", a[0]) }
    });
    "set-car!", 2, Some(2), simple!(|rt, a| {
        if !a[0].is_pair() { return rt.type_error("a pair", a[0]); }
        rt.heap.set_car(a[0], a[1]); Ok(Value::UNSPECIFIED)
    });
    "set-cdr!", 2, Some(2), simple!(|rt, a| {
        if !a[0].is_pair() { return rt.type_error("a pair", a[0]); }
        rt.heap.set_cdr(a[0], a[1]); Ok(Value::UNSPECIFIED)
    });
    "list", 0, None, simple!(|rt, a| Ok(rt.heap.list_from(a)));
    // Counted, no vector made (Heist's F7: s7st asks at each call).
    "length", 1, Some(1), simple!(|rt, a| {
        match rt.heap.list_len(a[0]) {
            Some(n) => Ok(Value::fixnum(n as i64)),
            None => rt.type_error("a proper list", a[0]),
        }
    });
    "append", 0, None, simple!(|rt, a| {
        if a.is_empty() { return Ok(Value::NULL); }
        let last = a[a.len() - 1];
        let front = match fronts(rt, &a[..a.len() - 1]) {
            Ok(f) => f,
            Err(v) => return rt.type_error("a proper list", v),
        };
        let mut acc = last;
        for v in front.into_iter().rev() { acc = rt.heap.cons(v, acc); }
        Ok(acc)
    });
    // Consed as it is walked, no vector between (`TODO.md` §126).
    "reverse", 1, Some(1), simple!(|rt, a| {
        // A proper list first, a cyclic one refused (`list_len`).
        if rt.heap.list_len(a[0]).is_none() { return rt.type_error("a proper list", a[0]); }
        let (mut acc, mut l) = (Value::NULL, a[0]);
        while l.is_pair() {
            acc = rt.heap.cons(rt.heap.car(l), acc);
            l = rt.heap.cdr(l);
        }
        Ok(acc)
    });

    // ---- symbols ----
    // A name as a program has it (`TODO.md` §366): `string->symbol` holds
    // one starting with `§` or `¤` behind `¤` (`fixpt_read::ordinary_text`),
    // so that no program makes the front end's own name, and
    // `symbol->string` gives it back as it was made.
    "symbol->string", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Symbol) { return rt.type_error("a symbol", a[0]); }
        let text = rt.heap.symbol_name(a[0]);
        if text.starts_with(fixpt_read::ESCAPE) {
            return Ok(rt.heap.make_string(fixpt_read::shown_name(&text)));
        }
        Ok(rt.heap.symbol_to_string(a[0]))
    });
    "string->symbol", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        let name = get_string(rt, a[0])?;
        if name.starts_with([fixpt_read::INTERNAL, fixpt_read::ESCAPE]) {
            return Ok(rt.heap.intern(&fixpt_read::ordinary_text(&name)));
        }
        Ok(rt.heap.intern_string(a[0]))
    });

    // ---- characters ----
    "char->integer", 1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::fixnum(c as i64)) });
    "integer->char", 1, Some(1), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        match u32::try_from(n).ok().and_then(char::from_u32) {
            Some(c) => Ok(Value::char(c)),
            None => rt.fail("not a Unicode scalar value", &[a[0]]),
        }
    });
    "char-upcase",   1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::char(c.to_uppercase().next().unwrap_or(c))) });
    "char-downcase", 1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::char(c.to_lowercase().next().unwrap_or(c))) });
    "char-alphabetic?", 1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::boolean(c.is_alphabetic())) });
    "char-numeric?",    1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::boolean(c.is_numeric())) });
    "char-whitespace?", 1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::boolean(c.is_whitespace())) });
    "char-upper-case?", 1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::boolean(c.is_uppercase())) });
    "char-lower-case?", 1, Some(1), simple!(|rt, a| { let c = get_char(rt, a[0])?; Ok(Value::boolean(c.is_lowercase())) });

    // ---- strings ----
    "string-length", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        Ok(Value::fixnum(rt.heap.string_len(a[0]) as i64))
    });
    "string-ref", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        let n = rt.heap.string_len(a[0]);
        let i = index(rt, a[1], n, "string")?;
        Ok(Value::char(rt.heap.string_ref(a[0], i)))
    });
    "string-set!", 3, Some(3), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        let n = rt.heap.string_len(a[0]);
        let i = index(rt, a[1], n, "string")?;
        let c = get_char(rt, a[2])?;
        rt.heap.string_set(a[0], i, c);
        Ok(Value::UNSPECIFIED)
    });
    "make-string", 1, Some(2), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if n < 0 { return rt.fail("string length must be non-negative", &[a[0]]); }
        let c = if a.len() > 1 { get_char(rt, a[1])? } else { ' ' };
        let chars = vec![c; n as usize];
        Ok(rt.heap.string_from_chars(&chars))
    });
    "string", 0, None, simple!(|rt, a| {
        for v in a.iter().copied() { get_char(rt, v)?; }
        Ok(rt.heap.string_with(a.len(), |_, k| a[k].as_char() as u32))
    });
    // In time for the part taken, not the whole string: a reader takes
    // each atom of a file's text so.
    // Of a string view (`TODO.md` §310): a slice's piece of its owner.
    "substring", 3, Some(3), simple!(|rt, a| {
        let Some((owner, at, n)) = rt.heap.str_span(a[0]) else { return rt.type_error("a string", a[0]) };
        let start = int(rt, a[1])?; let end = int(rt, a[2])?;
        if start < 0 || end < start || end as usize > n {
            return rt.fail("substring range out of bounds", &[a[1], a[2]]);
        }
        Ok(rt.heap.substring(owner, at + start as usize, at + end as usize))
    });
    "string-append", 0, None, simple!(|rt, a| {
        // Straight from the heap into the one string made.
        for v in a.iter().copied() {
            if !rt.heap.is_a(v, ObjType::String) { return rt.type_error("a string", v); }
        }
        Ok(rt.heap.string_append(a))
    });
    // Each from the other in place, no vector between (`TODO.md` §126).
    "string->list", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        let mut acc = Value::NULL;
        for i in (0..rt.heap.string_len(a[0])).rev() {
            let c = rt.heap.string_ref(a[0], i);
            acc = rt.heap.cons(Value::char(c), acc);
        }
        Ok(acc)
    });
    "list->string", 1, Some(1), simple!(|rt, a| {
        // A proper list first (a cyclic one refused, `list_len`), then of
        // characters, as the errors were.
        let Some(n) = rt.heap.list_len(a[0]) else { return rt.type_error("a proper list", a[0]) };
        let mut l = a[0];
        while l.is_pair() {
            get_char(rt, rt.heap.car(l))?;
            l = rt.heap.cdr(l);
        }
        let mut at = a[0];
        Ok(rt.heap.string_with(n, |h, _| {
            let c = h.car(at);
            at = h.cdr(at);
            c.as_char() as u32
        }))
    });
    "string=?", 1, None, simple!(|rt, a| string_chain(rt, a, |o| o == std::cmp::Ordering::Equal));
    "string<?", 1, None, simple!(|rt, a| string_chain(rt, a, |o| o == std::cmp::Ordering::Less));
    "string>?", 1, None, simple!(|rt, a| string_chain(rt, a, |o| o == std::cmp::Ordering::Greater));
    "string<=?",1, None, simple!(|rt, a| string_chain(rt, a, |o| o != std::cmp::Ordering::Greater));
    "string>=?",1, None, simple!(|rt, a| string_chain(rt, a, |o| o != std::cmp::Ordering::Less));

    // ---- vectors ----
    "make-vector", 1, Some(2), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if n < 0 { return rt.fail("vector length must be non-negative", &[a[0]]); }
        let fill = if a.len() > 1 { a[1] } else { Value::UNSPECIFIED };
        Ok(rt.heap.make_vector(n as usize, fill))
    });
    "vector", 0, None, simple!(|rt, a| Ok(rt.heap.vector_from(a)));
    "vector-length", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Vector) { return rt.type_error("a vector", a[0]); }
        Ok(Value::fixnum(rt.heap.obj_len(a[0]) as i64))
    });
    "vector-ref", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Vector) { return rt.type_error("a vector", a[0]); }
        let n = rt.heap.obj_len(a[0]);
        let i = index(rt, a[1], n, "vector")?;
        Ok(rt.heap.obj_ref(a[0], i))
    });
    "vector-set!", 3, Some(3), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Vector) { return rt.type_error("a vector", a[0]); }
        let n = rt.heap.obj_len(a[0]);
        let i = index(rt, a[1], n, "vector")?;
        rt.heap.obj_set(a[0], i, a[2]);
        Ok(Value::UNSPECIFIED)
    });
    "vector->list", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Vector) { return rt.type_error("a vector", a[0]); }
        let items: Vec<Value> = (0..rt.heap.obj_len(a[0])).map(|i| rt.heap.obj_ref(a[0], i)).collect();
        Ok(rt.heap.list_from(&items))
    });
    "list->vector", 1, Some(1), simple!(|rt, a| {
        match rt.heap.list_to_vec(a[0]) { Some(v) => Ok(rt.heap.vector_from(&v)), None => rt.type_error("a proper list", a[0]) }
    });
    "vector-fill!", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Vector) { return rt.type_error("a vector", a[0]); }
        for i in 0..rt.heap.obj_len(a[0]) { rt.heap.obj_set(a[0], i, a[1]); }
        Ok(Value::UNSPECIFIED)
    });

    // ---- bytevectors ----
    "make-bytevector", 1, Some(2), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if n < 0 { return rt.fail("bytevector length must be non-negative", &[a[0]]); }
        let fill = if a.len() > 1 { int(rt, a[1])? } else { 0 };
        if !(0..=255).contains(&fill) { return rt.fail("byte out of range", &[a[1]]); }
        Ok(rt.heap.make_bytevector(&vec![fill as u8; n as usize]))
    });
    "bytevector", 0, None, simple!(|rt, a| {
        let mut bytes = Vec::with_capacity(a.len());
        for (i, x) in a.iter().copied().enumerate() {
            let b = int(rt, x)?;
            if !(0..=255).contains(&b) { return rt.fail("byte out of range", &[a[i]]); }
            bytes.push(b as u8);
        }
        Ok(rt.heap.make_bytevector(&bytes))
    });
    "bytevector-length", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Bytevector) { return rt.type_error("a bytevector", a[0]); }
        Ok(Value::fixnum(rt.heap.bytevector_len(a[0]) as i64))
    });
    "bytevector-u8-ref", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Bytevector) { return rt.type_error("a bytevector", a[0]); }
        let n = rt.heap.bytevector_len(a[0]);
        let i = index(rt, a[1], n, "bytevector")?;
        Ok(Value::fixnum(rt.heap.bytevector_ref(a[0], i) as i64))
    });
    "bytevector-u8-set!", 3, Some(3), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Bytevector) { return rt.type_error("a bytevector", a[0]); }
        let n = rt.heap.bytevector_len(a[0]);
        let i = index(rt, a[1], n, "bytevector")?;
        let b = int(rt, a[2])?;
        if !(0..=255).contains(&b) { return rt.fail("byte out of range", &[a[2]]); }
        rt.heap.bytevector_set(a[0], i, b as u8);
        Ok(Value::UNSPECIFIED)
    });

    // FX-26's bytevectors (`TODO.md` §84): a write gives unit; a copy and
    // a span checked; UTF-8 made, and read with the offset of the first
    // byte that is not.
    "%fx26-bytevector-u8-set!", 3, Some(3), simple!(|rt, a| {
        let n = bytevector_in(rt, a[0])?;
        let i = index(rt, a[1], n, "bytevector")?;
        let b = int(rt, a[2])?;
        if !(0..=255).contains(&b) { return rt.fail("byte out of range", &[a[2]]); }
        rt.heap.bytevector_set(a[0], i, b as u8);
        Ok(Value::UNIT)
    });
    // The source a bytes view (`TODO.md` §310).
    "%fx26-bytevector-copy", 3, Some(3), simple!(|rt, a| {
        let (owner, from, n) = bytes_view(rt, a[0])?;
        let (start, end) = view_span(rt, n, a[1], a[2], "bytevector")?;
        let bytes: Vec<u8> = (from + start..from + end).map(|i| rt.heap.bytevector_ref(owner, i)).collect();
        Ok(rt.heap.make_bytevector(&bytes))
    });
    "%fx26-bytevector-copy!", 5, Some(5), simple!(|rt, a| {
        let (owner, from, m) = bytes_view(rt, a[2])?;
        let (start, end) = view_span(rt, m, a[3], a[4], "bytevector")?;
        let n = bytevector_in(rt, a[0])?;
        let at = index(rt, a[1], n + 1, "bytevector")?;
        if at + (end - start) > n { return rt.fail("bytevector-copy!: the bytes do not fit", &[a[1]]); }
        let bytes: Vec<u8> = (from + start..from + end).map(|i| rt.heap.bytevector_ref(owner, i)).collect();
        for (k, b) in bytes.into_iter().enumerate() { rt.heap.bytevector_set(a[0], at + k, b); }
        Ok(Value::UNIT)
    });
    "%fx26-bytevector=?", 2, Some(2), simple!(|rt, a| {
        let (n, m) = (bytevector_in(rt, a[0])?, bytevector_in(rt, a[1])?);
        Ok(Value::boolean(n == m && (0..n).all(|i| rt.heap.bytevector_ref(a[0], i) == rt.heap.bytevector_ref(a[1], i))))
    });
    // FX-26's strings at a region (`(stringof r)`, the user's,
    // 2026-10-28): made, written (a write gives unit), filled and copied,
    // each span checked; a copy is a string of its own.
    "%fx26-make-string", 2, Some(2), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if !(0..1 << 40).contains(&n) { return rt.fail("string length must be non-negative", &[a[0]]); }
        let c = get_char(rt, a[1])? as u32;
        Ok(rt.heap.string_with(n as usize, |_, _| c))
    });
    "%fx26-string-set!", 3, Some(3), simple!(|rt, a| {
        let n = string_in(rt, a[0])?;
        let i = index(rt, a[1], n, "string")?;
        let c = get_char(rt, a[2])?;
        rt.heap.string_set(a[0], i, c);
        Ok(Value::UNIT)
    });
    "%fx26-string-fill!", 2, Some(2), simple!(|rt, a| {
        let n = string_in(rt, a[0])?;
        let c = get_char(rt, a[1])?;
        for i in 0..n { rt.heap.string_set(a[0], i, c); }
        Ok(Value::UNIT)
    });
    "%fx26-string-copy", 3, Some(3), simple!(|rt, a| {
        let (start, end) = string_span(rt, a[0], a[1], a[2])?;
        let s = a[0];
        Ok(rt.heap.string_with(end - start, |h, k| h.string_ref(s, start + k) as u32))
    });
    "%fx26-string-copy!", 5, Some(5), simple!(|rt, a| {
        let (start, end) = string_span(rt, a[2], a[3], a[4])?;
        let n = string_in(rt, a[0])?;
        let at = index(rt, a[1], n + 1, "string")?;
        if at + (end - start) > n { return rt.fail("string-copy!: the characters do not fit", &[a[1]]); }
        // Read all first: the two may be one string, overlapping.
        let chars: Vec<char> = (start..end).map(|i| rt.heap.string_ref(a[2], i)).collect();
        for (k, c) in chars.into_iter().enumerate() { rt.heap.string_set(a[0], at + k, c); }
        Ok(Value::UNIT)
    });
    // A string's text as UTF-8 text, a `utf8`, and back (`TODO.md` §306):
    // a copy each, every character re-encoded. Until 2026-11-23 these were
    // the bytevector conversions, now `%fx26-utf8->bytes` and
    // `%fx26-bytes->utf8`.
    "%fx26-string->utf8", 1, Some(1), simple!(|rt, a| {
        let s = get_string(rt, a[0])?;
        Ok(rt.heap.make_utf8(&s))
    });
    "%fx26-utf8->string", 1, Some(1), simple!(|rt, a| {
        let s = get_utf8(rt, a[0])?;
        Ok(rt.heap.make_string(&s))
    });

    // FX-26's I/O (`TODO.md` §84): the world's streams, an error a value the
    // program sees; `exit` the status recorded, and the run stopped.
    "%fx26-write-out", 1, Some(1), simple!(|rt, a| fx26_write(rt, a[0], crate::world::Stream::Stdout));
    "%fx26-write-err", 1, Some(1), simple!(|rt, a| fx26_write(rt, a[0], crate::world::Stream::Stderr));
    // Files (stage 3): a path as the process's working directory resolves
    // it. A file read whole; a directory's names, sorted by their bytes, so
    // that its answer does not depend on the file system's order; a file
    // replaced whole, atomically: written beside it, then renamed over it.
    "%fx26-read-file", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        Ok(match crate::world::read_regular_file(&path) {
            Ok(bytes) => {
                let bv = rt.heap.make_bytevector(&bytes);
                fx26_sum(rt, "data", bv)
            }
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    "%fx26-list-dir", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        Ok(match crate::world::list_dir(&path) {
            Ok(names) => {
                let mut list = Value::NULL;
                for n in names.iter().rev() {
                    let s = rt.heap.make_string(n);
                    list = rt.heap.cons(s, list);
                }
                fx26_sum(rt, "names", list)
            }
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    "%fx26-write-file", 2, Some(2), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        bytes_view(rt, a[1])?;
        let bytes = rt.heap.bytes_of(a[1]);
        let r = crate::world::replace_file(&path, &bytes, crate::world::Flush::Durable);
        Ok(fx26_io_result(rt, r))
    });
    // The standard input (stage 5): a line, the end, or a failure.
    "%fx26-read-line", 0, Some(0), simple!(|rt, _a| {
        Ok(match rt.world.read_line() {
            Ok(crate::world::Line::Text(s)) => {
                let s = rt.heap.make_string(&s);
                fx26_sum(rt, "line", s)
            }
            Ok(crate::world::Line::Eof) => fx26_sum(rt, "eof", Value::UNIT),
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    // The standard input by bytes, and the terminal (`TODO.md` §95): a
    // byte, or the end; as many bytes as have come, into a bytevector's
    // span, at least one, or the end; whether a read would not wait. Raw
    // mode, the modes before it, and the size, each `not-a-terminal` if
    // the standard input is none.
    "%fx26-read-byte", 0, Some(0), simple!(|rt, _a| {
        Ok(match rt.world.read_byte() {
            Ok(Some(b)) => fx26_sum(rt, "byte", Value::fixnum(b as i64)),
            Ok(None) => fx26_sum(rt, "eof", Value::UNIT),
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    "%fx26-read-bytes", 3, Some(3), simple!(|rt, a| {
        let (start, end) = bytevector_span(rt, a[0], a[1], a[2])?;
        if start == end {
            return Ok(fx26_sum(rt, "count", Value::fixnum(0)));
        }
        Ok(match rt.world.read_bytes(end - start) {
            Ok(bytes) if bytes.is_empty() => fx26_sum(rt, "eof", Value::UNIT),
            Ok(bytes) => {
                for (k, b) in bytes.iter().enumerate() {
                    rt.heap.bytevector_set(a[0], start + k, *b);
                }
                fx26_sum(rt, "count", Value::fixnum(bytes.len() as i64))
            }
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    "%fx26-stdin-ready?", 0, Some(0), simple!(|rt, _a| Ok(Value::boolean(rt.world.stdin_ready())));
    "%fx26-terminal-raw", 0, Some(0), simple!(|rt, _a| {
        Ok(match rt.world.terminal_raw() {
            Some(r) => fx26_io_result(rt, r),
            None => fx26_sum(rt, "not-a-terminal", Value::UNIT),
        })
    });
    "%fx26-terminal-restore", 0, Some(0), simple!(|rt, _a| {
        Ok(match rt.world.terminal_restore() {
            Some(r) => fx26_io_result(rt, r),
            None => fx26_sum(rt, "not-a-terminal", Value::UNIT),
        })
    });
    "%fx26-terminal-size", 0, Some(0), simple!(|rt, _a| {
        Ok(match rt.world.terminal_size() {
            Some(Ok((rows, columns))) => {
                let size = rt.heap.make_frozen(PRODUCT_KIND, &[Value::fixnum(rows as i64), Value::fixnum(columns as i64)]);
                fx26_sum(rt, "size", size)
            }
            Some(Err(e)) => fx26_io_result(rt, Err(e)),
            None => fx26_sum(rt, "not-a-terminal", Value::UNIT),
        })
    });
    // Code a program makes (`TODO.md` §97, `docs/research/
    // declared-conventions.md`): a bloblet it made, copied into the code
    // area and sealed; a native closure of that, over nothing, which every
    // machine calls as it calls native code; and whether this one can.
    "%fx26-seal-code", 1, Some(1), simple!(|rt, a| {
        let b = plain_bloblet(rt, a[0])?;
        if !runs_made_code(rt) {
            return rt.fail("seal-code: this machine runs no native code a program makes", &[]);
        }
        if rt.heap.bloblet_head(b).pre != 0 {
            return rt.fail("seal-code: too many fields for code", &[]);
        }
        Ok(rt.heap.seal_code_copy(b))
    });
    "%fx26-native-procedure", 1, Some(1), simple!(|rt, a| {
        if rt.call_native.is_none() {
            return rt.fail("native-procedure: this machine runs no native code", &[]);
        }
        let b = a[0];
        if !(rt.heap.is_code_bloblet(b) && rt.heap.bloblet_kind(b) == PLAIN_BLOBLET && rt.heap.bloblet_head(b).suffix_frozen) {
            return rt.fail("native-procedure: not code that `seal-code` gave", &[b]);
        }
        let c = rt.heap.make_bloblet(const { fixpt_heap::layout::kind("native-closure") }, 1, 0, true);
        rt.heap.set_bloblet_slot(c, fixpt_heap::layout::cellular::CLOSURE_WORD, b);
        Ok(c)
    });
    "%fx26-native-code?", 0, Some(0), simple!(|rt, _a| Ok(Value::boolean(runs_made_code(rt))));
    "%fx26-native-convention", 0, Some(0), simple!(|rt, _a| {
        let mut list = Value::NULL;
        for line in crate::NATIVE_CONVENTION.lines().rev() {
            let s = rt.heap.make_string(line);
            list = rt.heap.cons(s, list);
        }
        Ok(list)
    });
    // The clock (stage 4): monotonic nanoseconds since the run began; and
    // the program's own arguments, as `fixpt run … -- ARG…` gives them.
    "%fx26-clock", 0, Some(0), simple!(|rt, _a| Ok(exact_out(rt, crate::world::clock_ns() as i128)));
    // A call of the scheduler's `preempt` made at a poll returned: the
    // cellular machines' trampoline's (`sched::preempt_done`).
    "%fx26-preempt-done", 0, Some(0), simple!(|rt, _a| {
        crate::sched::preempt_done(rt);
        Ok(Value::UNIT)
    });
    "%fx26-sleep-until", 1, Some(1), simple!(|rt, a| {
        let t = fixed_in(rt, a[0], Width::I64)?;
        crate::world::sleep_until(t as i64);
        Ok(Value::UNIT)
    });
    "%fx26-args", 0, Some(0), simple!(|rt, _a| {
        let args = rt.world.args.clone();
        let mut list = Value::NULL;
        for arg in args.iter().rev() {
            let s = rt.heap.make_string(arg);
            list = rt.heap.cons(s, list);
        }
        Ok(list)
    });
    "%fx26-exit", 1, Some(1), simple!(|rt, a| {
        let Some(n) = exact_bigint(rt, a[0]) else { return rt.type_error("an exact integer", a[0]) };
        let m = num_bigint::BigInt::from(256);
        let status = i32::try_from(((n % &m) + &m) % &m).expect("a byte");
        rt.world.exit = Some(status);
        rt.fail(&format!("the program exits with status {status}"), &[])
    });

    // ---- errors ----
    "error", 1, None, simple!(|rt, a| {
        let msg = get_string(rt, a[0])?;
        let obj = rt.error_object(&msg, &a[1..]);
        Err(crate::error::Thrown::raise(obj))
    });
    "error-object?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.is_error_object(a[0]))));
    "error-object-message", 1, Some(1), simple!(|rt, a| {
        if !rt.is_error_object(a[0]) { return rt.type_error("an error object", a[0]); }
        Ok(rt.heap.obj_ref(a[0], 1))
    });
    "error-object-irritants", 1, Some(1), simple!(|rt, a| {
        if !rt.is_error_object(a[0]) { return rt.type_error("an error object", a[0]); }
        Ok(rt.heap.obj_ref(a[0], 2))
    });

    // ---- records (the substrate for define-record-type) ----
    "%make-record-type", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Symbol) { return rt.type_error("a symbol", a[0]); }
        let names = match rt.heap.list_to_vec(a[1]) { Some(v) => v, None => return rt.type_error("a list of field names", a[1]) };
        let fields = rt.heap.vector_from(&names);
        let rtd = rt.heap.alloc(ObjType::RecordType, 2, Value::UNSPECIFIED);
        rt.heap.obj_set(rtd, 0, a[0]);
        rt.heap.obj_set(rtd, 1, fields);
        Ok(rtd)
    });
    "%record", 1, None, simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::RecordType) { return rt.type_error("a record type", a[0]); }
        let obj = rt.heap.alloc(ObjType::Record, a.len(), Value::UNSPECIFIED);
        for (i, v) in a.iter().enumerate() { rt.heap.obj_set(obj, i, *v); }
        Ok(obj)
    });
    "%record-of-type?", 2, Some(2), simple!(|rt, a| {
        Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Record)
            && rt.heap.obj_len(a[0]) >= 1
            && rt.heap.obj_ref(a[0], 0) == a[1]))
    });
    "%record-ref", 3, Some(3), simple!(|rt, a| {
        if !(rt.heap.is_a(a[0], ObjType::Record) && rt.heap.obj_len(a[0]) >= 1 && rt.heap.obj_ref(a[0], 0) == a[1]) {
            return rt.type_error("a record of the expected type", a[0]);
        }
        let n = rt.heap.obj_len(a[0]);
        let i = index(rt, a[2], n - 1, "record field")?;
        Ok(rt.heap.obj_ref(a[0], i + 1))
    });
    "%record-set!", 4, Some(4), simple!(|rt, a| {
        if !(rt.heap.is_a(a[0], ObjType::Record) && rt.heap.obj_len(a[0]) >= 1 && rt.heap.obj_ref(a[0], 0) == a[1]) {
            return rt.type_error("a record of the expected type", a[0]);
        }
        let n = rt.heap.obj_len(a[0]);
        let i = index(rt, a[2], n - 1, "record field")?;
        rt.heap.obj_set(a[0], i + 1, a[3]);
        Ok(Value::UNSPECIFIED)
    });

    // ---- ports ----
    "%open-input-file", 1, Some(1), simple!(|rt, a| {
        let name = get_string(rt, a[0])?;
        let path = rt.file_base.join(&name);
        match std::fs::read_to_string(&path) {
            Ok(text) => Ok(crate::port::make_input_port(rt, &name, &text)),
            Err(e) => rt.fail(&format!("cannot open {}: {e}", path.display()), &[a[0]]),
        }
    });
    "%standard-output", 0, Some(0), simple!(|rt, a| { let _ = &a; Ok(crate::port::make_stdout_port(rt)) });
    "%port?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Port))));
    "%port-read-char", 1, Some(1), simple!(|rt, a| crate::port::read_char(rt, a[0], true));
    "%port-peek-char", 1, Some(1), simple!(|rt, a| crate::port::read_char(rt, a[0], false));
    "%port-at-eof?", 1, Some(1), simple!(|rt, a| {
        let eof = crate::port::at_eof(rt, a[0])?;
        Ok(Value::boolean(eof))
    });
    "%port-read-datum", 1, Some(2), simple!(|rt, a| {
        let fold = a.len() > 1 && a[1].is_true();
        crate::port::read_datum(rt, a[0], fold)
    });
    "%port-write-string", 2, Some(2), simple!(|rt, a| {
        let text = get_string(rt, a[1])?;
        crate::port::write_string(rt, a[0], &text)
    });
    "%datum->string", 1, Some(1), simple!(|rt, a| {
        let text = display_value(&rt.heap, a[0]);
        Ok(rt.heap.make_string(&text))
    });
    "%close-port", 1, Some(1), simple!(|rt, a| {
        let _ = &rt;
        let _ = &a;
        Ok(Value::UNSPECIFIED)
    });

    // ---- output ----
    "display", 1, Some(2), simple!(|rt, a| { let s = display_value(&rt.heap, a[0]); rt.emit(&s); Ok(Value::UNSPECIFIED) });
    "write",   1, Some(2), simple!(|rt, a| { let s = write_value(&rt.heap, a[0]); rt.emit(&s); Ok(Value::UNSPECIFIED) });
    "newline", 0, Some(1), simple!(|rt, a| { let _ = &a; rt.emit("\n"); Ok(Value::UNSPECIFIED) });
    "write-string", 1, Some(2), simple!(|rt, a| { let s = get_string(rt, a[0])?; rt.emit(&s); Ok(Value::UNSPECIFIED) });
    "write-char", 1, Some(2), simple!(|rt, a| { let c = get_char(rt, a[0])?; rt.emit(&c.to_string()); Ok(Value::UNSPECIFIED) });

    // ---- engine operations ----
    "apply",            1, None,    PrimKind::Engine(EngineOp::Apply);
    "%call/cc",         1, Some(1), PrimKind::Engine(EngineOp::CallCC);
    "values",           0, None,    PrimKind::Engine(EngineOp::Values);
    "call-with-values", 2, Some(2), PrimKind::Engine(EngineOp::CallWithValues);

    // ---- the floor of the condition system ----
    // Reached only when the prelude's `raise` finds no handler installed; the
    // engine turns this into a real abort rather than another Scheme raise,
    // which is what stops the obvious infinite regress.
    "%raise-uncaught", 1, Some(1), simple!(|rt, a| {
        let _ = &rt;
        Err(crate::error::Thrown::fatal(a[0]))
    });

    // ---- promises ----
    // `delay` and `delay-force` expand to these; `force` is an engine
    // operation because forcing re-enters evaluation.
    "%make-promise-thunk", 1, Some(1), simple!(|rt, a| Ok(make_promise(rt, PROMISE_THUNK, a[0])));
    "%make-promise-lazy",  1, Some(1), simple!(|rt, a| Ok(make_promise(rt, PROMISE_LAZY, a[0])));
    "make-promise", 1, Some(1), simple!(|rt, a| {
        // R7RS: an already-made promise is returned unchanged.
        if rt.heap.is_a(a[0], ObjType::Promise) { return Ok(a[0]); }
        Ok(make_promise(rt, PROMISE_FORCED, a[0]))
    });
    "promise?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Promise))));
    "%promise-state", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Promise) { return rt.type_error("a promise", a[0]); }
        Ok(rt.heap.obj_ref(a[0], 0))
    });
    "%promise-value", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Promise) { return rt.type_error("a promise", a[0]); }
        Ok(rt.heap.obj_ref(a[0], 1))
    });
    "%promise-set-forced!", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Promise) { return rt.type_error("a promise", a[0]); }
        rt.heap.obj_set(a[0], 0, Value::fixnum(PROMISE_FORCED));
        rt.heap.obj_set(a[0], 1, a[1]);
        Ok(Value::UNSPECIFIED)
    });

    // ---- boxes ----
    // Assignment conversion's cells. Reached only through `Node::PrimCall`,
    // never through a global, so redefining `vector-ref` cannot break `set!`.
    // ---- bloblets (`docs/object-model.md`) ----
    // Fields are named by `k`, their negative offset from the suffix; field
    // 1 is the trailer, so a bloblet made here has fields 2 through F. Any
    // bloblet can be read; only plain ones (kind `bloblet`) written, so the
    // engines' own objects cannot be changed from here.
    "%make-bloblet", 1, None, simple!(|rt, a| {
        let bytes = int(rt, a[0])?;
        if !(0..=u32::MAX as i64).contains(&bytes) { return rt.fail("a bloblet's suffix is 0 to 4 GiB", &[a[0]]); }
        let n = a.len() - 1;
        let b = rt.heap.make_bloblet(PLAIN_BLOBLET, n, bytes as usize, true);
        for (i, v) in a[1..].iter().enumerate() {
            rt.heap.set_bloblet_value(b, i, *v);
        }
        Ok(b)
    });
    "%make-bloblet-filled", 3, Some(3), simple!(|rt, a| {
        let bytes = int(rt, a[0])?;
        let n = int(rt, a[1])?;
        if !(0..=u32::MAX as i64).contains(&bytes) { return rt.fail("a bloblet's suffix is 0 to 4 GiB", &[a[0]]); }
        if !(0..1 << 40).contains(&n) { return rt.fail("a bloblet's field count must be non-negative", &[a[1]]); }
        let b = rt.heap.make_bloblet(PLAIN_BLOBLET, n as usize, bytes as usize, true);
        for i in 0..n as usize {
            rt.heap.set_bloblet_value(b, i, a[2]);
        }
        Ok(b)
    });
    // FNV-1a over the characters, kept to a non-negative fixnum: the same
    // string always hashes the same, across runs and collections.
    // FX-26's standard operations that Scheme runs as procedures of its
    // own: primitives here, so that cellular code can call them too.
    "%fx26-char-in?", 2, Some(2), simple!(|rt, a| {
        let c = get_char(rt, a[0])?;
        if !rt.heap.is_a(a[1], ObjType::String) {
            return rt.type_error("a string", a[1]);
        }
        // Looked for in place: a scanner asks this of each character it reads.
        Ok(Value::boolean(rt.heap.string_has(a[1], c)))
    });
    // `f64`, IEEE binary64, on flonums (`docs/fx26.md`, "Floats").
    "%fx26-f64+", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "add"));
    "%fx26-f64-", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "sub"));
    "%fx26-f64*", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "mul"));
    "%fx26-f64/", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "div"));
    "%fx26-f64-min", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "min"));
    "%fx26-f64-max", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "max"));
    "%fx26-f64-atan2", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "atan2"));
    "%fx26-f64-expt", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "expt"));
    "%fx26-f64<", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "lt"));
    "%fx26-f64<=", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "le"));
    "%fx26-f64>", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "gt"));
    "%fx26-f64>=", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "ge"));
    "%fx26-f64=", 2, Some(2), simple!(|rt, a| f64_op(rt, a, "eq"));
    "%fx26-f64-abs", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "abs"));
    "%fx26-f64-neg", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "neg"));
    "%fx26-f64-sqrt", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "sqrt"));
    "%fx26-f64-floor", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "floor"));
    "%fx26-f64-ceiling", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "ceiling"));
    "%fx26-f64-truncate", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "truncate"));
    "%fx26-f64-round", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "round"));
    "%fx26-f64-exp", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "exp"));
    "%fx26-f64-log", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "log"));
    "%fx26-f64-sin", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "sin"));
    "%fx26-f64-cos", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "cos"));
    "%fx26-f64-tan", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "tan"));
    "%fx26-f64-asin", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "asin"));
    "%fx26-f64-acos", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "acos"));
    "%fx26-f64-atan", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "atan"));
    "%fx26-f64-nan?", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "nan?"));
    "%fx26-f64-infinite?", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "infinite?"));
    "%fx26-f64-finite?", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "finite?"));
    "%fx26-f64->string", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "->string"));
    "%fx26-f64->int", 1, Some(1), simple!(|rt, a| f64_op(rt, a, "->int"));
    // `int->f64`, correctly rounded, of any exact integer.
    "%fx26-int->f64", 1, Some(1), simple!(|rt, a| {
        match exact_bigint(rt, a[0]) {
            Some(b) => {
                let x = num_traits::ToPrimitive::to_f64(&b).unwrap_or(f64::NAN);
                Ok(rt.heap.make_flonum(x))
            }
            None => rt.type_error("an exact integer", a[0]),
        }
    });
    // `string->f64`: Rust's correctly rounded reading; a list of it, or none.
    "%fx26-string->f64", 1, Some(1), simple!(|rt, a| {
        let s = get_string(rt, a[0])?;
        match fixpt_read::reader::parse_number(&s, 10, None) {
            Some(fixpt_read::Num::Real(x)) => { let v = rt.heap.make_flonum(x); Ok(rt.heap.cons(v, Value::NULL)) }
            Some(fixpt_read::Num::Int(n)) => { let v = rt.heap.make_flonum(n as f64); Ok(rt.heap.cons(v, Value::NULL)) }
            _ => Ok(Value::NULL),
        }
    });
    // `f32`, IEEE binary32, immediates (`docs/fx26.md`, "Floats").
    "%fx26-f32+", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "add"));
    "%fx26-f32-", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "sub"));
    "%fx26-f32*", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "mul"));
    "%fx26-f32/", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "div"));
    "%fx26-f32-min", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "min"));
    "%fx26-f32-max", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "max"));
    "%fx26-f32<", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "lt"));
    "%fx26-f32<=", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "le"));
    "%fx26-f32>", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "gt"));
    "%fx26-f32>=", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "ge"));
    "%fx26-f32=", 2, Some(2), simple!(|rt, a| f32_op(rt, a, "eq"));
    "%fx26-f32-abs", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "abs"));
    "%fx26-f32-neg", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "neg"));
    "%fx26-f32-sqrt", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "sqrt"));
    "%fx26-f32-floor", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "floor"));
    "%fx26-f32-ceiling", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "ceiling"));
    "%fx26-f32-truncate", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "truncate"));
    "%fx26-f32-round", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "round"));
    "%fx26-f32-nan?", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "nan?"));
    "%fx26-f32-infinite?", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "infinite?"));
    "%fx26-f32-finite?", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "finite?"));
    "%fx26-f32->string", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "->string"));
    "%fx26-f32->int", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "->int"));
    "%fx26-f32->f64", 1, Some(1), simple!(|rt, a| f32_op(rt, a, "->f64"));
    "%fx26-f64->f32", 1, Some(1), simple!(|rt, a| { let x = f64_in(rt, a[0])?; Ok(Value::f32(x as f32)) });
    // A float's bits, and back.
    "%fx26-f64->bits", 1, Some(1), simple!(|rt, a| { let x = f64_in(rt, a[0])?; Ok(exact_out(rt, x.to_bits() as i128)) });
    "%fx26-bits->f64", 1, Some(1), simple!(|rt, a| {
        let b = fixed_in(rt, a[0], Width::U64)?;
        Ok(rt.heap.make_flonum(f64::from_bits(b as u64)))
    });
    "%fx26-f32->bits", 1, Some(1), simple!(|rt, a| { let x = f32_in(rt, a[0])?; Ok(Value::fixnum(x.to_bits() as i64)) });
    "%fx26-bits->f32", 1, Some(1), simple!(|rt, a| {
        let b = fixed_in(rt, a[0], Width::U32)?;
        Ok(Value::f32(f32::from_bits(b as u32)))
    });
    // `int->f32`, correctly rounded (not through an f64, which would round
    // twice).
    "%fx26-int->f32", 1, Some(1), simple!(|rt, a| match exact_bigint(rt, a[0]) {
        Some(b) => Ok(Value::f32(num_traits::ToPrimitive::to_f32(&b).unwrap_or(f32::NAN))),
        None => rt.type_error("an exact integer", a[0]),
    });
    // Flat arrays (`flatarrayof`, Q6): made by a layout, elements raw.
    "%fx26-flat-i32", 0, Some(0), simple!(|_rt, _a| Ok(Value::fixnum(fixpt_heap::layout::FLAT_I32)));
    "%fx26-flat-u32", 0, Some(0), simple!(|_rt, _a| Ok(Value::fixnum(fixpt_heap::layout::FLAT_U32)));
    "%fx26-flat-i64", 0, Some(0), simple!(|_rt, _a| Ok(Value::fixnum(fixpt_heap::layout::FLAT_I64)));
    "%fx26-flat-u64", 0, Some(0), simple!(|_rt, _a| Ok(Value::fixnum(fixpt_heap::layout::FLAT_U64)));
    "%fx26-flat-f32", 0, Some(0), simple!(|_rt, _a| Ok(Value::fixnum(fixpt_heap::layout::FLAT_F32)));
    "%fx26-flat-f64", 0, Some(0), simple!(|_rt, _a| Ok(Value::fixnum(fixpt_heap::layout::FLAT_F64)));
    "%fx26-make-flatarray", 3, Some(3), simple!(|rt, a| {
        let code = int(rt, a[0])?;
        let n = match int(rt, a[1])? { n if n >= 0 => n as usize, _ => return rt.fail("make-flatarray: a negative length", &[a[1]]) };
        let bits = flat_bits_of(rt, code, a[2])?;
        let arr = rt.heap.make_flat_array(code, n);
        if bits != 0 {
            for i in 0..n {
                rt.heap.set_flat_bits(arr, i, bits);
            }
        }
        Ok(arr)
    });
    "%fx26-flatarray-ref", 2, Some(2), simple!(|rt, a| {
        let i = flat_at(rt, a[0], a[1])?;
        let code = rt.heap.flat_array_code(a[0]);
        let bits = rt.heap.flat_bits(a[0], i);
        Ok(flat_value(rt, code, bits))
    });
    "%fx26-flatarray-set!", 3, Some(3), simple!(|rt, a| {
        let i = flat_at(rt, a[0], a[1])?;
        let code = rt.heap.flat_array_code(a[0]);
        let bits = flat_bits_of(rt, code, a[2])?;
        rt.heap.set_flat_bits(a[0], i, bits);
        Ok(Value::UNIT)
    });
    "%fx26-flatarray-length", 1, Some(1), simple!(|rt, a| {
        let n = rt.heap.flat_array_len(a[0]);
        Ok(Value::fixnum(n as i64))
    });
    // Identity (PLAN.md Q5): a key kind's dictionary, at run time its
    // keys' description (`crate::eqtable`), here `0`, by identity; and
    // tables, keyed as their description says (`TODO.md` §317).
    "%fx26-address-identity", 0, Some(0), simple!(|_rt, _a| Ok(Value::fixnum(0)));
    "%fx26-make-eqtable", 1, Some(1), simple!(|rt, a| Ok(crate::eqtable::make(&mut rt.heap, a[0], false)));
    // Each read of a mapping read from a file is its own (`mapfile`); a
    // write of one its type refuses (`const`), and the runtime too.
    "%fx26-eqtable-ref", 3, Some(3), simple!(|rt, a| {
        if crate::mapfile::is_mapped(&rt.heap, a[0]) {
            return Ok(mapped_lookup(rt, a[0], a[1])?.unwrap_or(a[2]));
        }
        Ok(crate::eqtable::get(&mut rt.heap, a[0], a[1], a[2]))
    });
    "%fx26-eqtable-has?", 2, Some(2), simple!(|rt, a| {
        if crate::mapfile::is_mapped(&rt.heap, a[0]) {
            return match crate::mapfile::has(&mut rt.data_plans, &rt.heap, a[0], a[1]) {
                Ok(b) => Ok(Value::boolean(b)),
                Err(why) => rt.fail(&why, &[]),
            };
        }
        Ok(Value::boolean(crate::eqtable::has(&mut rt.heap, a[0], a[1])))
    });
    "%fx26-eqtable-count", 1, Some(1), simple!(|rt, a| {
        if crate::mapfile::is_mapped(&rt.heap, a[0]) {
            return Ok(Value::fixnum(crate::mapfile::count(&rt.heap, a[0])));
        }
        Ok(Value::fixnum(crate::eqtable::count(&rt.heap, a[0])))
    });
    "%fx26-eqtable-set!", 3, Some(3), simple!(|rt, a| {
        unwritten(rt, a[0])?;
        crate::eqtable::set(&mut rt.heap, a[0], a[1], a[2]);
        Ok(Value::UNIT)
    });
    "%fx26-eqtable-delete!", 2, Some(2), simple!(|rt, a| {
        unwritten(rt, a[0])?;
        crate::eqtable::delete(&mut rt.heap, a[0], a[1]);
        Ok(Value::UNIT)
    });
    // A mapping's lookup, `(sumof (some v) (none unit))`, every `none` one
    // object (`mapping_none`); and what a `tagcase` on it reads instead, so
    // that it allocates nothing (`TODO.md` §324): the value found or `Value::ABSENT`, its
    // tag, its payload, and the sum, for an `else` that binds it. And a
    // mapping emptied.
    "%fx26-mapping-lookup", 2, Some(2), simple!(|rt, a| {
        let e = mapping_entry(rt, a[0], a[1])?;
        Ok(mapping_entry_sum(rt, e))
    });
    "%fx26-mapping-entry", 2, Some(2), simple!(|rt, a| mapping_entry(rt, a[0], a[1]));
    "%fx26-mapping-entry-tag", 1, Some(1), simple!(|rt, a| Ok(rt.heap.intern(if a[0] == Value::ABSENT { "none" } else { "some" })));
    "%fx26-mapping-entry-payload", 1, Some(1), simple!(|_rt, a| Ok(if a[0] == Value::ABSENT { Value::UNIT } else { a[0] }));
    "%fx26-mapping-entry-sum", 1, Some(1), simple!(|rt, a| Ok(mapping_entry_sum(rt, a[0])));
    // `mapping-update!`'s parts: an entry's value, or the default; and the
    // new value written to the entry if it is still the mapping's, else set.
    "%fx26-mapping-entry-value", 2, Some(2), simple!(|_rt, a| Ok(if a[0] == Value::ABSENT { a[1] } else { a[0] }));
    "%fx26-mapping-entry-set!", 4, Some(4), simple!(|rt, a| {
        unwritten(rt, a[0])?;
        crate::eqtable::entry_set(&mut rt.heap, a[0], a[1], a[2], a[3]);
        Ok(Value::UNIT)
    });
    "%fx26-mapping-clear!", 1, Some(1), simple!(|rt, a| {
        unwritten(rt, a[0])?;
        crate::eqtable::clear(&mut rt.heap, a[0]);
        Ok(Value::UNIT)
    });
    // An ordered mapping (`TODO.md` §324): a mapping whose walks give its
    // entries in the order their keys were added.
    "%fx26-make-ordered-eqtable", 1, Some(1), simple!(|rt, a| Ok(crate::eqtable::make(&mut rt.heap, a[0], true)));
    // It as a mapping, the same object: a primitive, not the identity the
    // compilers erase, so that the cell verifier sees the call and its type
    // (no test certifies it, as one does `certify-nat`'s).
    "%fx26-ordered-mapping->mapping", 1, Some(1), simple!(|_rt, a| Ok(a[0]));
    // A walk of a mapping's entries, and its steps, each failing once the
    // mapping has gained, lost or moved an entry since the walk began.
    "%fx26-mapping-walk", 1, Some(1), simple!(|rt, a| Ok(crate::eqtable::walk(&mut rt.heap, a[0])));
    "%fx26-mapping-walk-next!", 1, Some(1), simple!(|rt, a| match crate::eqtable::walk_next(&mut rt.heap, a[0]) {
        Ok(more) => Ok(Value::boolean(more)),
        Err(why) => rt.fail(why, &[]),
    });
    "%fx26-mapping-walk-key", 1, Some(1), simple!(|rt, a| match crate::eqtable::walk_entry(&mut rt.heap, a[0]) {
        Ok((k, _)) => Ok(k),
        Err(why) => rt.fail(why, &[]),
    });
    "%fx26-mapping-walk-value", 1, Some(1), simple!(|rt, a| match crate::eqtable::walk_entry(&mut rt.heap, a[0]) {
        Ok((_, v)) => Ok(v),
        Err(why) => rt.fail(why, &[]),
    });
    // A quoted datum made the one object equal to it (`Heap::intern_datum`,
    // `TODO.md` §51).
    "%fx26-intern-datum", 1, Some(1), simple!(|rt, a| Ok(rt.heap.intern_datum(a[0])));
    // Whether a datum is an `f64`, and it as one (the reader's atoms).
    "%fx26-datum-f64?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.obj_type(a[0]) == Some(ObjType::Flonum))));
    // The fixed-width integers, `i8`, `u8`, `i32`, `u32`, `i64`, `u64` (PLAN.md,
    // Q2 b; `u8` and `i8` kayak's, TODO.md §84):
    // wrapping arithmetic, on values that are the integers they stand for.
    "%fx26-i8+", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "add", Width::I8));
    "%fx26-i8-", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "sub", Width::I8));
    "%fx26-i8*", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "mul", Width::I8));
    "%fx26-i8-quotient", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "quot", Width::I8));
    "%fx26-i8-remainder", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "rem", Width::I8));
    "%fx26-i8-and", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "and", Width::I8));
    "%fx26-i8-or", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "or", Width::I8));
    "%fx26-i8-xor", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "xor", Width::I8));
    "%fx26-i8<", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "lt", Width::I8));
    "%fx26-i8<=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "le", Width::I8));
    "%fx26-i8>", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "gt", Width::I8));
    "%fx26-i8>=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "ge", Width::I8));
    "%fx26-i8=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "eq", Width::I8));
    "%fx26-i8-shl", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shl", Width::I8));
    "%fx26-i8-shr", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shr", Width::I8));
    "%fx26-i8-not", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "not", Width::I8));
    "%fx26-int->i8", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "from", Width::I8));
    "%fx26-i8->int", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "to", Width::I8));
    "%fx26-u8+", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "add", Width::U8));
    "%fx26-u8-", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "sub", Width::U8));
    "%fx26-u8*", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "mul", Width::U8));
    "%fx26-u8-quotient", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "quot", Width::U8));
    "%fx26-u8-remainder", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "rem", Width::U8));
    "%fx26-u8-and", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "and", Width::U8));
    "%fx26-u8-or", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "or", Width::U8));
    "%fx26-u8-xor", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "xor", Width::U8));
    "%fx26-u8<", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "lt", Width::U8));
    "%fx26-u8<=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "le", Width::U8));
    "%fx26-u8>", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "gt", Width::U8));
    "%fx26-u8>=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "ge", Width::U8));
    "%fx26-u8=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "eq", Width::U8));
    "%fx26-u8-shl", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shl", Width::U8));
    "%fx26-u8-shr", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shr", Width::U8));
    "%fx26-u8-not", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "not", Width::U8));
    "%fx26-int->u8", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "from", Width::U8));
    "%fx26-u8->int", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "to", Width::U8));
    "%fx26-i32+", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "add", Width::I32));
    "%fx26-i32-", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "sub", Width::I32));
    "%fx26-i32*", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "mul", Width::I32));
    "%fx26-i32-quotient", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "quot", Width::I32));
    "%fx26-i32-remainder", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "rem", Width::I32));
    "%fx26-i32-and", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "and", Width::I32));
    "%fx26-i32-or", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "or", Width::I32));
    "%fx26-i32-xor", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "xor", Width::I32));
    "%fx26-i32<", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "lt", Width::I32));
    "%fx26-i32<=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "le", Width::I32));
    "%fx26-i32>", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "gt", Width::I32));
    "%fx26-i32>=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "ge", Width::I32));
    "%fx26-i32=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "eq", Width::I32));
    "%fx26-i32-shl", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shl", Width::I32));
    "%fx26-i32-shr", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shr", Width::I32));
    "%fx26-i32-not", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "not", Width::I32));
    "%fx26-int->i32", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "from", Width::I32));
    "%fx26-i32->int", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "to", Width::I32));
    "%fx26-u32+", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "add", Width::U32));
    "%fx26-u32-", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "sub", Width::U32));
    "%fx26-u32*", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "mul", Width::U32));
    "%fx26-u32-quotient", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "quot", Width::U32));
    "%fx26-u32-remainder", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "rem", Width::U32));
    "%fx26-bitwise-and", 2, Some(2), simple!(|rt, a| bitwise(rt, a, "and"));
    "%fx26-bitwise-ior", 2, Some(2), simple!(|rt, a| bitwise(rt, a, "ior"));
    "%fx26-bitwise-xor", 2, Some(2), simple!(|rt, a| bitwise(rt, a, "xor"));
    "%fx26-bitwise-not", 1, Some(1), simple!(|rt, a| bitwise(rt, a, "not"));
    "%fx26-arithmetic-shift", 2, Some(2), simple!(|rt, a| bitwise(rt, a, "shift"));
    "%fx26-u32-and", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "and", Width::U32));
    "%fx26-u32-or", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "or", Width::U32));
    "%fx26-u32-xor", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "xor", Width::U32));
    "%fx26-u32<", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "lt", Width::U32));
    "%fx26-u32<=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "le", Width::U32));
    "%fx26-u32>", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "gt", Width::U32));
    "%fx26-u32>=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "ge", Width::U32));
    "%fx26-u32=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "eq", Width::U32));
    "%fx26-u32-shl", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shl", Width::U32));
    "%fx26-u32-shr", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shr", Width::U32));
    "%fx26-u32-not", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "not", Width::U32));
    "%fx26-int->u32", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "from", Width::U32));
    "%fx26-u32->int", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "to", Width::U32));
    "%fx26-i64+", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "add", Width::I64));
    "%fx26-i64-", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "sub", Width::I64));
    "%fx26-i64*", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "mul", Width::I64));
    "%fx26-i64-quotient", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "quot", Width::I64));
    "%fx26-i64-remainder", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "rem", Width::I64));
    "%fx26-i64-and", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "and", Width::I64));
    "%fx26-i64-or", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "or", Width::I64));
    "%fx26-i64-xor", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "xor", Width::I64));
    "%fx26-i64<", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "lt", Width::I64));
    "%fx26-i64<=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "le", Width::I64));
    "%fx26-i64>", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "gt", Width::I64));
    "%fx26-i64>=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "ge", Width::I64));
    "%fx26-i64=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "eq", Width::I64));
    "%fx26-i64-shl", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shl", Width::I64));
    "%fx26-i64-shr", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shr", Width::I64));
    "%fx26-i64-not", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "not", Width::I64));
    "%fx26-int->i64", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "from", Width::I64));
    "%fx26-i64->int", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "to", Width::I64));
    "%fx26-u64+", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "add", Width::U64));
    "%fx26-u64-", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "sub", Width::U64));
    "%fx26-u64*", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "mul", Width::U64));
    "%fx26-u64-quotient", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "quot", Width::U64));
    "%fx26-u64-remainder", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "rem", Width::U64));
    "%fx26-u64-and", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "and", Width::U64));
    "%fx26-u64-or", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "or", Width::U64));
    "%fx26-u64-xor", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "xor", Width::U64));
    "%fx26-u64<", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "lt", Width::U64));
    "%fx26-u64<=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "le", Width::U64));
    "%fx26-u64>", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "gt", Width::U64));
    "%fx26-u64>=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "ge", Width::U64));
    "%fx26-u64=", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "eq", Width::U64));
    "%fx26-u64-shl", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shl", Width::U64));
    "%fx26-u64-shr", 2, Some(2), simple!(|rt, a| fixed_op(rt, a, "shr", Width::U64));
    "%fx26-u64-not", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "not", Width::U64));
    "%fx26-int->u64", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "from", Width::U64));
    "%fx26-u64->int", 1, Some(1), simple!(|rt, a| fixed_op(rt, a, "to", Width::U64));
    // FX-26's `vlambda` (`§vlambda`): `f`, a procedure of one list, as a
    // variadic one, a cellular closure over `f` of the word `rest; free 0;
    // tailcall 1` (`f` of either convention): however many arguments it is
    // called with (the frame's count), their list, given to `f` in its
    // place. Its register code, for native code, which passes the count in
    // a register at every call: `vargs; save 0; cellular rest 0; setreg 1;
    // lexical 0; pop 0; tailinvoke 1 fx` (`f` of either convention).
    "%fx26-vlambda", 1, Some(1), simple!(|rt, a| {
        use fixpt_heap::layout::cellular::{routine, CLOSURE_FREE0, CLOSURE_WORD, WORD_TWIN};
        use fixpt_heap::layout::regcode::op;
        let f = |n: u64| Value::fixnum(n as i64);
        let cells = [f(const { routine("rest") }), f(const { routine("free") }), Value::fixnum(0), f(const { routine("tailcall") }), Value::fixnum(1)];
        // One word for every `vlambda`, its register code made once.
        let word = rt.heap.shared_word("vlambda", &cells);
        if rt.heap.bloblet_slot(word, WORD_TWIN) == Value::FALSE {
            let name = rt.heap.intern("vlambda");
            let o = |n: &str| Value::fixnum(op(n) as i64);
            let (zero, one) = (Value::fixnum(0), Value::fixnum(1));
            let regs = [
                o("vargs"), o("save"), zero, o("cellular"), f(const { routine("rest") }), zero, o("setreg"), one,
                o("lexical"), zero, o("pop"), zero, o("tailinvoke"), one,
                Value::fixnum(fixpt_heap::layout::regcode::conv("fx") as i64),
            ];
            match rt.heap.make_register_word(name, word, &regs, &[]) {
                Ok(rw) => rt.heap.set_bloblet_slot(word, WORD_TWIN, rw),
                Err(e) => return rt.fail(&e, &[a[0]]),
            }
        }
        let c = rt.heap.make_bloblet(const { fixpt_heap::layout::kind("cellular-closure") }, 2, 0, true);
        rt.heap.set_bloblet_slot(c, CLOSURE_WORD, word);
        rt.heap.set_bloblet_slot(c, CLOSURE_FREE0, a[0]);
        Ok(c)
    });
    // FX-26's `string-compare`: -1, 0 or 1, as `a[0]` comes before, is, or
    // comes after `a[1]`, character by character.
    "%fx26-string-compare", 2, Some(2), simple!(|rt, a| {
        Ok(Value::fixnum(string_cmp(rt, a[0], a[1])? as i64))
    });
    // FX-26's `symbol-compare`: the same, of two symbols' names.
    "%fx26-symbol-compare", 2, Some(2), simple!(|rt, a| {
        for s in [a[0], a[1]] {
            if !rt.heap.is_a(s, ObjType::Symbol) { return rt.type_error("a symbol", s); }
        }
        Ok(Value::fixnum(rt.heap.symbol_cmp(a[0], a[1]) as i64))
    });
    // FX-26's `string-search`: where `a[1]` first occurs in `a[0]` at or
    // after character `a[2]`, in characters; or -1.
    "%fx26-string-search", 3, Some(3), simple!(|rt, a| {
        // In place, code point by code point (`TODO.md` §126).
        for v in [a[0], a[1]] {
            if !rt.heap.is_a(v, ObjType::String) { return rt.type_error("a string", v); }
        }
        let from = int(rt, a[2])?.max(0);
        let at = usize::try_from(from).ok().and_then(|f| rt.heap.string_search(a[0], a[1], f));
        Ok(Value::fixnum(at.map_or(-1, |i| i as i64)))
    });
    // FX-26's `+`, `-`, `*` and `quotient`: `int` is an exact integer, a
    // bignum past a fixnum, on every machine (PLAN.md, Q2).
    "%fx26-add", 2, Some(2), simple!(|rt, a| fx26_int(rt, a, "add"));
    "%fx26-sub", 2, Some(2), simple!(|rt, a| fx26_int(rt, a, "sub"));
    "%fx26-mul", 2, Some(2), simple!(|rt, a| fx26_int(rt, a, "mul"));
    "%fx26-quotient", 2, Some(2), simple!(|rt, a| fx26_int(rt, a, "quotient"));
    // `<` and `=` on ints, for machines' slow paths (a bignum).
    "%fx26-int-less", 2, Some(2), simple!(|rt, a| fx26_int(rt, a, "less"));
    "%fx26-int-eq", 2, Some(2), simple!(|rt, a| fx26_int(rt, a, "eq"));
    // What the benchmark ports wrote for themselves (PLAN.md Q11, DONE.md §14),
    // each of a fixed arity, for compiled code to call.
    "%fx26-remainder", 2, Some(2), simple!(|rt, a| fx26_int(rt, a, "remainder"));
    "%fx26-zero?", 1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(Value::boolean(a[0] == Value::fixnum(0))) });
    "%fx26-max", 2, Some(2), simple!(|rt, a| {
        let less = fx26_int(rt, a, "less")?;
        Ok(if less.is_true() { a[1] } else { a[0] })
    });
    "%fx26-min", 2, Some(2), simple!(|rt, a| {
        let less = fx26_int(rt, a, "less")?;
        Ok(if less.is_true() { a[0] } else { a[1] })
    });
    "%fx26-char<?", 2, Some(2), simple!(|rt, a| { let (x, y) = (get_char(rt, a[0])?, get_char(rt, a[1])?); Ok(Value::boolean(x < y)) });
    "%fx26-char<=?", 2, Some(2), simple!(|rt, a| { let (x, y) = (get_char(rt, a[0])?, get_char(rt, a[1])?); Ok(Value::boolean(x <= y)) });
    "%fx26-char>?", 2, Some(2), simple!(|rt, a| { let (x, y) = (get_char(rt, a[0])?, get_char(rt, a[1])?); Ok(Value::boolean(x > y)) });
    "%fx26-char>=?", 2, Some(2), simple!(|rt, a| { let (x, y) = (get_char(rt, a[0])?, get_char(rt, a[1])?); Ok(Value::boolean(x >= y)) });
    "%fx26-string<?", 2, Some(2), simple!(|rt, a| { let o = string_cmp(rt, a[0], a[1])?; Ok(Value::boolean(o < std::cmp::Ordering::Equal)) });
    "%fx26-string<=?", 2, Some(2), simple!(|rt, a| { let o = string_cmp(rt, a[0], a[1])?; Ok(Value::boolean(o <= std::cmp::Ordering::Equal)) });
    "%fx26-string>?", 2, Some(2), simple!(|rt, a| { let o = string_cmp(rt, a[0], a[1])?; Ok(Value::boolean(o > std::cmp::Ordering::Equal)) });
    "%fx26-string>=?", 2, Some(2), simple!(|rt, a| { let o = string_cmp(rt, a[0], a[1])?; Ok(Value::boolean(o >= std::cmp::Ordering::Equal)) });
    // `(error message)`: the run fails, with the message.
    "%fx26-error", 1, Some(1), simple!(|rt, a| { let m = get_string(rt, a[0])?; rt.fail(&m, &[]) });
    // FX-26's `append` and `string-append` as values (`vsubr`s): applied
    // to a list of their arguments, each a list or a string.
    "%fx26-append-list", 1, Some(1), simple!(|rt, a| {
        let Some(lists) = rt.heap.list_to_vec(a[0]) else { return rt.type_error("a proper list", a[0]) };
        let Some((&last, front)) = lists.split_last() else { return Ok(Value::NULL) };
        let items = match fronts(rt, front) {
            Ok(f) => f,
            Err(v) => return rt.type_error("a proper list", v),
        };
        let mut acc = last;
        for v in items.into_iter().rev() { acc = rt.heap.cons(v, acc); }
        Ok(acc)
    });
    "%fx26-string-append-list", 1, Some(1), simple!(|rt, a| {
        let Some(strings) = rt.heap.list_to_vec(a[0]) else { return rt.type_error("a proper list", a[0]) };
        for v in strings.iter().copied() {
            if !rt.heap.is_a(v, ObjType::String) { return rt.type_error("a string", v); }
        }
        Ok(rt.heap.string_append(&strings))
    });
    // An array's elements as a list, and a list's as an array (`runtime.scm`'s
    // layout: a plain bloblet, element `i` its value `i`).
    "%fx26-array->list", 1, Some(1), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        let n = rt.heap.bloblet_len(b);
        let mut acc = Value::NULL;
        for i in (0..n).rev() { let x = rt.heap.bloblet_value(b, i); acc = rt.heap.cons(x, acc); }
        Ok(acc)
    });
    "%fx26-list->array", 1, Some(1), simple!(|rt, a| {
        let Some(n) = rt.heap.list_len(a[0]) else { return rt.type_error("a proper list", a[0]) };
        let b = rt.heap.make_bloblet(PLAIN_BLOBLET, n, 0, true);
        let mut l = a[0];
        for i in 0..n {
            let x = rt.heap.car(l);
            rt.heap.set_bloblet_value(b, i, x);
            l = rt.heap.cdr(l);
        }
        Ok(b)
    });
    // FX-26's `parse-number`: the number `a[0]` spells in radix `a[1]`
    // (2 to 36), sign and all, in a list; or none.
    "%fx26-parse-number", 2, Some(2), simple!(|rt, a| {
        let s = get_string(rt, a[0])?;
        let radix = radix(rt, a[1])?;
        match fixpt_read::reader::parse_number(&s, radix, None) {
            Some(n) => { let v = crate::num_from_literal(rt, &n); Ok(rt.heap.cons(v, Value::NULL)) }
            None => Ok(Value::NULL),
        }
    });
    // FX-26's `parse-nat`: the natural number `a[0]` spells in radix
    // `a[1]` (2 to 36); or -1, for anything else (a sign included: signed
    // numbers are `parse-number`'s).
    "%fx26-parse-nat", 2, Some(2), simple!(|rt, a| {
        let s = get_string(rt, a[0])?;
        let radix = radix(rt, a[1])?;
        let n = fixpt_read::reader::parse_number(&s, radix, None).map(|n| crate::num_from_literal(rt, &n));
        Ok(match n { Some(v) if v.is_fixnum() && v.as_fixnum() >= 0 => v, _ => Value::fixnum(-1) })
    });
    "%fx26-bytevector", 1, Some(1), simple!(|rt, a| {
        let Some(n) = rt.heap.list_len(a[0]) else { return rt.type_error("a list", a[0]) };
        let (mut bytes, mut l) = (Vec::with_capacity(n), a[0]);
        while l.is_pair() {
            let x = rt.heap.car(l);
            l = rt.heap.cdr(l);
            let b = int(rt, x)?;
            if !(0..=255).contains(&b) { return rt.fail("byte out of range", &[x]); }
            bytes.push(b as u8);
        }
        Ok(rt.heap.make_bytevector(&bytes))
    });
    "%fx26-byte?", 1, Some(1), simple!(|_rt, a| Ok(Value::boolean(a[0].is_fixnum() && (0..=255).contains(&a[0].as_fixnum()))));
    "%fx26-fixnum?", 1, Some(1), simple!(|_rt, a| Ok(Value::boolean(a[0].is_fixnum())));
    // FX-26's `nat?`: an integer no less than 0.
    "%fx26-nat?", 1, Some(1), simple!(|_rt, a| Ok(Value::boolean(a[0].is_fixnum() && a[0].as_fixnum() >= 0)));
    "%fx26-unit-cell", 0, Some(0), simple!(|_rt, _a| Ok(Value::UNIT));
    // FX-26's shape predicates beyond Scheme's (`fixpt-fx26`, `check::SHAPES`):
    // a procedure of any machine's, and a plain bloblet, as an array is.
    "%fx26-procedure?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(fx26_procedure(rt, a[0]))));
    "%fx26-array?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(a[0].is_bloblet() && rt.heap.bloblet_kind(a[0]) == PLAIN_BLOBLET)));
    "%fx26-f32?", 1, Some(1), simple!(|_rt, a| Ok(Value::boolean(a[0].is_f32())));
    "%fx26-box?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Box))));
    "%fx26-sum?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(a[0].is_bloblet() && rt.heap.bloblet_kind(a[0]) == SUM_KIND)));
    "%fx26-product?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(a[0].is_bloblet() && rt.heap.bloblet_kind(a[0]) == PRODUCT_KIND)));
    "%fx26-nil-cell", 0, Some(0), simple!(|_rt, _a| Ok(Value::NULL));
    // A constant sum or product, made while compiling (`wcell-sum`,
    // `wcell-product`): a sum of tag `a[0]` and value `a[1]`; a product of
    // the list `a[0]`'s cells, in order.
    // A lifted procedure's closure, over nothing, made while compiling
    // (`wcell-closure`), and its word set once compiled (`close-over-word!`).
    "%fx26-closure-cell", 0, Some(0), simple!(|rt, _a| Ok(rt.heap.closure_over_nothing()));
    "%fx26-close-over-word!", 2, Some(2), simple!(|rt, a| {
        rt.heap.set_bloblet_slot(a[0], fixpt_heap::layout::cellular::CLOSURE_WORD, a[1]);
        Ok(Value::UNIT)
    });
    // A procedure converted to a convention (`docs/research/native-conventions.md`):
    // `a[1]` is its arity times `convert::ARITY`, plus what it is converted
    // to (`runtime::convert`). Of the program's own state, a procedure
    // already of that convention is itself; one of the other, an adapter
    // (`Runtime::adapt`); anything else is itself, as every machine's call
    // looks at its callee's kind. To or from the other state (`TODO.md`
    // §352), always an adapter: nothing at run time says a native closure's
    // state, so the checker's knowing it is what makes the call sound; into
    // it, any procedure but a native closure made native first.
    "%fx26-convert", 2, Some(2), simple!(|rt, a| {
        use crate::runtime::{convert, AdaptTo};
        let (f, code) = (a[0], a[1].as_fixnum());
        let (n, to) = ((code / convert::ARITY) as usize, code % convert::ARITY);
        let is = |rt: &Runtime, f: Value, k: &str| f.is_bloblet() && rt.heap.bloblet_kind(f) == fixpt_heap::layout::kind(k);
        let cellular = |rt: &Runtime, f: Value| is(rt, f, "cellular-closure") || is(rt, f, "cellular-continuation");
        let steps: &[AdaptTo] = match to {
            convert::NATIVE if cellular(rt, f) => &[AdaptTo::Native],
            convert::CELLULAR if is(rt, f, "native-closure") => &[AdaptTo::Cellular],
            convert::HELD if is(rt, f, "native-closure") => &[AdaptTo::IntoHeld],
            convert::HELD => &[AdaptTo::Native, AdaptTo::IntoHeld],
            convert::HELD_TO_NATIVE => &[AdaptTo::OutOfHeld],
            convert::HELD_TO_CELLULAR => &[AdaptTo::OutOfHeld, AdaptTo::Cellular],
            _ => &[],
        };
        if steps.is_empty() {
            return Ok(f);
        }
        let Some(adapt) = rt.adapt else {
            return rt.fail("no procedure of the other convention can be made here", &[f]);
        };
        let mut v = f;
        for &step in steps {
            v = match adapt(rt, v, n, step) {
                Ok(v) => v,
                Err(m) => return rt.fail(&m, &[f]),
            };
        }
        Ok(v)
    });
    // The closure an `nclosure`'s adapter calls, which a `letrec`'s patch
    // writes into (`TODO.md` §97). Natively nothing: the closure made there
    // is native, no adapter. Of anything else, itself.
    "%fx26-adapted", 1, Some(1), simple!(|rt, a| Ok(rt.heap.adapted(a[0]).unwrap_or(a[0])));
    "%fx26-sum-cell", 2, Some(2), simple!(|rt, a| Ok(rt.heap.make_frozen(SUM_KIND, &a[..2])));
    "%fx26-pair-cell", 2, Some(2), simple!(|rt, a| Ok(rt.heap.cons(a[0], a[1])));
    "%fx26-product-cell", 1, Some(1), simple!(|rt, a| {
        let Some(items) = rt.heap.list_to_vec(a[0]) else { return rt.type_error("a list", a[0]) };
        Ok(rt.heap.make_frozen(PRODUCT_KIND, &items))
    });
    // A global's cell: a plain bloblet whose field 2 is the value, whose
    // field 3 is its name, for showing (`%disassemble`), and whose field 4
    // counts its writes, for the guards (`layout::cellular::GLOBAL_WRITES`). Until its
    // definition runs it holds a procedure that traps when called. A checked
    // program never calls it then; if a compiler's mistake did, a typed call
    // would still meet a closure, and trap.
    "%fx26-make-global", 1, Some(1), simple!(|rt, a| {
        let undefined = rt.heap.undefined_closure();
        use fixpt_heap::layout::cellular::{GLOBAL_FIELDS, GLOBAL_NAME, GLOBAL_VALUE, GLOBAL_WRITES};
        let b = rt.heap.make_bloblet(PLAIN_BLOBLET, GLOBAL_FIELDS, 0, true);
        rt.heap.set_bloblet_slot(b, GLOBAL_VALUE, undefined);
        rt.heap.set_bloblet_slot(b, GLOBAL_NAME, a[0]);
        // As a session planned it, for its definition's stamp.
        let first = if rt.heap.is_a(a[0], fixpt_heap::ObjType::Symbol) { rt.heap.first_global_writes(&rt.heap.symbol_name(a[0])) } else { 0 };
        rt.heap.set_bloblet_slot(b, GLOBAL_WRITES, Value::fixnum(first));
        Ok(b)
    });
    "%fx26-global-writes", 1, Some(1), simple!(|rt, a| {
        use fixpt_heap::layout::cellular::{GLOBAL_FIELDS, GLOBAL_WRITES};
        if !a[0].is_bloblet() || rt.heap.bloblet_head(a[0]).fields < GLOBAL_FIELDS {
            return rt.type_error("a global's cell", a[0]);
        }
        Ok(rt.heap.bloblet_slot(a[0], GLOBAL_WRITES))
    });
    "%fx26-global-name", 1, Some(1), simple!(|rt, a| {
        use fixpt_heap::layout::cellular::{GLOBAL_FIELDS, GLOBAL_NAME};
        if !a[0].is_bloblet() || rt.heap.bloblet_head(a[0]).fields < GLOBAL_FIELDS {
            return rt.type_error("a global's cell", a[0]);
        }
        Ok(rt.heap.bloblet_slot(a[0], GLOBAL_NAME))
    });
    // An I-cell (Arvind's I-structures): a bloblet of its own kind
    // (`sched::make_icell`), written once, read once full. A read of an
    // empty one waits for the write, which only a task can make
    // (`fx26:processes.fx`'s `icell-get`); this one, which waits for
    // nothing, is for a reader that knows it is full.
    "%fx26-make-icell", 0, Some(0), simple!(|rt, _a| Ok(crate::sched::make_icell(&mut rt.heap)));
    "%fx26-icell-put!", 2, Some(2), simple!(|rt, a| crate::sched::icell_put(rt, a[0], a[1]));
    "%fx26-icell-get", 1, Some(1), simple!(|rt, a| {
        if !a[0].is_bloblet() || rt.heap.bloblet_kind(a[0]) != crate::sched::ICELL { return rt.type_error("an i-cell", a[0]) }
        if rt.heap.bloblet_slot(a[0], crate::sched::ICELL_FULL) == Value::FALSE {
            return rt.fail("an i-cell read before it was written", &[]);
        }
        Ok(rt.heap.bloblet_slot(a[0], crate::sched::ICELL_VALUE))
    });
    // FX-26's `flush` (`docs/fx26.md`, "When a write is seen: `flush`"):
    // every I-cell write is seen by every task once made, here, so nothing.
    "%fx26-flush", 0, Some(0), simple!(|rt, _a| { let _ = &rt; Ok(Value::UNIT) });
    // What FX-26's processes and `par` need (`sched`): operation `a[0]` on
    // `a[1]` and `a[2]`. Only the scheduler, `fx26:processes.fx`, calls it.
    "%fx26-sched", 3, Some(3), simple!(|rt, a| {
        if !a[0].is_fixnum() { return rt.type_error("an operation's number", a[0]) }
        crate::sched::run_op(rt, a[0].as_fixnum(), a[1], a[2])
    });
    // A cellular word or closure's code, shown: every word it reaches.
    "%disassemble", 1, Some(1), simple!(|rt, a| {
        let asm = if rt.show_machine_code { rt.machine_code } else { None };
        let native = a[0].is_bloblet() && rt.heap.bloblet_kind(a[0]) == const { fixpt_heap::layout::kind("native-closure") };
        // A native closure: the cellular word it was compiled from, or,
        // asked for machine code (`,disassemble-asm`), its machine code.
        let source = crate::disasm::native_source(&rt.heap, a[0]).filter(|_| native && !rt.show_machine_code);
        let s = match (source, rt.native_code.filter(|_| native).and_then(|f| f(&rt.heap, a[0]))) {
            (Some(text), _) => text,
            (None, Some(s)) => s,
            (None, None) => crate::disasm::disassemble_with(&rt.heap, a[0], asm),
        };
        Ok(rt.heap.make_string(&s))
    });
    "%fx26-string-downcase", 1, Some(1), simple!(|rt, a| { let s = get_string(rt, a[0])?; Ok(rt.heap.make_string(&s.to_lowercase())) });
    "%fx26-string-ci=?", 2, Some(2), simple!(|rt, a| {
        let (x, y) = (get_string(rt, a[0])?, get_string(rt, a[1])?);
        Ok(Value::boolean(x.to_lowercase() == y.to_lowercase()))
    });
    // A list copied; a cyclic one is an error (`list_to_vec` stops on a
    // cycle). Also `apply`'s, whose variadic procedure's rest list must be
    // fresh, as Scheme's is (R7RS 4.1.4, "newly allocated"): FX-26 types it
    // `acyclic`, which the caller's list, if it can be written, is not. A
    // cycle is an error, not a hang, as Racket makes it: `apply` says no
    // `spin`.
    "%fx26-list-copy", 1, Some(1), simple!(|rt, a| {
        let Some(items) = rt.heap.list_to_vec(a[0]) else { return rt.type_error("a list", a[0]) };
        Ok(rt.heap.list_from(&items))
    });
    // No cycle through pairs, vectors, or bloblets' fields: a depth-first
    // walk marking the path it is on and what it has finished, so sharing
    // is fine and only a way back to the path is a cycle. What FX-26's
    // `acyclic?` asks of data, whose storage is only these.
    "%fx26-acyclic?", 1, Some(1), simple!(|rt, a| {
        let h = &rt.heap;
        let kids = |v: Value| -> Vec<Value> {
            if v.is_pair() {
                vec![h.car(v), h.cdr(v)]
            } else if v.is_bloblet() {
                h.bloblet_values(v)
            } else if h.is_a(v, ObjType::Vector) {
                (0..h.obj_len(v)).map(|i| h.obj_ref(v, i)).collect()
            } else {
                Vec::new()
            }
        };
        // 1: on the path; 2: finished.
        let mut mark: fixpt_hash::HashMap<Value, u8> = fixpt_hash::HashMap::default();
        let mut stack: Vec<(Value, Vec<Value>)> = vec![(a[0], kids(a[0]))];
        mark.insert(a[0], 1);
        while let Some((v, ks)) = stack.last_mut() {
            match ks.pop() {
                Some(k) => match mark.get(&k) {
                    Some(1) => return Ok(Value::FALSE),
                    Some(_) => {}
                    None => {
                        mark.insert(k, 1);
                        let kk = kids(k);
                        stack.push((k, kk));
                    }
                },
                None => {
                    mark.insert(*v, 2);
                    stack.pop();
                }
            }
        }
        Ok(Value::TRUE)
    });
    // The first of two: `certify-length`, which only retypes its value.
    "%fx26-first", 2, Some(2), simple!(|_rt, a| Ok(a[0]));
    // A proper list of exactly `n` elements: what FX-26's `confirm-length`
    // asks. A cyclic list is none (`list_len` stops on a cycle).
    "%fx26-length-is?", 2, Some(2), simple!(|rt, a| {
        if !a[1].is_fixnum() { return rt.type_error("a fixnum", a[1]); }
        let n = a[1].as_fixnum();
        Ok(Value::boolean(rt.heap.list_len(a[0]).is_some_and(|len| len as i64 == n)))
    });
    // A proper list: ends in `()`, and has no cycle (tortoise and hare).
    "%fx26-list?", 1, Some(1), simple!(|rt, a| {
        let (mut slow, mut fast) = (a[0], a[0]);
        loop {
            for _ in 0..2 {
                if fast.is_null() { return Ok(Value::TRUE); }
                if !fast.is_pair() { return Ok(Value::FALSE); }
                fast = rt.heap.cdr(fast);
            }
            slow = rt.heap.cdr(slow);
            if slow == fast { return Ok(Value::FALSE); }
        }
    });
    // A cellular word's cells, looked at: for the compiler to machine code
    // written in FX-26. Words are frozen, so these are pure. A register
    // word's too (`layout::regcode`), for its compiler (`native-x64-regs.fx`).
    "%tword-fields", 1, Some(1), simple!(|rt, a| {
        if !is_tword(rt, a[0]) { return rt.type_error("a cellular word", a[0]); }
        Ok(Value::fixnum(rt.heap.bloblet_head(a[0]).fields as i64))
    });
    "%tword-fixnum?", 2, Some(2), simple!(|rt, a| {
        if !is_tword(rt, a[0]) { return rt.type_error("a cellular word", a[0]); }
        let k = int(rt, a[1])?;
        let fields = rt.heap.bloblet_head(a[0]).fields as i64;
        Ok(Value::boolean((1..=fields).contains(&k) && rt.heap.bloblet_slot(a[0], k as usize).is_fixnum())) // fields: the program's field number
    });
    "%tword-int", 2, Some(2), simple!(|rt, a| {
        if !is_tword(rt, a[0]) { return rt.type_error("a cellular word", a[0]); }
        let k = int(rt, a[1])?;
        let fields = rt.heap.bloblet_head(a[0]).fields as i64;
        let v = if (1..=fields).contains(&k) { rt.heap.bloblet_slot(a[0], k as usize) } else { Value::fixnum(0) }; // fields: the program's field number
        Ok(if v.is_fixnum() { v } else { Value::fixnum(0) })
    });
    // Field k's bits, as an unsigned 64-bit integer (0 past the fields):
    // for an operand a compiler puts in an instruction as it is.
    "%tword-bits", 2, Some(2), simple!(|rt, a| {
        if !is_tword(rt, a[0]) { return rt.type_error("a cellular word", a[0]); }
        let k = int(rt, a[1])?;
        let fields = rt.heap.bloblet_head(a[0]).fields as i64;
        let bits = if (1..=fields).contains(&k) { rt.heap.bloblet_slot(a[0], k as usize).raw() } else { 0 }; // fields: the program's field number
        Ok(integer_value(rt, bits as i128))
    });
    "%string-hash", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        Ok(Value::fixnum((rt.heap.string_fnv(a[0]) >> 4) as i64))
    });
    // FX-26's immutable data: a bloblet of kind `sum` or `product` with these
    // fields, frozen, fields and suffix, as it is made.
    "%make-frozen", 1, None, simple!(|rt, a| {
        let kind = int(rt, a[0])?;
        if kind != SUM_KIND as i64 && kind != PRODUCT_KIND as i64 {
            return rt.fail("%make-frozen makes sums and products", &[a[0]]);
        }
        Ok(rt.heap.make_frozen(kind as u8, &a[1..]))
    });
    // ---- cellular words (`layout::cellular`) ----
    // A word of `cells` (a list), checked as every word is
    // (`Heap::make_cellular_word`); `#!default` in a cell is the word itself.
    "%make-word", 2, Some(2), simple!(|rt, a| {
        let Some(cells) = rt.heap.list_to_vec(a[1]) else { return rt.type_error("a list of cells", a[1]) };
        match rt.heap.make_cellular_word(a[0], &cells) {
            Ok(w) => Ok(w),
            Err(e) => rt.fail(&format!("not a word: {e}"), &[a[0]]),
        }
    });
    // ---- the collector, observed ----
    // How many collections there have been, and how many words they copied:
    // for tests and tools that want to see the collector at work.
    // Collections made, minor and major.
    "%gc-count", 0, Some(0), simple!(|rt, _a| Ok(Value::fixnum(rt.heap.collections() as i64)));
    "%gc-words-copied", 0, Some(0), simple!(|rt, _a| Ok(Value::fixnum(rt.heap.words_copied as i64)));
    // Collect at every nth safepoint as well as when one is due (a minor
    // collection, in a heap with a nursery); 0 for only when one is due.
    // For sweeping collections through a program to find rooting bugs.
    "%gc-every!", 1, Some(1), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if n < 0 { return rt.fail("%gc-every! takes a count, 0 or more", &[a[0]]); }
        rt.heap.gc_every = n as u64;
        Ok(Value::UNSPECIFIED)
    });
    // Larceny's SRO: a vector of every live object of a kind (a kind's name,
    // `pair`, or #f for any) reached by 1 to `limit` references (#f: any
    // number), traced from the heap's roots. An observer's tool: it sees
    // every region, so no language's standard environment has it.
    // Larceny's SRO: a vector of every live object of a kind (a kind's name,
    // `pair`, or #f for any) reached by 1 to `limit` references (#f: any
    // number), traced from the heap's roots and the engine's own stacks. An
    // observer's tool: it sees every region, so no language's standard
    // environment has it. The engine's, because only it has its stacks.
    "%sro", 2, Some(2), PrimKind::Engine(EngineOp::Sro);
    // The object that stands for the word being made in `%make-word`'s cells.
    "%default-object", 0, Some(0), simple!(|_rt, _a| Ok(Value::DEFAULT));
    // A primitive's number, for cellular code's `prim`, if it needs no
    // engine; -1 otherwise.
    "%runtime-primitive", 1, Some(1), simple!(|rt, a| {
        let name = get_string(rt, a[0])?;
        let n = PRIMITIVES.iter().position(|p| p.name == name && p.kind.function().is_some());
        Ok(Value::fixnum(n.map_or(-1, |n| n as i64)))
    });
    // How many arguments the runtime primitive named `a[0]` takes, if it is
    // one `%runtime-primitive` finds and takes a fixed number; else -1.
    "%runtime-primitive-arity", 1, Some(1), simple!(|rt, a| {
        let name = get_string(rt, a[0])?;
        let p = PRIMITIVES.iter().find(|p| p.name == name && p.kind.function().is_some());
        Ok(Value::fixnum(p.filter(|p| p.max == Some(p.min)).map_or(-1, |p| p.min as i64)))
    });
    // Run a word with the arguments in a list on its data stack; the value it
    // leaves on top.
    "%run-word", 2, Some(2), reenters!(|rt, a| { let run = rt.run_word; run_word_by(rt, a, run) });
    // `%run-word` on the machine for the front end (`front_end_run_word`).
    "%run-front-end", 2, Some(2), reenters!(|rt, a| run_front_end(rt, a));

    "%bloblet?", 1, Some(1), simple!(|_rt, a| Ok(Value::boolean(a[0].is_bloblet())));
    "%bloblet-kind", 1, Some(1), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        Ok(Value::fixnum(rt.heap.bloblet_kind(b) as i64))
    });
    "%bloblet-fields", 1, Some(1), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        Ok(Value::fixnum(rt.heap.bloblet_head(b).fields as i64))
    });
    "%bloblet-bytes", 1, Some(1), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        Ok(Value::fixnum(rt.heap.bloblet_head(b).bytes as i64))
    });
    "%bloblet-ref", 2, Some(2), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        let k = int(rt, a[1])?;
        match usize::try_from(k).ok().map(|k| rt.heap.bloblet_field(b, k)) { // fields: the program's field number
            Some(Ok(v)) => Ok(v),
            Some(Err(e)) => rt.fail(&format!("bloblet field: {e}"), &[a[0], a[1]]),
            None => rt.fail("bloblet field: no such field", &[a[0], a[1]]),
        }
    });
    "%bloblet-set!", 3, Some(3), simple!(|rt, a| {
        let b = plain_bloblet(rt, a[0])?;
        let k = int(rt, a[1])?;
        match usize::try_from(k).ok().map(|k| rt.heap.set_bloblet_field(b, k, a[2])) { // fields: the program's field number
            Some(Ok(())) => Ok(Value::UNSPECIFIED),
            Some(Err(e)) => rt.fail(&format!("bloblet field: {e}"), &[a[0], a[1]]),
            None => rt.fail("bloblet field: no such field", &[a[0], a[1]]),
        }
    });
    "%bloblet-byte", 2, Some(2), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        let i = int(rt, a[1])?;
        match usize::try_from(i).ok().map(|i| rt.heap.bloblet_byte(b, i)) {
            Some(Ok(x)) => Ok(Value::fixnum(x as i64)),
            _ => rt.fail("bloblet byte: out of range", &[a[0], a[1]]),
        }
    });
    "%bloblet-set-byte!", 3, Some(3), simple!(|rt, a| {
        let b = plain_bloblet(rt, a[0])?;
        let i = int(rt, a[1])?;
        let x = int(rt, a[2])?;
        let Ok(x) = u8::try_from(x) else { return rt.fail("bloblet byte: not a byte", &[a[2]]) };
        match usize::try_from(i).ok().map(|i| rt.heap.set_bloblet_byte(b, i, x)) {
            Some(Ok(())) => Ok(Value::UNSPECIFIED),
            Some(Err(e)) => rt.fail(&format!("bloblet byte: {e}"), &[a[0], a[1]]),
            None => rt.fail("bloblet byte: out of range", &[a[0], a[1]]),
        }
    });
    "%bloblet-freeze!", 3, Some(3), simple!(|rt, a| {
        let b = plain_bloblet(rt, a[0])?;
        rt.heap.freeze_bloblet(b, a[1].is_true(), a[2].is_true());
        Ok(Value::UNSPECIFIED)
    });
    "%bloblet-frozen?", 1, Some(1), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        let h = rt.heap.bloblet_head(b);
        Ok(rt.heap.cons(Value::boolean(h.fields_frozen), Value::boolean(h.suffix_frozen)))
    });

    // Suffix refs (`docs/object-model.md`, tag `010`): a pointer to a byte
    // of a bloblet's suffix, made checked, read and written by width.
    "%suffix-ref", 2, Some(2), simple!(|rt, a| {
        let b = bloblet(rt, a[0])?;
        let i = int(rt, a[1])?;
        match usize::try_from(i).ok().map(|i| rt.heap.suffix_ref(b, i)) {
            Some(Ok(r)) => Ok(r),
            Some(Err(e)) => rt.fail(&format!("suffix ref: {e}"), &[a[0], a[1]]),
            None => rt.fail("suffix ref: a negative offset", &[a[0], a[1]]),
        }
    });
    // A new blobref (`TODO.md` §77): ref `a[0]` back where `a[1]` bytes lie
    // in its owner's suffix from it, so that what its type says of the flat
    // it points to (an array's length) holds of the suffix.
    "%fx26-suffix-fits", 2, Some(2), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        let size = int(rt, a[1])?;
        if (rt.heap.suffix_ref_room(r) as i64) < size {
            return rt.fail(&format!("suffix ref: a flat of {size} bytes at byte {} runs past the end of the suffix", r.offset()), &[a[0], a[1]]);
        }
        Ok(a[0])
    });
    "%suffix-ref?", 1, Some(1), simple!(|_rt, a| Ok(Value::boolean(a[0].is_suffix_ref())));
    "%suffix-ref+", 2, Some(2), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        let d = int(rt, a[1])?;
        if (r.offset() as i64) + d < 0 {
            return rt.fail("suffix ref: before the start of the suffix", &[a[0], a[1]]);
        }
        match rt.heap.suffix_ref_add(r, d) {
            Ok(r) => Ok(r),
            Err(e) => rt.fail(&format!("suffix ref: {e}"), &[a[0], a[1]]),
        }
    });
    "%suffix-ref-owner", 1, Some(1), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        Ok(rt.heap.suffix_ref_owner(r))
    });
    "%suffix-ref-offset", 1, Some(1), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        Ok(Value::fixnum(r.offset() as i64))
    });
    "%suffix-ref-u8", 1, Some(1), simple!(|rt, a| {
        let bits = suffix_read(rt, a[0], 1)?;
        Ok(Value::fixnum(bits as i64))
    });
    "%suffix-ref-u32", 1, Some(1), simple!(|rt, a| {
        let bits = suffix_read(rt, a[0], 4)?;
        Ok(Value::fixnum(bits as i64))
    });
    "%suffix-ref-u64", 1, Some(1), simple!(|rt, a| {
        let bits = suffix_read(rt, a[0], 8)?;
        Ok(exact_out(rt, bits as i128))
    });
    "%suffix-ref-f64", 1, Some(1), simple!(|rt, a| {
        let bits = suffix_read(rt, a[0], 8)?;
        Ok(rt.heap.make_flonum(f64::from_bits(bits)))
    });
    // FX-26's `blobref-length`: a flat array's length, `code` as
    // `blobref-index`'s (`TODO.md` §77).
    "%fx26-suffix-ref-length", 2, Some(2), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        let code = int(rt, a[1])?;
        Ok(Value::fixnum(flat_index_bound(rt, r, code).0))
    });
    // FX-26's `blobref-get` and `blobref-set!`: a scalar of layout `code`
    // (`fixpt_heap::layout::FLAT_*`), as a flat array's element is.
    "%fx26-suffix-ref-get", 2, Some(2), simple!(|rt, a| {
        let code = int(rt, a[1])?;
        let bits = suffix_read(rt, a[0], fixpt_heap::layout::flat_size(code))?;
        Ok(flat_value(rt, code, bits))
    });
    // FX-26's `blobref-index`: element `i` of a flat array of `n`, each
    // `size` bytes, `code` being their operand (`layout::array_operand`).
    "%fx26-suffix-ref-index", 3, Some(3), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        let (i, code) = (int(rt, a[1])?, int(rt, a[2])?);
        let (n, size) = flat_index_bound(rt, r, code);
        if !(0..n).contains(&i) {
            return rt.fail("blobref-index: out of range", &[a[0], a[1]]);
        }
        match rt.heap.suffix_ref_add(r, i * size) {
            Ok(r) => Ok(r),
            Err(e) => rt.fail(&format!("suffix ref: {e}"), &[a[0], a[1]]),
        }
    });
    // The same, its operands in register code's `prim3imm` order: the ref,
    // the constant `code`, the index.
    "%fx26-blobref-index", 3, Some(3), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        let (code, i) = (int(rt, a[1])?, int(rt, a[2])?);
        let (n, size) = flat_index_bound(rt, r, code);
        if !(0..n).contains(&i) {
            return rt.fail("blobref-index: out of range", &[a[0], a[2]]);
        }
        match rt.heap.suffix_ref_add(r, i * size) {
            Ok(r) => Ok(r),
            Err(e) => rt.fail(&format!("suffix ref: {e}"), &[a[0], a[2]]),
        }
    });
    "%fx26-suffix-ref-set!", 3, Some(3), simple!(|rt, a| {
        let code = int(rt, a[1])?;
        let bits = flat_bits_of(rt, code, a[2])?;
        suffix_write(rt, a[0], fixpt_heap::layout::flat_size(code), bits)?;
        Ok(Value::UNIT)
    });
    // FX-26's flat sums (`TODO.md` §77), by their layout's code, `w + 8 *
    // numeric + 256 * p`: a tag of `w` bytes at the ref, the variant at
    // `p`. The tag as a label: a number as it is, or else the owner's
    // field it indexes, which holds the label.
    "%fx26-flat-tag", 2, Some(2), simple!(|rt, a| {
        let code = int(rt, a[1])?;
        let bits = suffix_read(rt, a[0], (code & 7) as usize)?;
        if code & 8 != 0 {
            return Ok(Value::fixnum(bits as i64));
        }
        let o = rt.heap.suffix_ref_owner(a[0]);
        match rt.heap.bloblet_value_checked(o, bits as usize) {
            Some(l) => Ok(l),
            None => rt.fail("flat sum: its tag names no field of its owner", &[a[0]]),
        }
    });
    // `blobref-variant!`: the tag made label `a[2]`'s, a number as it is, or
    // else the index of the first of the owner's fields holding it; then a
    // ref to the variant.
    "%fx26-flat-variant!", 3, Some(3), simple!(|rt, a| {
        let r = suffix_ref(rt, a[0])?;
        let code = int(rt, a[1])?;
        let w = (code & 7) as usize;
        let tag = if code & 8 != 0 {
            int(rt, a[2])? as u64
        } else {
            let o = rt.heap.suffix_ref_owner(r);
            let mut i = 0;
            loop {
                match rt.heap.bloblet_value_checked(o, i) {
                    Some(l) if l == a[2] => break i as u64,
                    Some(_) => i += 1,
                    None => return rt.fail("blobref-variant!: no field of the owner holds the label", &[a[0], a[2]]),
                }
            }
        };
        if tag >> (8 * w) != 0 {
            return rt.fail("blobref-variant!: the tag does not fit its key", &[a[0], a[2]]);
        }
        suffix_write(rt, r, w, tag)?;
        match rt.heap.suffix_ref_add(r, code >> 8) {
            Ok(r) => Ok(r),
            Err(e) => rt.fail(&format!("suffix ref: {e}"), &[a[0]]),
        }
    });
    "%fx26-flat-no-arm", 1, Some(1), simple!(|rt, a| rt.fail("tagcase: no arm for this flat sum's tag", &[a[0]]));
    "%suffix-ref-u8-set!", 2, Some(2), simple!(|rt, a| {
        let x = int(rt, a[1])?;
        let Ok(b) = u8::try_from(x) else { return rt.fail("suffix ref: not a byte", &[a[1]]) };
        suffix_write(rt, a[0], 1, b as u64)
    });
    "%suffix-ref-u32-set!", 2, Some(2), simple!(|rt, a| {
        let bits = fixed_in(rt, a[1], Width::U32)? as u64;
        suffix_write(rt, a[0], 4, bits)
    });
    "%suffix-ref-u64-set!", 2, Some(2), simple!(|rt, a| {
        let bits = fixed_in(rt, a[1], Width::U64)? as u64;
        suffix_write(rt, a[0], 8, bits)
    });
    "%suffix-ref-f64-set!", 2, Some(2), simple!(|rt, a| {
        let bits = f64_in(rt, a[1])?.to_bits();
        suffix_write(rt, a[0], 8, bits)
    });

    "%make-box", 1, Some(1), simple!(|rt, a| {
        let b = rt.heap.alloc(ObjType::Box, 1, Value::UNSPECIFIED);
        rt.heap.obj_set(b, 0, a[0]);
        Ok(b)
    });
    "%box-ref", 1, Some(1), simple!(|rt, a| Ok(rt.heap.obj_ref(a[0], 0)));
    "%box-set!", 2, Some(2), simple!(|rt, a| {
        rt.heap.obj_set(a[0], 0, a[1]);
        Ok(Value::UNSPECIFIED)
    });

    // ---- continuation marks, prompts, composable continuations ----
    "%wcm",               3, Some(3), PrimKind::Engine(EngineOp::WithMark);
    "%wind",              2, Some(2), PrimKind::Engine(EngineOp::Wind);
    "%prompt",            3, Some(3), PrimKind::Engine(EngineOp::Prompt);
    "%current-marks",     1, Some(1), PrimKind::Engine(EngineOp::CurrentMarks);
    "%first-mark",        3, Some(3), PrimKind::Engine(EngineOp::FirstMark);
    "%current-winders",   0, Some(0), PrimKind::Engine(EngineOp::CurrentWinders);
    "%prompt-available?", 1, Some(1), PrimKind::Engine(EngineOp::PromptAvailable);
    "%abort",             3, Some(3), PrimKind::Engine(EngineOp::Abort);
    "%call/comp",         2, Some(2), PrimKind::Engine(EngineOp::CallComposable);
    "%throw",             2, Some(2), PrimKind::Engine(EngineOp::Throw);
    "%host",              1, None,    PrimKind::Engine(EngineOp::Host);
    // A captured continuation carries its marks, so reading them needs no
    // engine: the encoding is shared (`cmarks`).
    "%continuation?", 1, Some(1), simple!(|rt, a| {
        Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Continuation)))
    });
    "%continuation-marks", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Continuation) {
            return rt.type_error("a continuation", a[0]);
        }
        Ok(crate::cmarks::continuation_mark_list(&mut rt.heap, a[0], a[1]))
    });
    "%continuation-winders", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Continuation) {
            return rt.type_error("a continuation", a[0]);
        }
        Ok(crate::cmarks::continuation_winder_list(&mut rt.heap, a[0]))
    });
    "%composable?", 1, Some(1), simple!(|rt, a| {
        Ok(Value::boolean(rt.heap.is_a(a[0], ObjType::Continuation)
            && crate::cmarks::is_composable(&rt.heap, a[0])))
    });
    // The identity. A prompt is installed by calling `%prompt` in *argument*
    // position of this, which guarantees it a frame of its own: a prompt that
    // shared its caller's frame would be removed by that frame's tail calls.
    "%prompt-result", 1, Some(1), simple!(|rt, a| { let _ = &rt; Ok(a[0]) });

    // ---- the REPL's hole ----
    // What `,help` inside a form becomes. Evaluating it reports the context it
    // was reached in, with the values that were actually computed on the way.
    "%hole", 2, Some(2), PrimKind::Engine(EngineOp::Hole);

    // ---- regions (`letrena`): the heap's, by handle ----
    // A handle is a fixnum; anything else (`#f`, a `letreap`'s for now)
    // means the heap. Leaving a region gives back the body's value.
    "%region-enter", 0, Some(0), simple!(|rt, _a| Ok(Value::fixnum(rt.heap.region_enter() as i64)));
    "%reap-enter", 0, Some(0), simple!(|rt, _a| Ok(Value::fixnum(rt.heap.reap_enter() as i64)));
    "%region-exit", 2, Some(2), simple!(|rt, a| {
        if a[0].is_fixnum() {
            rt.heap.region_exit(a[0].as_fixnum() as usize);
        }
        Ok(a[1])
    });
    "%region-cons", 3, Some(3), simple!(|rt, a| {
        let h = region_handle(a[0]);
        Ok(rt.heap.in_region(h, |heap| heap.cons(a[1], a[2])))
    });
    // As `%make-box`, `%make-bloblet-filled 0 n fill`, `%fx26-make-icell`
    // and `%make-bloblet`, in a region.
    "%region-new", 2, Some(2), simple!(|rt, a| {
        let h = region_handle(a[0]);
        Ok(rt.heap.in_region(h, |heap| {
            let b = heap.alloc(ObjType::Box, 1, Value::UNSPECIFIED);
            heap.obj_set(b, 0, a[1]);
            b
        }))
    });
    "%region-make-array", 3, Some(3), simple!(|rt, a| {
        let h = region_handle(a[0]);
        let n = int(rt, a[1])?;
        if !(0..1 << 40).contains(&n) { return rt.fail("a bloblet's field count must be non-negative", &[a[1]]); }
        Ok(rt.heap.in_region(h, |heap| {
            let b = heap.make_bloblet(PLAIN_BLOBLET, n as usize, 0, true);
            for i in 0..n as usize {
                heap.set_bloblet_value(b, i, a[2]);
            }
            b
        }))
    });
    "%region-make-string", 3, Some(3), simple!(|rt, a| {
        let h = region_handle(a[0]);
        let n = int(rt, a[1])?;
        if !(0..1 << 40).contains(&n) { return rt.fail("string length must be non-negative", &[a[1]]); }
        let c = get_char(rt, a[2])? as u32;
        Ok(rt.heap.in_region(h, |heap| heap.string_with(n as usize, |_, _| c)))
    });
    // An I-cell may be sent to a process that outlives the place: so in
    // the heap, wherever it was asked for (`sched::make_icell`).
    "%region-make-icell", 1, Some(1), simple!(|rt, _a| Ok(crate::sched::make_icell(&mut rt.heap)));
    // The `closure` routine's closure, in a region: `h`, the free values in
    // order, then the word.
    "%region-closure", 2, None, simple!(|rt, a| Ok(region_closure(rt, a)));
    // The same in a program whose convention is native, as `nclosure` is
    // to `closure` (`TODO.md` §97): the closure, then an adapter over it
    // (`Heap::adapter`), in the same place, so that the two end together.
    // Natively, `%region-closure`: a native closure.
    "%region-nclosure", 2, None, simple!(|rt, a| {
        let h = region_handle(a[0]);
        let c = region_closure(rt, a);
        if rt.heap.adapter_code().is_none() {
            // The adapters' code, made once, by the first adapter.
            let Some(adapt) = rt.adapt else {
                return rt.fail("no closure in the native convention can be made here", &[c]);
            };
            if let Err(m) = adapt(rt, c, 0, crate::runtime::AdaptTo::Native) {
                return rt.fail(&m, &[c]);
            }
        }
        Ok(rt.heap.in_region(h, |heap| heap.adapter(c)).expect("the adapters' code"))
    });
    "%region-make-bloblet", 2, None, simple!(|rt, a| {
        let h = region_handle(a[0]);
        let bytes = int(rt, a[1])?;
        if !(0..=u32::MAX as i64).contains(&bytes) { return rt.fail("a bloblet's suffix is 0 to 4 GiB", &[a[1]]); }
        Ok(rt.heap.in_region(h, |heap| {
            let b = heap.make_bloblet(PLAIN_BLOBLET, a.len() - 2, bytes as usize, true);
            for (i, v) in a[2..].iter().enumerate() {
                heap.set_bloblet_value(b, i, *v);
            }
            b
        }))
    });
    // The hash `Heap::intern` kept with the symbol, of its name.
    "%symbol-hash", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Symbol) { return rt.type_error("a symbol", a[0]); }
        Ok(rt.heap.obj_ref(a[0], 1))
    });
    // Register code (PLAN.md 13h′) for cellular word `a[0]`, from its cells:
    // made, checked, and set as the word's twin, as the Rust compiler does;
    // with `a[2]`, where its expressions start, each cell and place in turn
    // (`Heap::register_places`).
    "%set-register-twin", 2, Some(3), simple!(|rt, a| {
        let Some(cells) = rt.heap.list_to_vec(a[1]) else { return rt.type_error("a list of cells", a[1]) };
        let flat = match a.get(2) {
            Some(&p) => match rt.heap.list_to_vec(p) {
                Some(v) if v.iter().all(|x| x.is_fixnum()) && v.len() % 2 == 0 => v,
                _ => return rt.type_error("a list of cells and places", p),
            },
            None => Vec::new(),
        };
        let places: Vec<(usize, i64)> = flat.chunks(2).map(|c| (c[0].as_fixnum() as usize, c[1].as_fixnum())).collect();
        let name = rt.heap.bloblet_slot(a[0], fixpt_heap::layout::cellular::WORD_NAME);
        match rt.heap.make_register_word(name, a[0], &cells, &places) {
            Ok(rw) => {
                rt.heap.set_bloblet_slot(a[0], fixpt_heap::layout::cellular::WORD_TWIN, rw);
                Ok(rw)
            }
            Err(e) => rt.fail(&format!("not register code: {e}"), &[a[0]]),
        }
    });    // Its argument: FX-26's `stay-cellular`, which the native convention's
    // compiler declines by design (`fixpt_native::direct`), so that a
    // procedure calling it runs as cellular code, whatever that compiler
    // learns to do: a test's way to have some.
    "%stay-cellular", 1, Some(1), simple!(|_rt, a| Ok(a[0]));
    // FX-26's `assert` and `assume` (`docs/research/specs-and-counterexamples.md`
    // §4): `#u` where their argument is true, and otherwise a failure each
    // its own, so that a harness's runner can tell an assertion that does
    // not hold from an input that a harness does not take.
    "%fx26-assert", 1, Some(1), simple!(|rt, a| if a[0].is_false() { rt.fail("assertion failed", &[]) } else { Ok(Value::UNIT) });
    "%fx26-assume", 1, Some(1), simple!(|rt, a| if a[0].is_false() { rt.fail("assumption not met", &[]) } else { Ok(Value::UNIT) });
    // Syscalls (`docs/research/syscalls.md`): a required one's check as its
    // declaration runs; whether one is there; a call of one. Each given its
    // label for messages, its host name and its type in canonical form.
    "%fx26-syscall-require", 3, Some(3), simple!(|rt, a| {
        let (label, host, canonical) = (get_string(rt, a[0])?, get_string(rt, a[1])?, get_string(rt, a[2])?);
        crate::syscall::require(rt, &label, &host, &canonical)
    });
    "%fx26-syscall-available?", 2, Some(2), simple!(|rt, a| {
        let (host, canonical) = (get_string(rt, a[0])?, get_string(rt, a[1])?);
        Ok(Value::boolean(crate::syscall::available(&host, &canonical)))
    });
    "%fx26-syscall", 3, Some(3 + crate::syscall::MAX_ARGS), simple!(|rt, a| {
        let (label, host, canonical) = (get_string(rt, a[0])?, get_string(rt, a[1])?, get_string(rt, a[2])?);
        let args = a[3..].to_vec();
        crate::syscall::call(rt, &label, &host, &canonical, &args)
    });
    // FX-26's `type-at` (Heist's, `FIXPT-CHANGES.md` F3): program text
    // `a[0]` checked, and the innermost expression at character `a[1]`:
    // "START END TYPE", or "error START END MESSAGE", in characters. The
    // checker is above this crate; the session installs it (`type_at`).
    "%fx26-type-at", 2, Some(2), simple!(|rt, a| {
        let text = get_string(rt, a[0])?;
        let pos = int(rt, a[1])?;
        let out = match rt.type_at {
            Some(f) => f(&text, pos),
            None => "error 0 0 no checker here".to_string(),
        };
        Ok(rt.heap.make_string(&out))
    });
    // Programs run beside this one (Heist's, `FIXPT-CHANGES.md` F4): one
    // started, by a list of its name and arguments and a directory; what it
    // wrote since last asked, never waiting; whether it runs; its input
    // written, and closed; a signal sent to its group.
    "%fx26-process-start", 2, Some(2), simple!(|rt, a| {
        let mut argv = Vec::new();
        let mut x = a[0];
        while x.is_pair() {
            let s = rt.heap.car(x);
            argv.push(get_string(rt, s)?);
            x = rt.heap.cdr(x);
        }
        let dir = get_string(rt, a[1])?;
        Ok(match rt.world.process_start(&argv, &dir) {
            Ok(p) => fx26_sum(rt, "started", Value::fixnum(p)),
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    "%fx26-process-output", 1, Some(1), simple!(|rt, a| {
        let p = int(rt, a[0])?;
        let s = rt.world.process_output(p);
        Ok(rt.heap.make_string(&s))
    });
    "%fx26-process-status", 1, Some(1), simple!(|rt, a| {
        use crate::world::ProcessStatus as S;
        let p = int(rt, a[0])?;
        Ok(match rt.world.process_status(p) {
            S::Running => fx26_sum(rt, "running", Value::UNIT),
            S::Exited(c) => fx26_sum(rt, "exited", Value::fixnum(c as i64)),
            S::Signalled(c) => fx26_sum(rt, "signalled", Value::fixnum(c as i64)),
            S::Unknown => fx26_sum(rt, "unknown", Value::UNIT),
        })
    });
    "%fx26-process-write", 2, Some(2), simple!(|rt, a| {
        let p = int(rt, a[0])?;
        let s = get_string(rt, a[1])?;
        let r = rt.world.process_write(p, s.as_bytes());
        Ok(fx26_io_result(rt, r))
    });
    "%fx26-process-close-input", 1, Some(1), simple!(|rt, a| {
        let p = int(rt, a[0])?;
        rt.world.process_close_input(p);
        Ok(Value::UNIT)
    });
    "%fx26-process-signal", 2, Some(2), simple!(|rt, a| {
        let p = int(rt, a[0])?;
        let sig = int(rt, a[1])?;
        rt.world.process_signal(p, sig as i32);
        Ok(Value::UNIT)
    });
    // FX-26's keywords (`#:name`, `Heap::make_keyword`): the keyword of a
    // symbol's name, interned; a keyword's name; whether a value is one.
    "%fx26-symbol->keyword", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Symbol) { return rt.type_error("a symbol", a[0]); }
        Ok(rt.heap.make_keyword(a[0]))
    });
    "%fx26-keyword->symbol", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_keyword(a[0]) { return rt.type_error("a keyword", a[0]); }
        Ok(rt.heap.keyword_symbol(a[0]))
    });
    "%fx26-keyword?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_keyword(a[0]))));
    // FX-26's `gensym` (`TODO.md` §292): a symbol equal to itself alone,
    // named `prefix` then the seed's name when first asked (`Heap::make_gensym`).
    "%fx26-gensym", 2, Some(2), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        if !rt.heap.is_a(a[1], ObjType::Symbol) { return rt.type_error("a symbol", a[1]); }
        // Its prefix held as a program's name is (`string->symbol`,
        // `TODO.md` §366).
        let prefix = get_string(rt, a[0])?;
        if prefix.starts_with([fixpt_read::INTERNAL, fixpt_read::ESCAPE]) {
            return Ok(rt.heap.make_gensym(&fixpt_read::ordinary_text(&prefix), a[1]));
        }
        Ok(rt.heap.make_gensym_of_string(a[0], a[1]))
    });
    // Files (Heist's, `FIXPT-CHANGES.md` F5), as SRFI 170 names them: what
    // a path is (a link not followed), and a link's target. A path as the
    // working directory resolves it; a failure an `io-error`. Changing
    // files is a program's to do (`rm`, `mv`, `cp`, `mkdir`), which a
    // `pselect` arm for a process waits for (F6).
    "%fx26-file-info", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        Ok(match crate::world::file_info(&path) {
            Ok(i) => {
                let kind = fx26_sum(rt, i.kind, Value::UNIT);
                let info = rt.heap.make_frozen(
                    PRODUCT_KIND,
                    &[kind, Value::fixnum(i.size), Value::fixnum(i.modified), Value::fixnum(i.mode)],
                );
                fx26_sum(rt, "info", info)
            }
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    "%fx26-read-symlink", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        Ok(match crate::world::read_symlink(&path) {
            Ok(t) => {
                let t = rt.heap.make_string(&t);
                fx26_sum(rt, "target", t)
            }
            Err(e) => fx26_io_result(rt, Err(e)),
        })
    });
    // A variable of the process's environment: its value, `unset`, or
    // `not-text` where it is no UTF-8. A name that cannot be one (empty,
    // or with `=` or NUL in it) is never set.
    "%fx26-get-environment-variable", 1, Some(1), simple!(|rt, a| {
        let name = get_string(rt, a[0])?;
        let value = if name.is_empty() || name.contains(['=', '\0']) { None } else { std::env::var_os(&name) };
        Ok(match value {
            None => fx26_sum(rt, "unset", Value::UNIT),
            Some(v) => match v.into_string() {
                Ok(s) => {
                    let s = rt.heap.make_string(&s);
                    fx26_sum(rt, "value", s)
                }
                Err(_) => fx26_sum(rt, "not-text", Value::UNIT),
            },
        })
    });
    // The first process with news (Heist's F6): output to take, or an
    // end the program has not seen; -1 if none. In an arm `((process-news) p …)`.
    "%fx26-process-news", 0, Some(0), simple!(|rt, _a| Ok(Value::fixnum(rt.world.process_news())));
    // How a process ended (Heist's F6), waiting until it has, as `read-byte`
    // waits: in a `pselect`'s arm `((process-exit p) how …)`, at once.
    "%fx26-process-exit", 1, Some(1), simple!(|rt, a| {
        use crate::world::ProcessStatus as S;
        let p = int(rt, a[0])?;
        Ok(match rt.world.process_exit(p) {
            S::Exited(c) => fx26_sum(rt, "exited", Value::fixnum(c as i64)),
            S::Signalled(c) => fx26_sum(rt, "signalled", Value::fixnum(c as i64)),
            S::Running | S::Unknown => fx26_sum(rt, "unknown", Value::UNIT),
        })
    });
    // `stage` (`docs/research/eval.md`): module `a[0]`, and what the
    // compilers made of the form's text, `a[1]`, a product of the module's
    // type, the effect and the type it is checked at, and the text. A
    // `(sumof (ok (subr E () R)) (failed stage-failure))`; `a[2]`, the
    // evidence of the variables those name (`docs/research/eval.md`,
    // "Evidence"), a product, in the order the text names them. The checker is
    // above this crate; the session installs it (`stage`). Where none is,
    // or the text came as it was written (a machine that does not compile
    // with the compilers written in FX-26), a refusal.
    "%fx26-stage", 3, Some(3), reenters!(|rt, a| {
        let made = match rt.stage {
            Some(stage) => stage(rt, a[0], a[1], a[2]),
            None => Err("this machine cannot stage code".to_string()),
        };
        Ok(match made {
            Ok(v) => v,
            Err(why) => stage_refused(rt, &why),
        })
    });
    // `stage` lowered (`rs-scheme-vm`): what the lowering made of the
    // form's code, checked and lowered again by the checker written in
    // Rust (the session installs it, `stage_lower`): a list of the datum
    // that makes the procedure of the module, which the runtime's
    // `%fx26-stage-lowered` gives `eval`; or the sum `(failed why)`.
    "%fx26-stage-lower", 2, Some(2), reenters!(|rt, a| {
        let made = match rt.stage_lower {
            Some(lower) => lower(rt, a[0], a[1]),
            None => Err("this machine cannot stage code".to_string()),
        };
        Ok(match made {
            Ok(v) => v,
            Err(why) => stage_refused(rt, &why),
        })
    });
    // `stage` on the evaluator written in FX-26 (`fx-ast-eval`): the code,
    // as text, wrapped, with the type it is checked as and the files it
    // loads (the session installs it, `stage_wrap`), for the evaluator's
    // own front end to check and the evaluator to run; or `(sum failed why)`.
    // Sessions (`docs/research/eval.md`, "Sessions"): one made, of module
    // `a[0]`, a vector of it, the number of its state, kept by the checker's
    // side (`fixpt-fx26`'s `sessions.rs`), none yet, and that side's own
    // front end, none yet, and its texts, none yet. The rest
    // ask that side (`sessions`), by name: a form checked in one, an
    // expression or a definition; whether a pending one redefines, readied
    // given the decision, recorded; and, lowered (`rs-scheme-vm`), the
    // Scheme each makes, for `eval`.
    // And its directory, none yet (the staging directory, `stage_dir`); the
    // keys of the files whose modules it has made, none yet; and its
    // number among the sessions made, which its files' keys are marked by
    // (`fixpt-fx26`'s `sessions26.rs`).
    "%fx26-make-session", 1, Some(1), simple!(|rt, a| {
        let n = SESSIONS_MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Ok(rt.heap.vector_from(&[a[0], Value::fixnum(-1), Value::FALSE, Value::FALSE, Value::FALSE, Value::NULL, Value::fixnum(n as i64), Value::NULL]))
    });
    "%fx26-session-check", 3, Some(3), reenters!(|rt, a| session_op(rt, "check", a));
    "%fx26-session-redefines", 2, Some(2), reenters!(|rt, a| session_op(rt, "redefines", a));
    "%fx26-session-ready", 3, Some(3), reenters!(|rt, a| session_op(rt, "ready", a));
    "%fx26-session-committed!", 2, Some(2), reenters!(|rt, a| session_op(rt, "committed", a));
    "%fx26-session-lower", 3, Some(3), reenters!(|rt, a| session_op(rt, "lower", a));
    "%fx26-session-commit-lower", 3, Some(3), reenters!(|rt, a| session_op(rt, "commit-lower", a));
    // The evaluator's `stage` (`fx-ast-eval`): its code as text, the names of
    // the variables its type names, what it is checked as, as a rep (or
    // `#f`), and the evidence's reps' binary forms.
    "%fx26-stage-wrap", 4, Some(4), reenters!(|rt, a| {
        let text = get_string(rt, a[0])?;
        let given = crate::evidence::Given::of_bytes(rt, a[1], a[3]);
        let rep = fixpt_reps::heap::from_heap(&rt.heap, a[2], true).ok();
        Ok(match rt.stage_wrap {
            Some(wrap) => wrap(rt, &text, &given, rep),
            None => stage_refused(rt, "this machine cannot stage code"),
        })
    });
    // Evaluated (`fx-ast-eval`), each step's forms as text, for the
    // evaluator to run: a form checked, given the code as text, the names
    // of the variables its type names, what it is checked as, as a rep, and
    // the evidence's reps; and readied, given the decision's tag as text.
    "%fx26-session-eval-check", 5, Some(5), reenters!(|rt, a| session_op(rt, "eval-check", a));
    "%fx26-session-eval-ready", 3, Some(3), reenters!(|rt, a| session_op(rt, "eval-ready", a));
    // Evidence (`docs/research/eval.md`, "Evidence"): what a `reify-…`
    // makes of the product the compilers make of its operand
    // (`evidence::reified`).
    "%fx26-reify-effect", 1, Some(1), simple!(|rt, a| Ok(crate::evidence::reified(rt, a[0])));
    "%fx26-reify-region", 1, Some(1), simple!(|rt, a| Ok(crate::evidence::reified(rt, a[0])));
    "%fx26-reify-type", 1, Some(1), simple!(|rt, a| Ok(crate::evidence::reified(rt, a[0])));
    // The evaluator's: its rep, filled by the evidence's reps (`given` its
    // binary forms), in its binary form; empty if none
    // (`evidence::reified_rep`).
    "%fx26-reify-rep", 4, Some(4), simple!(|rt, a| Ok(crate::evidence::reified_rep(rt, a[0], a[1], a[2], a[3])));
    // A bound made of exact evidence (`effect-bound`, `type-bound`): the
    // same text.
    "%fx26-evidence-bound", 1, Some(1), simple!(|_rt, a| Ok(a[0]));
    // The heap dumped to file `a[0]` (`TODO.md` §189): the program as it
    // now is, which a resumed run (`fixpt resume`) starts by calling `a[1]`,
    // a procedure of no arguments. Where the session installed no way to,
    // a failure.
    // A type as a rep (`docs/research/heap-types.md`, step 2), from the
    // nodes the checker written in FX-26 made of it (`check-reps.fx`): a
    // list of nodes, each its slot, its head, whether it is a set, its
    // binders' names and its operands; the holes' names; the root's slot.
    // Made canonical (`fixpt_reps::Builder`); its binary form.
    "%fx26-rep-of-nodes", 3, Some(3), simple!(|rt, a| {
        let rep = match rep_of_nodes(rt, a[0], a[1], a[2]) {
            Ok(r) => r,
            Err(why) => return rt.fail(&format!("rep-of-nodes: {why}"), &[]),
        };
        Ok(rt.heap.make_bytevector(&fixpt_reps::binary::encode(&rep)))
    });
    // A rep's nodes, for the checker written in FX-26 to import
    // (`check-reps.fx`): its binary form `a[0]`, and the names of that
    // checker's generative types, in its table's order, `a[1]`, by which
    // each constant is found; as `%fx26-rep-of-nodes` takes them, each
    // node's slot its place, the root 0, and the holes' names.
    "%fx26-rep-nodes", 2, Some(2), simple!(|rt, a| {
        let n = bytevector_in(rt, a[0])?;
        let bytes: Vec<u8> = (0..n).map(|i| rt.heap.bytevector_ref(a[0], i)).collect();
        let validate = fixpt_reps::heap::validate_all();
        let rep = match fixpt_reps::binary::decode(&bytes, validate) {
            Ok(r) => r,
            Err(why) => return rt.fail(&format!("rep-nodes: {why}"), &[]),
        };
        let gens: Vec<String> = rt.heap.list_to_vec(a[1]).unwrap_or_default().into_iter().map(|g| rt.heap.string_to_rust(g)).collect();
        Ok(rep_nodes(rt, &rep, &gens))
    });
    "%fx26-dump-heap", 2, Some(2), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        let r = match rt.dump_heap {
            Some(dump) => dump(rt, &path, a[1]).map_err(std::io::Error::other),
            None => Err(std::io::Error::other("this machine cannot dump its heap")),
        };
        Ok(fx26_io_result(rt, r))
    });
    // A rep in its binary form `a[0]` (`%fx26-rep-of-nodes`'s) as the heap
    // holds it (`fixpt_reps::heap`), for compiled code to hold as a
    // constant: what a `stage` is checked as (`docs/research/heap-types.md`,
    // step 3).
    "%fx26-rep-cell", 1, Some(1), simple!(|rt, a| {
        let n = bytevector_in(rt, a[0])?;
        let bytes: Vec<u8> = (0..n).map(|i| rt.heap.bytevector_ref(a[0], i)).collect();
        match fixpt_reps::binary::decode(&bytes, fixpt_reps::heap::validate_all()) {
            Ok(rep) => Ok(fixpt_reps::heap::to_heap(&mut rt.heap, &rep)),
            Err(why) => rt.fail(&format!("rep-cell: {why}"), &[]),
        }
    });
    // The same, from the binary form in hex, `a[0]`: as code the lowering
    // makes holds a rep (`lower.rs`'s `staged_rep`).
    "%fx26-rep-of-hex", 1, Some(1), simple!(|rt, a| {
        let hex = get_string(rt, a[0])?;
        let bytes: Option<Vec<u8>> = (0..hex.len() / 2).map(|i| hex.get(2 * i..2 * i + 2).and_then(|h| u8::from_str_radix(h, 16).ok())).collect();
        match bytes.ok_or("not hex".to_string()).and_then(|b| fixpt_reps::binary::decode(&b, fixpt_reps::heap::validate_all())) {
            Ok(rep) => Ok(fixpt_reps::heap::to_heap(&mut rt.heap, &rep)),
            Err(why) => rt.fail(&format!("rep-of-hex: {why}"), &[]),
        }
    });
    // A procedural macro's transformer run, for the expander written in
    // FX-26 (`§macros:expand-procedural`; `TODO.md` §228): the program,
    // FX-26 text; its answer, `=` and the last form's value as `write`
    // prints it, or `!` and why not. Run by the transformers' own session,
    // the one the Rust front end's expander runs them in, so both expand
    // alike (`crate::syscall::PROCEDURAL`).
    "%fx26-expand-procedural", 1, Some(1), simple!(|rt, a| {
        let code = get_string(rt, a[0])?;
        let answer = match crate::syscall::PROCEDURAL.get() {
            Some(run) => match run(&code) {
                Ok(v) => format!("={v}"),
                Err(e) => format!("!{e}"),
            },
            None => "!no transformer runs here".to_string(),
        };
        Ok(rt.heap.make_string(&answer))
    });
    // A provenance's id (`fixpt_heap::provenance`): chain `a[0]`, places
    // innermost first, kept in the heap for the readers of places, its id
    // given, the same one the Rust compiler gives the same chain
    // (`docs/research/macro-provenance.md`).
    "%provenance-id", 1, Some(1), simple!(|rt, a| {
        let chain = match rt.heap.list_to_vec(a[0]) {
            Some(v) if !v.is_empty() && v.iter().all(|x| x.is_fixnum()) => v.iter().map(|x| x.as_fixnum()).collect::<Vec<i64>>(),
            _ => return rt.type_error("a list of places", a[0]),
        };
        Ok(Value::fixnum(rt.heap.provenance.id(&chain)))
    });
    // `%gc-every!`'s fellows (`Heap::gc_every`): a major collection at every
    // nth safepoint, and a code collection; 0 for none. (Last in the table,
    // so that no primitive before them is numbered anew.)
    "%gc-major-every!", 1, Some(1), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if n < 0 { return rt.fail("%gc-major-every! takes a count, 0 or more", &[a[0]]); }
        rt.heap.gc_major_every = n as u64;
        Ok(Value::UNSPECIFIED)
    });
    "%gc-code-every!", 1, Some(1), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if n < 0 { return rt.fail("%gc-code-every! takes a count, 0 or more", &[a[0]]); }
        rt.heap.gc_code_every = n as u64;
        Ok(Value::UNSPECIFIED)
    });
    // A limit of macro expansion, for the expander written in FX-26
    // (`§macros:limit`; `crate::syscall::macro_limit`, which the Rust
    // expander reads too): `=` and the number, or `!` and why the value
    // set is none.
    "%fx26-macro-limit", 1, Some(1), simple!(|rt, a| {
        let name = get_string(rt, a[0])?;
        let answer = match crate::syscall::macro_limit(&name) {
            Ok(n) => format!("={n}"),
            Err(why) => format!("!{why}"),
        };
        Ok(rt.heap.make_string(&answer))
    });
    // A procedural macro's transformer called, for the expander written in
    // FX-26 (`§macros:call-procedural`; `TODO.md` §278): its style, its
    // text, the use's datum, the expansion and the phase-1 forms in force
    // where it was defined; in the expansion's phase-1
    // namespace, which the Rust expander calls it in too, so both run the
    // one closure. `(sum ok datum)`, `(sum failed why)`, or `(sum apart #u)`
    // where there is none (`Runtime::procedural`).
    "%fx26-call-procedural", 5, Some(5), reenters!(|rt, a| {
        let made = match rt.procedural {
            Some(f) => f(rt, a),
            None => Ok(fx26_sum(rt, "apart", Value::UNIT)),
        };
        match made {
            Ok(v) => Ok(v),
            Err(why) => rt.fail(&format!("a transformer's call: {why}"), &[]),
        }
    });
    // `write-file`, nothing flushed to the disk before the rename (Kayak's,
    // 2026-11-18): atomic, not durable. Last, so that no primitive's number
    // moves.
    "%fx26-write-file-unflushed", 2, Some(2), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        bytes_view(rt, a[1])?;
        let bytes = rt.heap.bytes_of(a[1]);
        let r = crate::world::replace_file(&path, &bytes, crate::world::Flush::Unflushed);
        Ok(fx26_io_result(rt, r))
    });
    // UTF-8 text, `utf8` (`TODO.md` §306): indexed by byte offset, each
    // read where a character starts, checked in O(1). Last, so that no
    // primitive's number moves.
    "%fx26-utf8?", 1, Some(1), simple!(|rt, a| Ok(Value::boolean(rt.heap.is_utf8(a[0]))));
    "%fx26-utf8-length", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_utf8(a[0]) { return rt.type_error("a utf8", a[0]); }
        Ok(Value::fixnum(rt.heap.utf8_chars(a[0]) as i64))
    });
    "%fx26-utf8-byte-length", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_utf8(a[0]) { return rt.type_error("a utf8", a[0]); }
        Ok(Value::fixnum(rt.heap.utf8_len(a[0]) as i64))
    });
    "%fx26-utf8-ref", 2, Some(2), simple!(|rt, a| {
        let (c, _) = utf8_char(rt, a[0], a[1])?;
        Ok(Value::char(c))
    });
    "%fx26-utf8-next", 2, Some(2), simple!(|rt, a| {
        let (_, next) = utf8_char(rt, a[0], a[1])?;
        Ok(Value::fixnum(next as i64))
    });
    "%fx26-utf8-substring", 3, Some(3), simple!(|rt, a| {
        let end = utf8_offset(rt, a[0], a[2], true)?;
        let start = utf8_offset(rt, a[0], a[1], true)?;
        if start > end { return rt.fail("utf8-substring: the start is after the end", &[a[1], a[2]]); }
        Ok(rt.heap.utf8_substring(a[0], start, end).expect("between boundaries"))
    });
    "%fx26-utf8=?", 2, Some(2), simple!(|rt, a| {
        for v in [a[0], a[1]] {
            if !rt.heap.is_utf8(v) { return rt.type_error("a utf8", v); }
        }
        Ok(Value::boolean(rt.heap.utf8_eq(a[0], a[1])))
    });
    // Bytes as UTF-8 text, validated: `(sum text u)`, or `(sum bad k)`, the
    // offset the bytes are valid up to; and a `utf8`'s bytes, a copy.
    "%fx26-bytes->utf8", 1, Some(1), simple!(|rt, a| {
        bytes_view(rt, a[0])?;
        let bytes = rt.heap.bytes_of(a[0]);
        let (tag, v) = match std::str::from_utf8(&bytes) {
            Ok(text) => ("text", rt.heap.make_utf8(text)),
            Err(e) => ("bad", Value::fixnum(e.valid_up_to() as i64)),
        };
        Ok(fx26_sum(rt, tag, v))
    });
    "%fx26-utf8->bytes", 1, Some(1), simple!(|rt, a| {
        let s = get_utf8(rt, a[0])?;
        Ok(rt.heap.make_bytevector(s.as_bytes()))
    });
    // A slice of a `utf8` (`TODO.md` §310): a view of the piece between two
    // offsets, each a character's start or the end, nothing copied. Last,
    // so that no primitive's number moves.
    "%fx26-utf8-slice", 3, Some(3), simple!(|rt, a| {
        let end = utf8_offset(rt, a[0], a[2], true)?;
        let start = utf8_offset(rt, a[0], a[1], true)?;
        if start > end { return rt.fail("utf8-slice: the start is after the end", &[a[1], a[2]]); }
        Ok(rt.heap.utf8_slice(a[0], start, end).expect("between boundaries"))
    });
    // Views into bytes and into a string (`TODO.md` §310): a whole buffer
    // or a slice of one, read only; a slice of a piece, nothing copied; a
    // whole buffer copied of one. Last, so that no primitive's number
    // moves.
    "%fx26-bytes-length", 1, Some(1), simple!(|rt, a| {
        let (_, _, n) = bytes_view(rt, a[0])?;
        Ok(Value::fixnum(n as i64))
    });
    "%fx26-bytes-u8-ref", 2, Some(2), simple!(|rt, a| {
        let (owner, from, n) = bytes_view(rt, a[0])?;
        let i = index(rt, a[1], n, "bytes")?;
        Ok(Value::fixnum(rt.heap.bytevector_ref(owner, from + i) as i64))
    });
    "%fx26-bytes-slice", 3, Some(3), simple!(|rt, a| {
        let (_, _, n) = bytes_view(rt, a[0])?;
        let (start, end) = view_span(rt, n, a[1], a[2], "bytes")?;
        Ok(rt.heap.bytes_slice(a[0], start, end))
    });
    "%fx26-bytes=?", 2, Some(2), simple!(|rt, a| {
        bytes_view(rt, a[0])?;
        bytes_view(rt, a[1])?;
        Ok(Value::boolean(rt.heap.bytes_of(a[0]) == rt.heap.bytes_of(a[1])))
    });
    "%fx26-bytes->bytevector", 1, Some(1), simple!(|rt, a| {
        bytes_view(rt, a[0])?;
        let bytes = rt.heap.bytes_of(a[0]);
        Ok(rt.heap.make_bytevector(&bytes))
    });
    "%fx26-str-length", 1, Some(1), simple!(|rt, a| {
        let (_, _, n) = str_view(rt, a[0])?;
        Ok(Value::fixnum(n as i64))
    });
    "%fx26-str-ref", 2, Some(2), simple!(|rt, a| {
        let (owner, from, n) = str_view(rt, a[0])?;
        let i = index(rt, a[1], n, "str")?;
        Ok(Value::char(rt.heap.string_ref(owner, from + i)))
    });
    "%fx26-str-slice", 3, Some(3), simple!(|rt, a| {
        let (_, _, n) = str_view(rt, a[0])?;
        let (start, end) = view_span(rt, n, a[1], a[2], "str")?;
        Ok(rt.heap.str_slice(a[0], start, end))
    });
    "%fx26-str=?", 2, Some(2), simple!(|rt, a| {
        str_view(rt, a[0])?;
        str_view(rt, a[1])?;
        Ok(Value::boolean(rt.heap.str_chars(a[0]) == rt.heap.str_chars(a[1])))
    });
    "%fx26-str<?", 2, Some(2), simple!(|rt, a| {
        str_view(rt, a[0])?;
        str_view(rt, a[1])?;
        Ok(Value::boolean(rt.heap.str_chars(a[0]) < rt.heap.str_chars(a[1])))
    });
    "%fx26-str->string", 1, Some(1), simple!(|rt, a| {
        str_view(rt, a[0])?;
        let chars = rt.heap.str_chars(a[0]);
        Ok(rt.heap.string_from_chars(&chars))
    });
    // A `utf8` viewing frozen bytes (`TODO.md` §310), validated, nothing
    // copied: `(sum text u)`, or `(sum bad k)` as `bytes->utf8` says. Its
    // type takes `bytes` alone, frozen into the heap. Last, so that no
    // primitive's number moves.
    "%fx26-bytes-as-utf8", 1, Some(1), simple!(|rt, a| {
        bytes_view(rt, a[0])?;
        let (tag, v) = match rt.heap.utf8_of_bytes(a[0]) {
            Ok(u) => ("text", u),
            Err(k) => ("bad", Value::fixnum(k as i64)),
        };
        Ok(fx26_sum(rt, tag, v))
    });
    // Last, so that no call-out's number before it moves. Where a path a staged `load-module` names is from, if relative
    // (`stage-directory!`, `docs/fx26.md`, "Staging code"): a relative one
    // from where it was, as `cd` takes one.
    "%fx26-stage-directory!", 1, Some(1), simple!(|rt, a| {
        let dir = std::path::PathBuf::from(get_string(rt, a[0])?);
        let dir = match &rt.stage_dir {
            Some(d) if dir.is_relative() => d.join(dir),
            _ => dir,
        };
        rt.stage_dir = Some(dir);
        Ok(Value::UNIT)
    });
    // A session's directory (`session-directory!`), a relative one from the
    // one it has.
    "%fx26-session-directory!", 2, Some(2), simple!(|rt, a| {
        let dir = std::path::PathBuf::from(get_string(rt, a[1])?);
        let dir = match session_dir(rt, a[0]) {
            Some(d) if dir.is_relative() => d.join(dir),
            _ => dir,
        };
        let s = rt.heap.make_string(&dir.to_string_lossy());
        rt.heap.obj_set(a[0], SESSION_DIR, s);
        Ok(Value::UNIT)
    });
    // `(identity-of T)` (`TODO.md` §317): its operand, `T`'s keys'
    // description, a constant the checker put there, which `make-eqtable`
    // keeps (`crate::eqtable`).
    "%fx26-identity-of", 1, Some(1), simple!(|_rt, a| Ok(a[0]));
    // Two data, cyclic or not, the same tree (`TODO.md` §321).
    "%fx26-equal?", 2, Some(2), simple!(|rt, a| Ok(Value::boolean(crate::equal::datum_equal(&rt.heap, a[0], a[1]))));
    // Two values one key as a table of the description given would have
    // them (`TODO.md` §322, `crate::eqtable::same_key`): `eqv-by?`'s and
    // `eqv?`'s, the description first.
    "%fx26-eqv-by?", 3, Some(3), simple!(|rt, a| Ok(Value::boolean(crate::eqtable::same_key(&rt.heap, a[0], a[1], a[2]))));
    // A key description made its plan, once, as code is compiled
    // (`eqtable::plan_of`, `§keys-plan`, `TODO.md` §325). Last, so
    // that no primitive's number moves.
    "%fx26-keys-plan", 1, Some(1), simple!(|rt, a| Ok(crate::eqtable::plan_of(&mut rt.heap, a[0])));
    // A datum as `write` writes it, as a string: for the evaluator written
    // in FX-26 (`eval-values.fx`'s `show-val`), so that it and the machines
    // write a value with one writer.
    "%fx26-written", 1, Some(1), simple!(|rt, a| {
        let s = crate::print::write_value_fx26(&rt.heap, a[0]);
        Ok(rt.heap.make_string(&s))
    });
    // A flat array's element read and written, the element's layout a
    // constant the checker found (`flatarray-ref` and `flatarray-set!` of a
    // known integer element, in register code's `prim3imm` and `prim4imm`
    // order: the array, the layout, the index, the value), so that machine
    // code reads or writes it with no look at the layout but one compare
    // (Heist's `fx26-surprises.md`, entry 51; `TODO.md` §335). Here the
    // layout given is only a hint: the array's own is what is read.
    "%fx26-flatarray-ref-at", 3, Some(3), simple!(|rt, a| {
        let i = flat_at(rt, a[0], a[2])?;
        let code = rt.heap.flat_array_code(a[0]);
        let bits = rt.heap.flat_bits(a[0], i);
        Ok(flat_value(rt, code, bits))
    });
    "%fx26-flatarray-set-at!", 4, Some(4), simple!(|rt, a| {
        let i = flat_at(rt, a[0], a[2])?;
        let code = rt.heap.flat_array_code(a[0]);
        let bits = flat_bits_of(rt, code, a[3])?;
        rt.heap.set_flat_bits(a[0], i, bits);
        Ok(Value::UNIT)
    });
    // A bytevector that never moves while it lives (`TODO.md` §336, B:
    // `Heap::make_pinned_bytevector`), its length and its byte as
    // `make-bytevector`'s.
    "make-pinned-bytevector", 1, Some(2), simple!(|rt, a| {
        let n = int(rt, a[0])?;
        if n < 0 { return rt.fail("bytevector length must be non-negative", &[a[0]]); }
        let fill = if a.len() > 1 { int(rt, a[1])? } else { 0 };
        if !(0..=255).contains(&fill) { return rt.fail("byte out of range", &[a[1]]); }
        if (n as u64).div_ceil(8) + 1 > fixpt_heap::layout::H_BYTES.max() / 8 {
            return rt.fail("bytevector length too large", &[a[0]]);
        }
        Ok(rt.heap.make_pinned_bytevector(n as usize, fill as u8))
    });
    // Multi-byte integers in bytes (`TODO.md` §337, 1): R6RS's, the
    // endianness a symbol, `little` or `big`, as `(endianness little)` is
    // there. Each by its own name, the width and sign in it
    // (`byte_int::code`); and, where the endianness is a constant, the
    // compilers' forms of a bytevector's read and write and a view's read,
    // all three in the code (`prim3imm`, `prim4imm`).
    "bytevector-u16-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::U16, false));
    "bytevector-s16-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::S16, false));
    "bytevector-u32-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::U32, false));
    "bytevector-s32-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::S32, false));
    "bytevector-u64-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::U64, false));
    "bytevector-s64-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::S64, false));
    "bytevector-u16-set!", 4, Some(4), simple!(|rt, a| byte_int_set_by(rt, a, byte_int::U16));
    "bytevector-s16-set!", 4, Some(4), simple!(|rt, a| byte_int_set_by(rt, a, byte_int::S16));
    "bytevector-u32-set!", 4, Some(4), simple!(|rt, a| byte_int_set_by(rt, a, byte_int::U32));
    "bytevector-s32-set!", 4, Some(4), simple!(|rt, a| byte_int_set_by(rt, a, byte_int::S32));
    "bytevector-u64-set!", 4, Some(4), simple!(|rt, a| byte_int_set_by(rt, a, byte_int::U64));
    "bytevector-s64-set!", 4, Some(4), simple!(|rt, a| byte_int_set_by(rt, a, byte_int::S64));
    "%fx26-bytes-u16-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::U16, true));
    "%fx26-bytes-s16-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::S16, true));
    "%fx26-bytes-u32-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::U32, true));
    "%fx26-bytes-s32-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::S32, true));
    "%fx26-bytes-u64-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::U64, true));
    "%fx26-bytes-s64-ref", 3, Some(3), simple!(|rt, a| byte_int_ref_by(rt, a, byte_int::S64, true));
    "%fx26-bytevector-int-ref-at", 3, Some(3), simple!(|rt, a| byte_int_ref_at(rt, a, false));
    "%fx26-bytevector-int-set-at!", 4, Some(4), simple!(|rt, a| {
        let code = int(rt, a[1])?;
        byte_int_set(rt, a[0], a[2], a[3], code)
    });
    "%fx26-bytes-int-ref-at", 3, Some(3), simple!(|rt, a| byte_int_ref_at(rt, a, true));
    // A file as frozen bytes, mapped (`TODO.md` §337, 2): only the pages
    // touched read (`Heap::map_bytes`); one smaller than a chunk, or one
    // that cannot be mapped, read whole, as `read-file` reads it. `full`
    // where the area mapped files share is, after a full collection (so
    // it collects: `Reenters`).
    "%fx26-mmap-file", 1, Some(1), reenters!(|rt, a| {
        let path = get_string(rt, a[0])?;
        match mapped_file(rt, &path) {
            Ok(Some(bv)) => Ok(fx26_sum(rt, "data", bv)),
            Ok(None) => Ok(fx26_sum(rt, "full", Value::UNIT)),
            Err(e) => Ok(fx26_io_result(rt, Err(e))),
        }
    });
    // Files appended to, renamed, deleted, and directories made (`TODO.md`
    // §337, 6; kayak's), so that a program starts no `rm` or `mkdir`.
    "%fx26-append-file", 2, Some(2), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        bytes_view(rt, a[1])?;
        let bytes = rt.heap.bytes_of(a[1]);
        let r = crate::world::append_file(&path, &bytes);
        Ok(fx26_io_result(rt, r))
    });
    "%fx26-rename-file", 2, Some(2), simple!(|rt, a| {
        let (from, to) = (get_string(rt, a[0])?, get_string(rt, a[1])?);
        let r = crate::world::rename_file(&from, &to);
        Ok(fx26_io_result(rt, r))
    });
    "%fx26-delete-file", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        let r = crate::world::delete_file(&path);
        Ok(fx26_io_either(rt, r, "gone"))
    });
    "%fx26-make-directory", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        let r = crate::world::make_directory(&path);
        Ok(fx26_io_either(rt, r, "exists"))
    });
    // Fingerprints (`TODO.md` §337, 4; kayak's): FNV-1a 64 of bytes, of a
    // `utf8`'s, of a string's UTF-8, the same on every machine, run and
    // version, so that a file may keep one; an `i64`.
    "%fx26-bytes-fingerprint", 1, Some(1), simple!(|rt, a| {
        bytes_view(rt, a[0])?;
        let h = fingerprint(rt.heap.bytes_text(a[0]).expect("a bytes view").iter().copied());
        Ok(exact_out(rt, i128::from(h as i64)))
    });
    "%fx26-utf8-fingerprint", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_utf8(a[0]) { return rt.type_error("a utf8", a[0]); }
        let h = fingerprint(rt.heap.utf8_text(a[0]).iter().copied());
        Ok(exact_out(rt, i128::from(h as i64)))
    });
    "%fx26-string-fingerprint", 1, Some(1), simple!(|rt, a| {
        let (owner, start, len) = str_view(rt, a[0])?;
        let heap = &rt.heap;
        let utf8 = (start..start + len).flat_map(|i| {
            let mut buf = [0u8; 4];
            let n = heap.string_ref(owner, i).encode_utf8(&mut buf).len();
            buf.into_iter().take(n)
        });
        let h = fingerprint(utf8);
        Ok(exact_out(rt, i128::from(h as i64)))
    });
    // Data as bytes (`TODO.md` §337, 3; `data.rs`): the type's data
    // description, a constant the checkers made, first.
    "%fx26-data->bytes", 2, Some(2), simple!(|rt, a| {
        let plan = match rt.data_plans.get(&rt.heap, a[0]) {
            Ok(p) => p,
            Err(why) => return rt.fail(&why, &[]),
        };
        match crate::data::encode(&rt.heap, &plan, a[1]) {
            Ok(Ok(bytes)) => {
                let bv = rt.heap.make_bytevector(&bytes);
                rt.heap.freeze_bloblet(bv, false, true);
                Ok(fx26_sum(rt, "data", bv))
            }
            Ok(Err(crate::data::Unwritable::Cyclic)) => Ok(fx26_sum(rt, "cyclic", Value::UNIT)),
            Ok(Err(crate::data::Unwritable::Gensym)) => Ok(fx26_sum(rt, "gensym", Value::UNIT)),
            Err(why) => rt.fail(&why, &[a[1]]),
        }
    });
    // Whether a symbol was made by `gensym` (the user's, 2026-12-04), so
    // that a program need not compare it with the symbol of its name.
    "%fx26-gensym?", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Symbol) { return rt.type_error("a symbol", a[0]); }
        Ok(Value::boolean(rt.heap.gensym_parts(a[0]).is_some()))
    });
    // A mapping whose table lives in a file (`TODO.md` §337, 5; `mapfile`):
    // written, the keys' and values' description first; mapped, its header
    // checked and nothing more read.
    "%fx26-mapping->file", 3, Some(3), simple!(|rt, a| {
        let path = get_string(rt, a[2])?;
        match crate::mapfile::write(&mut rt.data_plans, &mut rt.heap, a[0], a[1]) {
            Ok(Ok(bytes)) => {
                // Replaced as `write-file` replaces, by a rename: a program
                // that has the old file mapped keeps it.
                let r = crate::world::replace_file(&path, &bytes, crate::world::Flush::Durable);
                Ok(fx26_io_result(rt, r))
            }
            Ok(Err(crate::data::Unwritable::Cyclic)) => Ok(fx26_sum(rt, "cyclic", Value::UNIT)),
            Ok(Err(crate::data::Unwritable::Gensym)) => Ok(fx26_sum(rt, "gensym", Value::UNIT)),
            Err(why) => rt.fail(&why, &[]),
        }
    });
    // `full` as `mmap-file`'s; it too collects, so the description is
    // rooted across it (a primitive's arguments are its own to root).
    "%fx26-mmap-mapping-file", 2, Some(2), reenters!(|rt, a| {
        let path = get_string(rt, a[1])?;
        let at = rt.heap.push_root(a[0]);
        let got = mapped_file(rt, &path);
        let desc = rt.heap.root_at(at);
        rt.heap.pop_roots_to(at);
        let bv = match got {
            Ok(Some(bv)) => bv,
            Ok(None) => return Ok(fx26_sum(rt, "full", Value::UNIT)),
            Err(e) => return Ok(fx26_io_result(rt, Err(e))),
        };
        match crate::mapfile::open(&mut rt.data_plans, &mut rt.heap, desc, bv) {
            Ok(Ok(t)) => Ok(fx26_sum(rt, "data", t)),
            Ok(Err(k)) => Ok(fx26_sum(rt, "bad", Value::fixnum(k as i64))),
            Err(why) => rt.fail(&why, &[]),
        }
    });
    // Sockets (`TODO.md` §337, 7; `sockets.rs`): Unix-domain, their reads,
    // accepts and writes completion-shaped. A direct read, accept or write
    // waits as `read-byte` does; a `pselect` arm waits its task alone.
    "%fx26-listen-local", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        match rt.world.sockets.listen(&mut rt.heap, &path) {
            Ok(h) => Ok(fx26_sum(rt, "listening", h)),
            Err(e) => Ok(fx26_io_result(rt, Err(e))),
        }
    });
    "%fx26-connect-local", 1, Some(1), simple!(|rt, a| {
        let path = get_string(rt, a[0])?;
        match rt.world.sockets.connect(&mut rt.heap, &path) {
            Ok(h) => Ok(fx26_sum(rt, "connected", h)),
            Err(e) => Ok(fx26_io_result(rt, Err(e))),
        }
    });
    "%fx26-accept", 1, Some(1), simple!(|rt, a| {
        let r = match rt.world.sockets.number(&rt.heap, a[0], true) {
            Some(n) => rt.world.sockets.accept(&mut rt.heap, n),
            None => Err(socket_closed()),
        };
        match r {
            Ok(h) => Ok(fx26_sum(rt, "connected", h)),
            Err(e) => Ok(fx26_io_result(rt, Err(e))),
        }
    });
    "%fx26-socket-read", 1, Some(1), simple!(|rt, a| {
        let r = match rt.world.sockets.number(&rt.heap, a[0], false) {
            Some(n) => rt.world.sockets.read(n, crate::sockets::MAX_READ),
            None => crate::sockets::Read::Failed(socket_closed()),
        };
        Ok(socket_read_result(rt, r))
    });
    "%fx26-socket-read-exactly", 2, Some(2), simple!(|rt, a| {
        let count = usize::try_from(int(rt, a[1])?).map_err(|_| ()).or_else(|()| rt.fail("socket-read-exactly: a count is a natural", &[a[1]]))?;
        let r = match rt.world.sockets.number(&rt.heap, a[0], false) {
            Some(n) => rt.world.sockets.read_exactly(n, count),
            None => crate::sockets::Read::Failed(socket_closed()),
        };
        Ok(socket_read_result(rt, r))
    });
    "%fx26-socket-write", 2, Some(2), simple!(|rt, a| {
        bytes_view(rt, a[1])?;
        let bytes = rt.heap.bytes_text(a[1]).expect("a bytes view").to_vec();
        let r = match rt.world.sockets.number(&rt.heap, a[0], false) {
            Some(n) => rt.world.sockets.write(n, &bytes),
            None => Err(socket_closed()),
        };
        Ok(fx26_io_result(rt, r))
    });
    "%fx26-socket-close", 1, Some(1), simple!(|rt, a| {
        if let Some(n) = rt.world.sockets.number(&rt.heap, a[0], false) {
            rt.world.sockets.close(n);
        }
        Ok(Value::UNIT)
    });
    "%fx26-listener-close", 1, Some(1), simple!(|rt, a| {
        if let Some(n) = rt.world.sockets.number(&rt.heap, a[0], true) {
            rt.world.sockets.close(n);
        }
        Ok(Value::UNIT)
    });
    "%fx26-sockets-reclaim!", 0, Some(0), simple!(|rt, _a| {
        let n = rt.world.sockets.reclaim(&mut rt.heap);
        Ok(Value::fixnum(n as i64))
    });
    "%fx26-bytes->data", 2, Some(2), simple!(|rt, a| {
        let plan = match rt.data_plans.get(&rt.heap, a[0]) {
            Ok(p) => p,
            Err(why) => return rt.fail(&why, &[]),
        };
        bytes_view(rt, a[1])?;
        // Copied: decoding allocates, and the bytes may be a mapped file's.
        let bytes = rt.heap.bytes_text(a[1]).expect("a bytes view").to_vec();
        match crate::data::decode(&mut rt.heap, &plan, &bytes) {
            Ok(v) => Ok(fx26_sum(rt, "data", v)),
            Err(k) => Ok(fx26_sum(rt, "bad", Value::fixnum(k as i64))),
        }
    });
    // A mapping's store (the user's, 2026-12-07; `mapstore.rs`): a
    // directory of layers, opened as one mapping, a layer added, all
    // merged. Opening maps each layer as `mmap-mapping-file` maps its file,
    // so it may collect: its description rooted across.
    "%fx26-mmap-mapping-store", 2, Some(2), reenters!(|rt, a| {
        let dir = get_string(rt, a[1])?;
        let at = rt.heap.push_root(a[0]);
        let r = store_open(rt, at, &dir);
        rt.heap.pop_roots_to(at);
        r
    });
    "%fx26-mapping-store-add!", 4, Some(4), simple!(|rt, a| {
        let dir = get_string(rt, a[1])?;
        match crate::mapstore::add(&mut rt.data_plans, &mut rt.heap, a[0], &dir, a[2], a[3]) {
            Ok(o) => Ok(store_outcome(rt, o)),
            Err(why) => rt.fail(&why, &[]),
        }
    });
    "%fx26-mapping-store-merge!", 2, Some(2), simple!(|rt, a| {
        let dir = get_string(rt, a[1])?;
        match crate::mapstore::merge(&mut rt.data_plans, &rt.heap, a[0], &dir) {
            Ok(o) => Ok(store_outcome(rt, o)),
            Err(why) => rt.fail(&why, &[]),
        }
    });
    // A store's transactions, optimistic (the user's, 2026-12-07): a layer
    // committed against the snapshot `a[1]` is, a conflict if the store
    // moved since. Last, so that no primitive's number moves.
    "%fx26-mapping-store-commit!", 4, Some(4), simple!(|rt, a| {
        match crate::mapstore::commit(&mut rt.data_plans, &mut rt.heap, a[0], a[1], a[2], a[3]) {
            Ok(o) => Ok(store_outcome(rt, o)),
            Err(why) => rt.fail(&why, &[]),
        }
    });
    // A mapping's file's bytes published on a store, as made against a
    // version, added or as a merge (`mapstore::publish_bytes`): checked
    // whole, so that no program makes a store that is not one; how the
    // evaluator written in FX-26 writes a store, taking the same lock.
    "%fx26-mapping-store-publish!", 4, Some(4), simple!(|rt, a| {
        let dir = get_string(rt, a[0])?;
        bytes_view(rt, a[1])?;
        let bytes = rt.heap.bytes_of(a[1]);
        let version = int(rt, a[2])?;
        let merging = a[3] != Value::FALSE;
        let o = match u64::try_from(version) {
            Ok(v) => crate::mapstore::publish_bytes(&dir, &bytes, v, merging),
            // No store is at a version below 0.
            Err(_) if merging => crate::mapstore::Outcome::Done,
            Err(_) => crate::mapstore::Outcome::Conflict,
        };
        Ok(store_outcome(rt, o))
    });
    // A sum or product made in the place `a[0]` names, of kind `a[1]` and
    // fields `a[2..]`, as `%make-frozen` makes one in the heap: what
    // `(placing-in p e)` makes of each construction it places, built there,
    // never copied (`docs/fx26.md`, "Sums and products in a place"). The
    // heap's place (`#f`) is the heap.
    "%region-make-frozen", 2, None, simple!(|rt, a| {
        let kind = int(rt, a[1])?;
        if kind != SUM_KIND as i64 && kind != PRODUCT_KIND as i64 {
            return rt.fail("%region-make-frozen makes sums and products", &[a[1]]);
        }
        let h = region_handle(a[0]);
        Ok(rt.heap.in_region(h, |heap| heap.make_frozen(kind as u8, &a[2..])))
    });
    // A region constant's place, `(place-of @c)` (`docs/fx26.md`, "A region
    // constant's place"): the heap's, which a region handle that is no
    // fixnum means (`region_handle`).
    "%fx26-heap-place", 0, Some(0), simple!(|_rt, _a| Ok(Value::FALSE));
    // Every native convention this implementation supports, each its
    // clauses as `%fx26-native-convention` gives them, that one first
    // (`TODO.md` §347): its barrier a card's mark after the store, or a
    // routine before it.
    "%fx26-native-conventions", 0, Some(0), simple!(|rt, _a| {
        // As `%fx26-native-convention`'s: allocating here never collects.
        let mut all = Value::NULL;
        for conv in crate::NATIVE_CONVENTIONS.iter().rev() {
            let mut list = Value::NULL;
            for line in conv.lines().rev() {
                let s = rt.heap.make_string(line);
                list = rt.heap.cons(s, list);
            }
            all = rt.heap.cons(list, all);
        }
        Ok(all)
    });
    // FX-26's `(display e)` and `(write e)` (`TODO.md` §357), run as
    // `(%display d e)`: `e` printed on the standard output as `d`, the
    // description its type made, says (`show.rs`); unit, a failed write
    // the run's failure. Last, so that no primitive's number moves.
    "%fx26-display", 2, Some(2), simple!(|rt, a| fx26_show(rt, a[0], a[1], false));
    "%fx26-write", 2, Some(2), simple!(|rt, a| fx26_show(rt, a[0], a[1], true));
    // `(rep-named s r)` (`TODO.md` §359): rep `r`'s description named `s`,
    // `(15 s d)`, printed `#<s …>` around what `d` prints (`show.rs`). Last.
    "%fx26-rep-named", 2, Some(2), simple!(|rt, a| {
        let tail = rt.heap.cons(a[1], Value::NULL);
        let tail = rt.heap.cons(a[0], tail);
        Ok(rt.heap.cons(Value::fixnum(15), tail))
    });
    // A report of a clause's worlds, by the expander written in FX-26
    // (`§macros:worlds`; `crate::syscall::worlds_said`, which the Rust
    // expander's go to too). After the rest, so that no primitive's number moves.
    "%fx26-macro-worlds", 1, Some(1), simple!(|rt, a| {
        crate::syscall::worlds_said(&get_string(rt, a[0])?);
        Ok(Value::UNIT)
    });
    // Syscalls (`docs/research/syscalls.md`, "The runtime's table"): a
    // declaration's run, its label, name, host name and type in canonical
    // form, noted in the runtime's table; and whether the name is there,
    // at a type the runtime has (`syscall-available?`).
    "%fx26-syscall-declare", 4, Some(4), simple!(|rt, a| {
        let (label, name) = (get_string(rt, a[0])?, get_string(rt, a[1])?);
        let (host, canonical) = (get_string(rt, a[2])?, get_string(rt, a[3])?);
        crate::syscall::declare(rt, &label, &name, &host, &canonical)
    });
    "%fx26-syscall-declared?", 1, Some(1), simple!(|rt, a| {
        let name = get_string(rt, a[0])?;
        Ok(Value::boolean(crate::syscall::declared_available(rt, &name)))
    });
    // The front end's `§string->symbol` and `§symbol->string` (`TODO.md`
    // §366): a symbol of the text given, the front end's own name if it
    // starts with `§`, and a symbol's text as it is held, a program's name
    // starting with `§` or `¤` behind `¤` (`fixpt_read::ordinary_text`).
    "%text->symbol", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::String) { return rt.type_error("a string", a[0]); }
        Ok(rt.heap.intern_string(a[0]))
    });
    "%symbol->text", 1, Some(1), simple!(|rt, a| {
        if !rt.heap.is_a(a[0], ObjType::Symbol) { return rt.type_error("a symbol", a[0]); }
        Ok(rt.heap.symbol_to_string(a[0]))
    });
    // FX-26's `unit?`: unit's own shape (`TODO.md` §371), the heap's value,
    // no symbol's.
    "%fx26-unit?", 1, Some(1), simple!(|_rt, a| Ok(Value::boolean(a[0].is_unit())));
}

/// `v` printed as description `d` says, on the standard output: unit, or
/// the run's failure where the write fails.
fn fx26_show(rt: &mut Runtime, d: Value, v: Value, write: bool) -> Outcome<Value> {
    let text = crate::show::shown(&rt.heap, d, v, write);
    match rt.world.write(crate::world::Stream::Stdout, text.as_bytes()) {
        Ok(()) => Ok(Value::UNIT),
        Err(e) => rt.fail(&format!("{}: the standard output: {e}", if write { "write" } else { "display" }), &[]),
    }
}

/// The store in directory `dir` as a mapped table, its description at root
/// `at`: each layer the manifest names mapped (`mapped_file`, which may
/// collect: each rooted as it comes), its header checked. A layer found
/// gone, the manifest read again (a merge removed it).
fn store_open(rt: &mut Runtime, at: usize, dir: &str) -> Outcome<Value> {
    use crate::mapstore::{layer_name, manifest, path, TRIES};
    let fingerprint = match crate::mapfile::plan_of(&mut rt.data_plans, &rt.heap, rt.heap.root_at(at)) {
        Ok((plan, _, _)) => plan.fingerprint(),
        Err(why) => return rt.fail(&why, &[]),
    };
    // The snapshot's directory, rooted after the description.
    let d = rt.heap.make_string(dir);
    rt.heap.push_root(d);
    'tries: for _ in 0..TRIES {
        rt.heap.pop_roots_to(at + 2);
        let m = match manifest(dir, fingerprint) {
            Ok(Ok(m)) => m,
            Ok(Err(k)) => return Ok(fx26_sum(rt, "bad", Value::fixnum(k as i64))),
            Err(e) => return Ok(fx26_io_result(rt, Err(e))),
        };
        for &l in &m.layers {
            match mapped_file(rt, &path(dir, &layer_name(l))) {
                Ok(Some(bv)) => {
                    let b = rt.heap.bytes_text(bv).expect("a bytevector");
                    if let Err(k) = crate::mapfile::check_head(b, fingerprint) {
                        return Ok(fx26_sum(rt, "bad", Value::fixnum(k as i64)));
                    }
                    rt.heap.push_root(bv);
                }
                Ok(None) => return Ok(fx26_sum(rt, "full", Value::UNIT)),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue 'tries,
                Err(e) => return Ok(fx26_io_result(rt, Err(e))),
            }
        }
        let layers: Vec<Value> = (0..m.layers.len()).map(|j| rt.heap.root_at(at + 2 + j)).collect();
        let (desc, d) = (rt.heap.root_at(at), rt.heap.root_at(at + 1));
        let t = crate::mapfile::table(&mut rt.heap, desc, m.count as usize, Some((d, m.next)), &layers);
        return Ok(fx26_sum(rt, "data", t));
    }
    Ok(fx26_io_result(rt, Err(crate::mapstore::gone())))
}

/// What a store's operation came to, as its sum.
fn store_outcome(rt: &mut Runtime, o: crate::mapstore::Outcome) -> Value {
    use crate::mapstore::Outcome;
    match o {
        Outcome::Done => fx26_sum(rt, "done", Value::UNIT),
        Outcome::Unwritable(crate::data::Unwritable::Cyclic) => fx26_sum(rt, "cyclic", Value::UNIT),
        Outcome::Unwritable(crate::data::Unwritable::Gensym) => fx26_sum(rt, "gensym", Value::UNIT),
        Outcome::Bad(k) => fx26_sum(rt, "bad", Value::fixnum(k as i64)),
        Outcome::Conflict => fx26_sum(rt, "conflict", Value::UNIT),
        Outcome::Unstored => fx26_sum(rt, "unstored", Value::UNIT),
        Outcome::Failed(e) => fx26_io_result(rt, Err(e)),
    }
}

/// FNV-1a 64 of `bytes` (`TODO.md` §337, 4): the basis
/// `0xcbf29ce484222325`, each byte xored in and the hash multiplied by
/// `0x100000001b3`, wrapping. Named in `fx26.md`, and so kept: a file may
/// hold one.
pub fn fingerprint(bytes: impl IntoIterator<Item = u8>) -> u64 {
    bytes.into_iter().fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3))
}

/// A socket's or listener's handle that is closed, as a failure.
fn socket_closed() -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::NotConnected, "the socket is closed")
}

/// What a socket's read gives: `(sum data bytes)`, frozen, `(sum eof #u)`,
/// or a failure.
fn socket_read_result(rt: &mut Runtime, r: crate::sockets::Read) -> Value {
    match r {
        crate::sockets::Read::Data(v) => {
            let bv = rt.heap.make_bytevector(&v);
            rt.heap.freeze_bloblet(bv, false, true);
            fx26_sum(rt, "data", bv)
        }
        crate::sockets::Read::End => {
            let u = Value::UNIT;
            fx26_sum(rt, "eof", u)
        }
        crate::sockets::Read::Failed(e) => fx26_io_result(rt, Err(e)),
    }
}

/// What an I/O primitive gives whose success is one of two (`delete-file`'s
/// `done` or `gone`, `make-directory`'s `done` or `exists`): `yes` if it
/// did, else `no`; or a failure.
fn fx26_io_either(rt: &mut Runtime, r: std::io::Result<bool>, no: &str) -> Value {
    match r {
        Ok(true) => fx26_sum(rt, "done", Value::UNIT),
        Ok(false) => fx26_sum(rt, no, Value::UNIT),
        Err(e) => fx26_io_result(rt, Err(e)),
    }
}

/// Regular file `path` as a frozen bytevector: mapped where it is large
/// enough (`Heap::map_bytes`), read where it is not or cannot be. None if
/// the reaps' area has no room for it even after a full collection, which
/// gives back the runs of mapped files no longer reached: what is left is
/// the program's. Collects, so a caller's values must be rooted.
fn mapped_file(rt: &mut Runtime, path: &str) -> std::io::Result<Option<Value>> {
    use fixpt_heap::MapBytes;
    let read = |rt: &mut Runtime, bytes: &[u8]| {
        let bv = rt.heap.make_bytevector(bytes);
        rt.heap.freeze_bloblet(bv, false, true);
        Some(bv)
    };
    let mapped = match crate::world::map_regular_file(path)? {
        crate::world::FileBytes::Mapped(m) => m,
        crate::world::FileBytes::Read(bytes) => return Ok(read(rt, &bytes)),
    };
    if mapped.len() < MAP_FILE_LEAST {
        return Ok(read(rt, &mapped));
    }
    for collected in [false, true] {
        match rt.heap.map_bytes(&mapped) {
            MapBytes::Mapped(bv) => return Ok(Some(bv)),
            MapBytes::Unmappable => return Ok(read(rt, &mapped)),
            MapBytes::Full if !collected => rt.heap.collect(&mut []),
            MapBytes::Full => {}
        }
    }
    Ok(None)
}

/// The least a file `mmap-file` maps, in bytes: a chunk of the heap's
/// (64 KiB), the least a pinned run holds; a smaller one is read.
const MAP_FILE_LEAST: usize = 1 << 16;

/// Multi-byte integers in bytes (`TODO.md` §337, 1): what each is, as a
/// code the compilers pass as a constant and native code reads: its width
/// in bytes `1 << (code & 3)` (2, 4 or 8), signed if bit 2, big-endian if
/// bit 3 (the names' codes are little-endian; the endianness given sets it).
pub mod byte_int {
    pub const U16: i64 = 1;
    pub const U32: i64 = 2;
    pub const U64: i64 = 3;
    pub const SIGNED: i64 = 4;
    pub const S16: i64 = U16 | SIGNED;
    pub const S32: i64 = U32 | SIGNED;
    pub const S64: i64 = U64 | SIGNED;
    pub const BIG: i64 = 8;
    /// Its width in bytes.
    pub const fn width(code: i64) -> usize {
        1 << (code & 3)
    }
    /// The code of a standard name's read or write (`bytevector-u32-ref`,
    /// `bytes-s16-ref`, `bytevector-u64-set!`; a runtime primitive's too),
    /// little-endian; none for another name. And whether it is a write,
    /// whether of a view.
    pub fn of_name(name: &str) -> Option<(i64, bool, bool)> {
        let name = name.strip_prefix("%fx26-").unwrap_or(name);
        let (rest, view) = match name.strip_prefix("bytevector-") {
            Some(r) => (r, false),
            None => (name.strip_prefix("bytes-")?, true),
        };
        let (kind, set) = match rest.strip_suffix("-ref") {
            Some(k) => (k, false),
            None => (rest.strip_suffix("-set!").filter(|_| !view)?, true),
        };
        let code = match kind {
            "u16" => U16,
            "s16" => S16,
            "u32" => U32,
            "s32" => S32,
            "u64" => U64,
            "s64" => S64,
            _ => return None,
        };
        Some((code, set, view))
    }
}

/// Endianness `e`: whether big; `little` and `big` are the symbols, as
/// R6RS's `(endianness …)` gives them.
fn byte_int_big(rt: &mut Runtime, e: Value) -> Outcome<bool> {
    if rt.heap.obj_type(e) == Some(ObjType::Symbol) {
        match rt.heap.symbol_name(e).as_str() {
            "little" => return Ok(false),
            "big" => return Ok(true),
            _ => {}
        }
    }
    rt.fail("an endianness is `little` or `big`", &[e])
}

/// A standard name's read (`a`: the buffer, the index, the endianness),
/// of a view if `view`, else of a bytevector.
fn byte_int_ref_by(rt: &mut Runtime, a: &[Value], code: i64, view: bool) -> Outcome<Value> {
    let big = byte_int_big(rt, a[2])?;
    byte_int_ref(rt, a[0], a[1], code | if big { byte_int::BIG } else { 0 }, view)
}

/// The compilers' read (`a`: the buffer, the code, the index).
fn byte_int_ref_at(rt: &mut Runtime, a: &[Value], view: bool) -> Outcome<Value> {
    let code = int(rt, a[1])?;
    byte_int_ref(rt, a[0], a[2], code, view)
}

/// The integer of code `code` at byte `k` of `buf`: a view of bytes if
/// `view`, else a bytevector. The whole of it within the buffer, or a
/// failure.
fn byte_int_ref(rt: &mut Runtime, buf: Value, k: Value, code: i64, view: bool) -> Outcome<Value> {
    let (owner, start, len) = if view {
        match rt.heap.bytes_span(buf) {
            Some(s) => s,
            None => return rt.type_error("a bytes view", buf),
        }
    } else {
        (buf, 0, bytevector_in(rt, buf)?)
    };
    let at = byte_int_at(rt, k, len, code, if view { "bytes" } else { "bytevector" })?;
    let w = byte_int::width(code);
    let mut bytes = [0u8; 8];
    for (i, b) in bytes[..w].iter_mut().enumerate() {
        *b = rt.heap.bytevector_ref(owner, start + at + i);
    }
    if code & byte_int::BIG != 0 {
        bytes[..w].reverse();
    }
    let bits = u64::from_le_bytes(bytes);
    let x = if code & byte_int::SIGNED != 0 {
        let shift = 64 - 8 * w as u32;
        ((bits << shift) as i64 >> shift) as i128
    } else {
        bits as i128
    };
    Ok(integer_value(rt, x))
}

/// Where an integer of code `code` at index `k` starts, in bytes of `len`:
/// all of it within them, or a failure.
fn byte_int_at(rt: &mut Runtime, k: Value, len: usize, code: i64, what: &str) -> Outcome<usize> {
    let w = byte_int::width(code);
    let i = int(rt, k)?;
    if i < 0 || (i as usize).checked_add(w).is_none_or(|end| end > len) {
        return rt.fail(&format!("{what} index out of range for {w} bytes (length {len})"), &[k]);
    }
    Ok(i as usize)
}

/// A standard name's write (`a`: the bytevector, the index, the value, the
/// endianness).
fn byte_int_set_by(rt: &mut Runtime, a: &[Value], code: i64) -> Outcome<Value> {
    let big = byte_int_big(rt, a[3])?;
    byte_int_set(rt, a[0], a[1], a[2], code | if big { byte_int::BIG } else { 0 })
}

/// Integer `x` written at byte `k` of bytevector `bv` as code `code` says:
/// within the bytevector, and of the width's range, or a failure.
fn byte_int_set(rt: &mut Runtime, bv: Value, k: Value, x: Value, code: i64) -> Outcome<Value> {
    let len = bytevector_in(rt, bv)?;
    let at = byte_int_at(rt, k, len, code, "bytevector")?;
    let w = byte_int::width(code);
    let bits = 8 * w as u32;
    let (lo, hi): (i128, i128) = if code & byte_int::SIGNED != 0 { (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) } else { (0, (1 << bits) - 1) };
    let n = exact_bigint(rt, x).and_then(|b| i128::try_from(b).ok()).filter(|n| (lo..=hi).contains(n));
    let Some(n) = n else {
        let kind = if code & byte_int::SIGNED != 0 { "s" } else { "u" };
        return rt.fail(&format!("not an integer of {kind}{bits}'s range"), &[x]);
    };
    let mut bytes = (n as u64).to_le_bytes();
    if code & byte_int::BIG != 0 {
        bytes[..w].reverse();
    }
    for (i, b) in bytes[..w].iter().enumerate() {
        rt.heap.bytevector_set(bv, at + i, *b);
    }
    Ok(Value::UNIT)
}

/// A session's fields past those `fixpt-fx26` keeps: its directory (a
/// string, or `#f` for the staging directory), the keys of the files whose
/// modules it has made, and its number.
pub const SESSION_DIR: usize = 4;
pub const SESSION_MADE: usize = 5;
pub const SESSION_NUMBER: usize = 6;
/// Its definitions committed of a name by a load, `(define m (load-module
/// "path"))`, each `(m . path)`: what an `import-with-syntax` of `m` reads.
pub const SESSION_LOADS: usize = 7;

/// How many sessions have been made, each its number.
static SESSIONS_MADE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Where a relative path session `s`'s code loads is from: its own
/// directory, or the staging directory.
pub fn session_dir(rt: &Runtime, s: Value) -> Option<std::path::PathBuf> {
    let d = rt.heap.obj_ref(s, SESSION_DIR);
    if rt.heap.is_a(d, ObjType::String) {
        return Some(std::path::PathBuf::from(rt.heap.string_to_rust(d)));
    }
    rt.stage_dir.clone()
}

/// Promise states. `[state, payload]`.
pub const PROMISE_THUNK: i64 = 0;
pub const PROMISE_FORCED: i64 = 1;
/// `delay-force`: the thunk yields another promise, which `force` must chain to
/// iteratively so that a recursive lazy computation runs in constant space.
pub const PROMISE_LAZY: i64 = 2;

pub fn make_promise(rt: &mut Runtime, state: i64, payload: Value) -> Value {
    let p = rt.heap.alloc(ObjType::Promise, 2, Value::UNSPECIFIED);
    rt.heap.obj_set(p, 0, Value::fixnum(state));
    rt.heap.obj_set(p, 1, payload);
    p
}

/// `%region-closure h fv … w`: a cellular closure of word `w` over the
/// `fv`s, in place `h`.
fn region_closure(rt: &mut Runtime, a: &[Value]) -> Value {
    use fixpt_heap::layout::cellular::{CLOSURE_FREE0, CLOSURE_WORD};
    let h = region_handle(a[0]);
    let (w, free) = (a[a.len() - 1], &a[1..a.len() - 1]);
    rt.heap.in_region(h, |heap| {
        let c = heap.make_bloblet(const { fixpt_heap::layout::kind("cellular-closure") }, free.len() + 1, 0, true);
        heap.set_bloblet_slot(c, CLOSURE_WORD, w);
        for (i, v) in free.iter().enumerate() {
            heap.set_bloblet_slot(c, CLOSURE_FREE0 + i, *v);
        }
        c
    })
}

/// A region's handle, as `Heap::in_region` takes it: a fixnum's value, or,
/// for anything else (`#f`, the heap's), none that is live.
fn region_handle(v: Value) -> usize {
    if v.is_fixnum() { v.as_fixnum() as usize } else { usize::MAX }
}

fn string_chain(
    rt: &mut Runtime,
    args: &mut [Value],
    ok: impl Fn(std::cmp::Ordering) -> bool,
) -> Outcome<Value> {
    for i in 0..args.len().saturating_sub(1) {
        if !ok(string_cmp(rt, args[i], args[i + 1])?) {
            return Ok(Value::FALSE);
        }
    }
    Ok(Value::TRUE)
}

/// Index of a primitive by name, for the expander to resolve against.
pub fn lookup(name: &str) -> Option<u16> {
    PRIMITIVES
        .iter()
        .position(|p| p.name == name)
        .map(|i| i as u16)
}

pub fn def(index: u16) -> &'static PrimDef {
    &PRIMITIVES[index as usize]
}

/// The rep `%fx26-rep-of-nodes` makes of `nodes`, `holes` and `root`.
fn rep_of_nodes(rt: &Runtime, nodes: Value, holes: Value, root: Value) -> Result<fixpt_reps::Rep, String> {
    use fixpt_reps::{Arg, Builder, Const};
    let heap = &rt.heap;
    let list = |l: Value| heap.list_to_vec(l).ok_or("not a list".to_string());
    let field = |v: Value, k: usize| heap.product_field(v, k);
    let int = |v: Value| if v.is_fixnum() { Ok(v.as_fixnum()) } else { Err("not an integer".to_string()) };
    let name = |v: Value| if heap.is_a(v, ObjType::Symbol) { Ok(heap.symbol_name(v)) } else { Err("not a symbol".to_string()) };
    let nodes = list(nodes)?;
    let slots = nodes.iter().map(|n| int(field(*n, 1))).collect::<Result<Vec<i64>, _>>()?;
    let mut b = Builder::new();
    for _ in 0..=slots.iter().copied().max().unwrap_or(0) {
        b.reserve();
    }
    let mut hole_args = Vec::new();
    for h in list(holes)? {
        hole_args.push(b.hole(&name(h)?));
    }
    for (node, slot) in nodes.iter().zip(&slots) {
        let head = name(field(*node, 2))?;
        let set = field(*node, 3) != Value::FALSE;
        let binders: Vec<String> = list(field(*node, 4))?.into_iter().map(name).collect::<Result<_, _>>()?;
        let mut args = Vec::new();
        for arg in list(field(*node, 5))? {
            let (tag, v) = (name(heap.sum_tag(arg))?, heap.sum_payload(arg));
            args.push(match tag.as_str() {
                "node" => Arg::Node(int(v)? as u32),
                "bound" => Arg::Bound { binder: int(field(v, 1))? as u32, pos: int(field(v, 2))? as u32 },
                "hole" => *hole_args.get(int(v)? as usize).ok_or("a hole not named")?,
                "const" => {
                    let generative = heap.string_to_rust(field(v, 1));
                    let which = int(field(v, 2))? as u32;
                    let kind = heap.string_to_rust(field(v, 3));
                    b.konst(Const { key: fixpt_reps::generative_key(&generative, which), name: generative, kind })
                }
                "sym" => {
                    let s = name(v)?;
                    Arg::Sym(b.name(&s))
                }
                "int" => Arg::Int(int(v)?),
                "flag" => Arg::Flag(v != Value::FALSE),
                other => return Err(format!("an operand tagged `{other}`")),
            });
        }
        let refs: Vec<&str> = binders.iter().map(String::as_str).collect();
        if set {
            b.fill_set(*slot as u32, &head, args);
        } else {
            b.fill(*slot as u32, &head, &refs, args);
        }
    }
    b.finish(int(root)? as u32).map(|f| f.rep)
}

/// What `%fx26-rep-nodes` gives of `rep`: a product of its nodes and its
/// holes' names, each constant the place of a generative type of `gens` of
/// its key (-1 if none).
fn rep_nodes(rt: &mut Runtime, rep: &fixpt_reps::Rep, gens: &[String]) -> Value {
    use fixpt_reps::Arg;
    // Made in the heap from the leaves up, each made value rooted until
    // what holds it is made: a list's pairs, a product's fields.
    let base = rt.heap.root_count();
    let sum = |rt: &mut Runtime, tag: &str, v: Value| {
        let at = rt.heap.push_root(v);
        let t = rt.heap.intern(tag);
        let v = rt.heap.root_at(at);
        rt.heap.pop_roots_to(at);
        rt.heap.make_frozen(SUM_KIND, &[t, v])
    };
    let product = |rt: &mut Runtime, fields: &[Value]| {
        let at = rt.heap.root_count();
        for f in fields {
            rt.heap.push_root(*f);
        }
        let fs: Vec<Value> = (0..fields.len()).map(|i| rt.heap.root_at(at + i)).collect();
        let v = rt.heap.make_frozen(PRODUCT_KIND, &fs);
        rt.heap.pop_roots_to(at);
        v
    };
    let list = |rt: &mut Runtime, items: &[Value]| {
        let at = rt.heap.root_count();
        for v in items {
            rt.heap.push_root(*v);
        }
        let mut l = Value::NULL;
        for i in (0..items.len()).rev() {
            let v = rt.heap.root_at(at + i);
            l = rt.heap.cons(v, l);
            rt.heap.set_root_at(at + i, l);
        }
        rt.heap.pop_roots_to(at);
        l
    };
    let keys: Vec<u64> = gens.iter().enumerate().map(|(w, g)| fixpt_reps::generative_key(g, w as u32)).collect();
    let mut nodes = Vec::new();
    for (k, node) in rep.nodes.iter().enumerate() {
        let mut args = Vec::new();
        for a in &node.args {
            let v = match *a {
                Arg::Node(i) => sum(rt, "node", Value::fixnum(i as i64)),
                Arg::Bound { binder, pos } => {
                    let p = product(rt, &[Value::fixnum(binder as i64), Value::fixnum(pos as i64)]);
                    sum(rt, "bound", p)
                }
                Arg::Hole(i) => sum(rt, "hole", Value::fixnum(i as i64)),
                Arg::Const(i) => {
                    let c = &rep.consts[i as usize];
                    let which = keys.iter().position(|k| *k == c.key).map_or(-1, |w| w as i64);
                    let name = rt.heap.make_string(&c.name);
                    let at = rt.heap.push_root(name);
                    let kind = rt.heap.make_string(&c.kind);
                    let name = rt.heap.root_at(at);
                    rt.heap.pop_roots_to(at);
                    let p = product(rt, &[name, Value::fixnum(which), kind]);
                    sum(rt, "const", p)
                }
                Arg::Sym(i) => {
                    let s = rt.heap.intern(rep.name(i));
                    sum(rt, "sym", s)
                }
                Arg::Int(v) => sum(rt, "int", Value::fixnum(v)),
                Arg::Flag(b) => sum(rt, "flag", Value::boolean(b)),
            };
            rt.heap.push_root(v);
            args.push(rt.heap.root_count() - 1);
        }
        let held: Vec<Value> = args.iter().map(|&i| rt.heap.root_at(i)).collect();
        let args_list = list(rt, &held);
        if let Some(&first) = args.first() {
            rt.heap.pop_roots_to(first);
        }
        let at = rt.heap.push_root(args_list);
        let binders: Vec<Value> = node.binders.iter().map(|&b| rt.heap.intern(rep.name(b))).collect();
        let binders = list(rt, &binders);
        rt.heap.push_root(binders);
        let head = rt.heap.intern(rep.name(node.head));
        let (args_list, binders) = (rt.heap.root_at(at), rt.heap.root_at(at + 1));
        rt.heap.pop_roots_to(at);
        let p = product(rt, &[Value::fixnum(k as i64), head, Value::boolean(node.set), binders, args_list]);
        rt.heap.push_root(p);
        nodes.push(rt.heap.root_count() - 1);
    }
    let held: Vec<Value> = nodes.iter().map(|&i| rt.heap.root_at(i)).collect();
    let nodes_list = list(rt, &held);
    rt.heap.pop_roots_to(base);
    let at = rt.heap.push_root(nodes_list);
    let holes: Vec<Value> = rep.holes.iter().map(|h| rt.heap.intern(h)).collect();
    let holes = list(rt, &holes);
    let nodes_list = rt.heap.root_at(at);
    rt.heap.pop_roots_to(at);
    product(rt, &[nodes_list, holes])
}
