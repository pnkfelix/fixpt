//! Processes and `par` (`docs/fx26.md`, "Processes"; kayak's request,
//! `TODO.md` §92): each program in `programs/processes` says on its first
//! line what it gives, `;; => value`, or what its refusal or failure says,
//! `;; ! words`. Each is run every way FX-26 runs: lowered to Scheme, by the
//! evaluator written in FX-26, compiled to cellular code, and compiled to
//! native code form by form, as the REPL runs it; and the ones that give a
//! value, under schedules of many orders. Both checkers agree on each
//! (`tests/checker.rs`, `every_test_program`).

mod common;

use fixpt_engine::Backend;
use fixpt_fx26::session::{Fx26Session, NativeRun, Strategy};
use fixpt_heap::Value;
use fixpt_read::FileId;

/// The programs, and what each says it gives (`Ok`) or says (`Err`).
fn programs() -> Vec<(String, String, Result<String, String>)> {
    programs_in("processes")
}

/// Those of `programs/<dir>`.
fn programs_in(dir: &str) -> Vec<(String, String, Result<String, String>)> {
    let dir = format!("{}/tests/programs/{dir}", env!("CARGO_MANIFEST_DIR"));
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    names
        .into_iter()
        .map(|path| {
            let text = std::fs::read_to_string(&path).unwrap();
            let first = text.lines().next().unwrap_or("").to_string();
            let says = match (first.strip_prefix(";; => "), first.strip_prefix(";; ! ")) {
                (Some(v), _) => Ok(v.to_string()),
                (_, Some(w)) => Err(w.to_string()),
                _ => panic!("{}: its first line says nothing", path.display()),
            };
            (path.file_name().unwrap().to_string_lossy().to_string(), text, says)
        })
        .collect()
}

/// Whether `got`, a value or why there is none, is what `says` says.
fn as_said(says: &Result<String, String>, got: &Result<String, String>) -> bool {
    match (says, got) {
        (Ok(want), Ok(v)) => v == want,
        (Err(want), Err(e)) => e.contains(want.as_str()),
        _ => false,
    }
}

/// A program's last value, lowered and run on the bytecode engine, with
/// the scheduler taking its run queue in `seed`'s order.
fn lowered(text: &str, seed: Option<i64>) -> Result<String, String> {
    let mut s = Fx26Session::lowering(Backend::Bytecode).expect("starts");
    fixpt_runtime::sched::set_seed(&mut s.scheme.runtime_unrooted().heap, seed);
    match s.run_program(text) {
        Ok(r) => r,
        Err(e) => Err(String::from(e.message)),
    }
}

/// What the pieces written in FX-26 print, as a value or why not; or why
/// they could not run it, a program they could not parse.
fn printed(out: Result<String, fixpt_fx26::FxError>) -> Result<String, String> {
    let out = out.map_err(|e| String::from(e.message))?;
    match out.strip_prefix("!! ") {
        Some(e) => Err(e.to_string()),
        None => Ok(out),
    }
}

fn run_native(rt: &mut fixpt_runtime::Runtime, closure: Value, fuel: u64) -> NativeRun {
    fixpt_native::direct::with_machine(|m| match m.compile(&mut rt.heap, closure) {
        Err(why) => NativeRun::Declined(why),
        Ok(procs) => NativeRun::Ran(m.call(rt, procs[0].1, &[], fuel).map_err(|t| t.what)),
    })
    .unwrap_or_else(|e| NativeRun::Ran(Err(e)))
}

/// A program run form by form in the native convention, as the REPL runs
/// it: its last value, or the first error.
fn native(text: &str) -> Result<String, String> {
    // Where the native convention does not run, the program run lowered,
    // which every way must agree with anyway.
    if !fixpt_native::NATIVE_CONVENTION_AVAILABLE {
        return lowered(text, None);
    }
    let mut s = common::session();
    s.strategy = Strategy::Cellular;
    s.set_native_convention(true);
    s.native_runner = Some(run_native);
    s.native_compiler = Some(fixpt_native::direct::compile_closure);
    s.register_code = true;
    s.scheme.runtime_unrooted().call_native = Some(fixpt_native::direct::call_native);
    s.scheme.runtime_unrooted().adapt = Some(fixpt_native::direct::adapt);
    let forms = s.checking(|c| c.read_in(FileId(0), text)).map_err(|e| String::from(e.message))?;
    let mut last = Ok(String::new());
    for o in s.run_forms(&forms).map_err(|e| String::from(e.message))? {
        match o {
            Ok(o) => match o.value {
                Ok(Some(v)) => last = Ok(v),
                Ok(None) => {}
                Err(e) => return Err(e),
            },
            Err(e) => return Err(String::from(e.message)),
        }
    }
    last
}

/// Every program, every way it runs: as it says. A test for each way, so
/// that they run at once (`TODO.md` §167).
macro_rules! process_programs_do_as_they_say {
    ($($test:ident: $way:expr;)*) => {$(
        #[test]
        fn $test() {
            process_programs_do_as_they_say($way);
        }
    )*};
}

process_programs_do_as_they_say! {
    process_programs_do_as_they_say_lowered: "lowered";
    process_programs_do_as_they_say_evaluated: "evaluated";
    process_programs_do_as_they_say_compiled: "compiled";
}

// Native, the longest by far, a test for each shard of the programs.
common::sharded!(process_programs_do_as_they_say_native, process_programs_native);

fn process_programs_native(k: usize) {
    process_programs_in("native", common::shard(programs(), k));
}

fn process_programs_do_as_they_say(way: &str) {
    let all = programs();
    assert!(all.len() >= 12, "only {} programs", all.len());
    process_programs_in(way, all);
}

fn process_programs_in(way: &str, these: Vec<(String, String, Result<String, String>)>) {
    let mut wrong = Vec::new();
    for (name, text, says) in &these {
        let got = match way {
            "lowered" => lowered(text, None),
            "evaluated" => printed(common::with_own(|s| s.eval_with_own_evaluator(text))),
            "compiled" => printed(common::with_own(|s| s.compile_with_own_compiler(text))),
            "native" => native(text),
            _ => unreachable!("a way of the list"),
        };
        if !as_said(says, &got) {
            wrong.push(format!("{name}, {way}: says {says:?}, gives {got:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// Each program under twenty schedules, a test for each shard of the runs
// (`common::shard`), which nextest runs at once.
common::sharded!(answers_hold_under_any_schedule, schedules_shard);

/// What gives a value gives it whatever order the scheduler runs its tasks
/// in: `par`'s answer, the dataflow of I-cells, and messages each sent by
/// one sender, which arrive in the order sent. Of shard `k` of the runs, a
/// program under a seed each.
fn schedules_shard(k: usize) {
    let runs = programs().into_iter().filter(|(_, _, s)| s.is_ok()).flat_map(|p| (1..=20).map(move |seed| (p.clone(), seed)));
    let mut wrong = Vec::new();
    for ((name, text, says), seed) in common::shard(runs, k) {
        let got = lowered(&text, Some(seed * 7919));
        if !as_said(&says, &got) {
            wrong.push(format!("{name}, seed {seed}: gives {got:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A deadlock is an error, said, not a hang: the program waits on a cell
/// no task is left to fill.
#[test]
fn a_deadlock_is_an_error() {
    let text = "(define c (icell int @c) (make-icell))\n\
                (define w (addr int @w) (spawn (box int p) (icell-put! c (receive box))))\n\
                (icell-get c)";
    for got in [lowered(text, None), native(text)] {
        assert!(got.as_ref().is_err_and(|e| e.contains("a deadlock")), "{got:?}");
    }
}

/// A `pselect` takes its waker from every event once one has woken it: a
/// deadline passed over, 30 s away, is not slept for when the program then
/// deadlocks (`programs/processes/pselect-in-time.fx`, then a wait no task
/// can end). Nor is an I-cell's list of waiters kept growing.
#[test]
fn a_deadline_passed_over_is_not_waited_for() {
    let text = format!(
        "{}\n(define never (icell int @c) (make-icell))\n(icell-get never)",
        include_str!("programs/processes/pselect-in-time.fx")
    );
    for way in ["lowered", "native"] {
        let start = std::time::Instant::now();
        let got = if way == "lowered" { lowered(&text, None) } else { native(&text) };
        assert!(got.as_ref().is_err_and(|e| e.contains("a deadlock")), "{way}: {got:?}");
        assert!(start.elapsed() < std::time::Duration::from_secs(10), "{way}: slept {:?}", start.elapsed());
    }
}

/// Arrival order is a choice when two processes send to one mailbox: under
/// schedules of different orders, the receiver sees both. That is what
/// `nondet` says of a process that receives.
#[test]
fn arrival_order_varies_with_the_schedule() {
    let text = include_str!("programs/schedules/arrival-order.fx");
    let seen: std::collections::BTreeSet<String> = (1..=20).map(|seed| lowered(text, Some(seed * 104729)).expect("runs")).collect();
    assert_eq!(seen.into_iter().collect::<Vec<_>>(), vec!["(1 2)".to_string(), "(2 1)".to_string()]);
}

/// `par`'s interference relation (P5), cell by cell: a program of two
/// branches for each pair of effects on one region, which both checkers
/// accept, or refuse as interfering, as FX's table says (`processes.rs`,
/// `interference`). Two writes, a write against a read, a fill or an await,
/// two sends (which arrives first is a choice), and two I/O effects
/// interfere; a fill against an await is dataflow; allocation interferes
/// with nothing.
#[test]
fn the_interference_table_both_checkers() {
    use fixpt_fx26::Checker;
    let defs = "(define rx (ref int @x) (new 0))\n\
                (define cx (icell int @x) (make-icell))\n\
                (define ax (addr int @x) (spawn (box int p) (begin (receive box) #u)))\n";
    let effects = [
        ("read", "(get rx)"),
        ("write", "(set rx 1)"),
        ("alloc", "(the (ref int @x) (new 0))"),
        ("init", "(icell-put! cx 1)"),
        ("await", "(icell-get cx)"),
        ("send", "(send ax 1)"),
        ("io", "(write-out \"x\")"),
        ("flush", "(flush)"),
    ];
    let clash = |a: &str, b: &str| {
        let pair = |x: &str, y: &str| (a == x && b == y) || (a == y && b == x);
        pair("write", "write")
            || pair("write", "read")
            || pair("write", "init")
            || pair("write", "await")
            || pair("send", "send")
            || pair("io", "io")
    };
    let mut wrong = Vec::new();
    for (i, (a, ea)) in effects.iter().enumerate() {
        for (b, eb) in &effects[i..] {
            let program = format!("{defs}(par ((u (begin {ea} 0)) (v (begin {eb} 0))) (+ u v))\n");
            let rust = fixpt_fx26::compare::check_with_rust_checker(&mut Checker::new(), &program).map_err(|e| String::from(e.message));
            let ours = common::with_own(|s| s.check_with_own_checker(&program)).expect("parses").map_err(|e| String::from(e.message));
            let refused = |r: &Result<Vec<String>, String>| r.as_ref().err().is_some_and(|m| m.contains("interfere"));
            if refused(&rust) != clash(a, b) || refused(&ours) != clash(a, b) || rust.is_err() != ours.is_err() {
                wrong.push(format!("{a} against {b}: Rust {rust:?}, FX-26 {ours:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A trap in a process fails the form whose run it was in, as a trap in the
/// program would (a failure in any process ends the run); the next form
/// runs as ever, the scheduler begun again.
#[test]
fn a_process_that_fails_fails_the_run() {
    let text = include_str!("programs/schedules/process-fails.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let forms = s.checking(|c| c.read_in(FileId(0), text)).expect("reads");
    let outs: Vec<Result<Option<String>, String>> = forms.iter().map(|f| s.run(f).expect("checks").value).collect();
    assert!(outs[2].as_ref().is_err_and(|e| e.contains("an i-cell written twice")), "{outs:?}");
    assert_eq!(outs[3], Ok(Some("3".to_string())), "{outs:?}");
}

/// Preemption at fuel polls (`TODO.md` §92, Q2): a process that spins for
/// ever does not starve the others (`programs/preempt/`), each way that
/// preempts. Without it, the spinner, run first, keeps the thread, and the
/// program waits for ever.
#[test]
fn a_spinning_process_is_preempted() {
    let text = include_str!("programs/preempt/spinner.fx");
    let ways = [
        ("lowered", lowered(text, None)),
        ("evaluated", printed(common::with_own(|s| s.eval_with_own_evaluator(text)))),
        ("compiled", printed(common::with_own(|s| s.compile_with_own_compiler(text)))),
        ("native", native(text)),
    ];
    for (way, got) in ways {
        assert_eq!(got, Ok("42".to_string()), "{way}");
    }
}

// `attempt` (Heist's, `FIXPT-CHANGES.md` F1): a failure in a cancellable
// body is its on-failure's value, not the form's (`programs/attempt`),
// every way, and under schedules of many orders; a body that could be
// seen is refused by both checkers. A test for each shard of the
// programs (`common::sharded`).
common::sharded!(an_attempts_failure_is_its_on_failures_value, attempts_failure);

fn attempts_failure(k: usize) {
    let mut wrong = Vec::new();
    for (name, text, says) in &common::shard(programs_in("attempt"), k) {
        let ways = [
            ("lowered", lowered(text, None)),
            ("evaluated", printed(common::with_own_eval(|s| s.eval_with_own_evaluator(text)))),
            ("compiled", printed(common::with_own(|s| s.compile_with_own_compiler(text)))),
            ("native", native(text)),
        ];
        for (way, got) in ways {
            if !as_said(says, &got) {
                wrong.push(format!("{name}, {way}: says {says:?}, gives {got:?}"));
            }
        }
        if says.is_ok() {
            for seed in 1..=10 {
                let got = lowered(text, Some(seed * 7919));
                if !as_said(says, &got) {
                    wrong.push(format!("{name}, seed {seed}: gives {got:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// Monitors (`docs/fx26.md`, "Monitors"; kayak's request, `TODO.md` §94):
// a monitored process's failure is a message to its watcher, not the
// form's (`programs/monitors`), every way, and under schedules of many
// orders. A test for each shard of the programs (`common::sharded`).
common::sharded!(a_monitored_process_failure_is_a_message, monitored_failure);

fn monitored_failure(k: usize) {
    let mut wrong = Vec::new();
    for (name, text, says) in &common::shard(programs_in("monitors"), k) {
        let ways = [
            ("lowered", lowered(text, None)),
            ("evaluated", printed(common::with_own(|s| s.eval_with_own_evaluator(text)))),
            ("compiled", printed(common::with_own(|s| s.compile_with_own_compiler(text)))),
            ("native", native(text)),
        ];
        for (way, got) in ways {
            if !as_said(says, &got) {
                wrong.push(format!("{name}, {way}: says {says:?}, gives {got:?}"));
            }
        }
        if says.is_ok() {
            for seed in 1..=10 {
                let got = lowered(text, Some(seed * 7919));
                if !as_said(says, &got) {
                    wrong.push(format!("{name}, seed {seed}: gives {got:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
