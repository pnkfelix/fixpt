//! Redefinition at the REPL: a global's uses always refer to what it is
//! now, as in Larceny; a redefinition every use can take changes only the
//! value; one they cannot runs its users again, breaking those that no
//! longer check, or, as the driver decides, is refused (`Fx26Session::run`,
//! `Redefine`).

use fixpt_engine::Backend;
use fixpt_fx26::session::{Fx26Session, Redefine, Strategy};
use fixpt_read::FileId;

/// Each form's value, or its error, and what the REPL said about it.
fn run(s: &mut Fx26Session, text: &str) -> Vec<String> {
    let forms = s.checking(|c| c.read_in(FileId(0), text)).expect("reads");
    forms
        .iter()
        .map(|f| match s.run(f) {
            Ok(out) => format!("{}{}", out.printed, out.value.map(|v| v.unwrap_or_default()).unwrap_or_else(|e| format!("!! {e}"))),
            Err(e) => format!("error: {}", e.message),
        })
        .collect()
}

fn session() -> Fx26Session {
    Fx26Session::with_backend(Backend::Bytecode).expect("starts")
}

/// A redefinition of a type its users can take (a subtype of the old)
/// keeps the global: every use sees the new value, before and after.
#[test]
fn a_compatible_redefinition_is_seen_by_every_use() {
    let mut s = session();
    let out = run(&mut s, include_str!("programs/redefine/compatible.fx"));
    assert_eq!(out[2], "4");
    assert!(out[3].contains("redefined: every use sees the new one"), "{out:?}");
    assert_eq!(out[4], "202");
}

/// One they cannot take: those that still check run again; the others are
/// broken, and say so when used, until they are defined again.
#[test]
fn an_incompatible_redefinition_runs_its_users_again_or_breaks_them() {
    let mut s = session();
    let out = run(&mut s, include_str!("programs/redefine/incompatible.fx"));
    assert!(out[3].contains("run again, as they use it: `p`") && out[3].contains("broken until defined again: `m`"), "{out:?}");
    assert!(out[4].contains("`m` is broken, since `n` was redefined"), "{out:?}");
    assert_eq!(out[5], "#t");
    assert_eq!(out[7], "4", "defined again, `m` works: {out:?}");
}

/// A name defined already becomes a new type's conversion or constructor:
/// the check that asks first what the redefinition breaks leaves the name
/// its sight of the inside of its type (`Checker::put_back`).
#[test]
fn a_name_defined_already_becomes_a_conversion_or_a_constructor() {
    let mut s = session();
    let out = run(&mut s, "(define up int 1)\n(define-generative m int #:seal up #:unseal down)\n(down (up 5))");
    assert_eq!(out.last().expect("run"), "5", "{out:?}");
    let mut s = session();
    let out = run(&mut s, "(define leaf int 1)\n(define-datatype t #:generative (leaf int))\n(tagcase (leaf 7) (leaf (n) n))");
    assert_eq!(out.last().expect("run"), "7", "{out:?}");
}

/// A value kept as it was is bound: `(let ((n n)) …)` reads `n` once,
/// when the definition runs. Told to refuse, nothing changes.
#[test]
fn keeping_a_value_and_refusing() {
    let mut s = session();
    let out = run(&mut s, "(define n int 5)\n(define m int (let ((n n)) (+ n 1)))\n(define n int 50)\nm");
    assert_eq!(out[3], "6", "`m` ran once, and is not run again: {out:?}");
    let mut s = session();
    run(&mut s, "(define n int 5)\n(define m int (+ n 1))\n");
    s.next_redefine = Some(Redefine::Refuse);
    let out = run(&mut s, "(define n string \"five\")\nn\nm");
    assert!(out[0].starts_with("error: `n` not redefined: it would break `m`"), "{out:?}");
    assert_eq!(out[1..], ["5", "6"]);
}

/// The same through the pieces written in FX-26, each form compiled alone
/// against the globals' cells.
#[test]
fn the_same_compiled() {
    let mut s = session();
    s.strategy = Strategy::Cellular;
    let out = run(&mut s, include_str!("programs/redefine/compatible.fx"));
    assert_eq!(out[4], "202", "{out:?}");
    let out = run(&mut s, "(define f (subr pure (string) int) (lambda (s) (string-length s)))\n(g 1)\n(f \"abc\")");
    assert!(out[0].contains("broken until defined again: `g`"), "{out:?}");
    assert!(out[1].contains("`g` is broken"), "{out:?}");
    assert_eq!(out[2], "3", "{out:?}");
}

/// A generative type's conversion defined again is a new global, whatever
/// its type: what used it, checked and compiled as the identity, is checked
/// and compiled again (`soundness-findings.md`, A6). Form by form as at the
/// REPL, and as a whole program, whose definition of the name is not taken
/// for the reader's.
#[test]
fn a_conversion_defined_again_is_a_new_global() {
    let program = include_str!("programs/redefine/conversion.fx");
    let before_use = "(define-generative g int #:seal up #:unseal down)\n(define down (subr pure (g) int) (lambda (x) 7))\n(down (up 1))";
    for strategy in [Strategy::Evaluate, Strategy::Cellular, Strategy::Lower] {
        for text in [program, before_use] {
            let mut s = session();
            s.strategy = strategy;
            let out = run(&mut s, text);
            assert!(out.last().expect("run").ends_with('7'), "form by form, {strategy:?}: {out:?}");
            let mut s = session();
            s.strategy = strategy;
            assert_eq!(s.run_program(text).expect("checks").as_deref(), Ok("7"), "as a program, {strategy:?}");
        }
    }
    let out = run(&mut session(), include_str!("programs/redefine/conversion-loop.fx"));
    assert!(out.last().expect("run").contains("`loop` is broken, since `down` was redefined"), "{out:?}");
    let out = run(&mut session(), include_str!("programs/redefine/conversion-loop-after.fx"));
    assert!(out.iter().any(|o| o.contains("beyond what is expected, it has spin")), "{out:?}");
}

/// A generative type whose representation is what a module's type gives,
/// `(select m t)`: declared ahead of the module, its conversions defined at
/// their place, once it is bound; as a program, and form by form.
#[test]
fn a_generative_type_over_a_modules_type_runs() {
    let program = include_str!("programs/generative/of-select.fx");
    for strategy in [Strategy::Evaluate, Strategy::Cellular, Strategy::Lower] {
        let mut s = session();
        s.strategy = strategy;
        assert_eq!(s.run_program(program).expect("checks").as_deref(), Ok("19"), "as a program, {strategy:?}");
        let mut s = session();
        s.strategy = strategy;
        let out = run(&mut s, program);
        assert!(out.last().expect("run").ends_with("19"), "form by form, {strategy:?}: {out:?}");
    }
}

/// A redefinition that reaches itself through a procedure kept as it was
/// is refused: calling it reads `f`, since calling the kept `h` does, and
/// it does not say `spin` (`Checker::no_reaching_itself`).
#[test]
fn a_knot_through_a_kept_procedure_is_refused() {
    let mut s = session();
    let out = run(&mut s, include_str!("programs/redefine/knot-kept.fx"));
    assert!(out[2].contains("calling `f` reads `f`, so `f` may reach itself through a global"), "{out:?}");
}

/// Landin's knot through a global that holds a procedure without being one
/// (a product's field, a module's value): refused where a procedure kept in
/// the global may read it, unless it says `spin`.
#[test]
fn a_knot_through_a_procedure_a_global_holds_is_refused() {
    let held = "keeps a procedure that reads";
    let out = run(&mut session(), include_str!("programs/redefine/knot-held.fx"));
    assert!(out[1].contains(&format!("`tbl` {held} `@globals`")), "{out:?}");
    let out = run(&mut session(), include_str!("programs/redefine/knot-held-precise.fx"));
    assert!(out[1].contains(&format!("`tbl` {held} `tbl`")), "{out:?}");
    let out = run(&mut session(), include_str!("programs/redefine/knot-held-module.fx"));
    assert!(out[1].contains(&format!("`m` {held} `m`")), "{out:?}");
    let out = run(&mut session(), include_str!("programs/redefine/knot-held-spin.fx"));
    assert!(out.iter().all(|o| !o.starts_with("error:")), "{out:?}");
}

/// A global whose module has abstract types names them for its binding
/// (`a..t`, `mid.a..t`), so a module defined there again, its type
/// written alike, is never assigned: what used the old is checked and
/// defined again over the new (`one`, `use`), interpreted and compiled.
/// With re-runs waiting, `use` keeps the old global, and the old `zero`.
/// Assigned, `use` gave the new `string` reader the old `int`.
#[test]
fn a_module_with_abstract_types_is_never_assigned() {
    for text in [include_str!("programs/redefine/module-abstract.fx"), include_str!("programs/redefine/module-abstract-path.fx")] {
        for strategy in [None, Some(Strategy::Cellular)] {
            let mut s = session();
            if let Some(k) = strategy {
                s.strategy = k;
            }
            let out = run(&mut s, text);
            assert!(out.iter().any(|o| o.contains("run again, as they use it")), "{out:?}");
            assert_eq!(out.last().map(String::as_str), Some("5"), "{out:?}");
        }
        let mut s = session();
        s.set_defer_reruns(true);
        let out = run(&mut s, text);
        assert_eq!(out.last().map(String::as_str), Some("0"), "`use` keeps the old global: {out:?}");
    }
}

/// A knot through a kept procedure's effect variable: its instantiation
/// carries what the procedure given reads, so the knot shows in a read.
#[test]
fn a_knot_through_an_effect_variable_is_refused() {
    let out = run(&mut session(), include_str!("programs/redefine/knot-effect-var.fx"));
    assert!(out[3].contains("calling `f` reads `f`, so `f` may reach itself through a global"), "{out:?}");
    let out = run(&mut session(), include_str!("programs/redefine/knot-effect-var-any.fx"));
    assert!(out[2].contains("calling `g` may read any global, `g` too"), "{out:?}");
}

/// Redefining a procedure over and over at the REPL, as reloading a file
/// does, compiled to native code as `fixpt --machine
/// fx-regs-rsjit-nativecc` runs it:
/// what the old definitions made dies. Neither the session's explicit roots
/// (handles a form made and kept) nor the live words (the compiler written
/// in FX-26 keeping every lambda made, or every global ever made for a
/// name) grow with the number of redefinitions.
#[test]
#[cfg_attr(not(any(target_arch = "aarch64", target_arch = "x86_64")), ignore = "runs arm64 or x86_64 machine code")]
fn redefining_lets_the_old_definitions_die() {
    use fixpt_heap::{SroKind, layout::cellular::KIND};
    let mut s = session();
    s.strategy = Strategy::Cellular;
    s.scheme.runtime_unrooted().run_word = Some(fixpt_native::cellular::run_word_registers);
    s.scheme.runtime_unrooted().front_end_run_word = Some(fixpt_native::cellular::run_word_registers);
    s.front_end_compiled = true;
    s.set_native_convention(true);
    s.native_runner = Some(run_native);
    s.native_compiler = Some(fixpt_native::direct::compile_closure);
    s.register_code = true;
    s.scheme.runtime_unrooted().call_native = Some(fixpt_native::direct::call_native);
    s.scheme.runtime_unrooted().adapt = Some(fixpt_native::direct::adapt);
    let text = "(define f (subr pure (int) (subr pure (int) int)) (lambda (x) (lambda (y) (+ x y))))\n((f 1) 2)\n";
    let mut seen = Vec::new();
    for round in 0..24 {
        let out = run(&mut s, text);
        assert_eq!(out.last().map(|o| o.ends_with('3')), Some(true), "round {round}: {out:?}");
        let rt = s.scheme.runtime_unrooted();
        rt.heap.collect(&mut []);
        let words = rt.heap.sro(SroKind::Kind(KIND), None, &[]).len();
        seen.push((rt.heap.root_count(), words));
    }
    // After the first few rounds (the front end compiled, the standard
    // procedures used), nothing grows.
    let settled = seen[8];
    assert!(seen[8..].iter().all(|x| *x == settled), "roots and live words, round by round: {seen:?}");
}

/// A session in the native convention, as `fixpt --fx26-machine
/// fx-regs-rsjit-nativecc` runs one.
fn native_session() -> Fx26Session {
    let mut s = session();
    s.strategy = Strategy::Cellular;
    s.scheme.runtime_unrooted().run_word = Some(fixpt_native::cellular::run_word_registers);
    s.scheme.runtime_unrooted().front_end_run_word = Some(fixpt_native::cellular::run_word_registers);
    s.front_end_compiled = true;
    s.set_native_convention(true);
    s.native_runner = Some(run_native);
    s.native_compiler = Some(fixpt_native::direct::compile_closure);
    s.register_code = true;
    s.scheme.runtime_unrooted().call_native = Some(fixpt_native::direct::call_native);
    s.scheme.runtime_unrooted().adapt = Some(fixpt_native::direct::adapt);
    s
}

/// In the native convention, a redefinition that breaks what its own body
/// calls (the new `f` calls `h`, which it breaks) is defined, as on every
/// other machine: the definition is checked, then its value again as an
/// expression, and that second check sees `h` as the first did (the
/// breaks held, `check-hold-breaks!`); `h` is broken after, until
/// defined again (the system76 team's report, 2026-10-12).
#[test]
fn a_redefinition_breaking_what_it_calls_natively() {
    let mut s = native_session();
    let out = run(&mut s, include_str!("programs/redefine/knot-spin.fx"));
    assert!(out[2].contains("broken until defined again: `h`") && !out[2].contains("!!"), "{out:?}");
    assert!(out[3].contains("run again, as they use it: `f`") && !out[3].contains("!!"), "{out:?}");
    let mut s = native_session();
    let out = run(&mut s, &format!("{}(h 1)\n", &include_str!("programs/redefine/knot-spin.fx")[..]
        .lines().take(5).map(|l| format!("{l}\n")).collect::<String>()));
    assert!(out[3].contains("`h` is broken, since `f` was redefined"), "{out:?}");
}

fn run_native(rt: &mut fixpt_runtime::Runtime, closure: fixpt_heap::Value, fuel: u64) -> fixpt_fx26::session::NativeRun {
    use fixpt_fx26::session::NativeRun;
    fixpt_native::direct::with_machine(|m| match m.compile(&mut rt.heap, closure) {
        Err(why) => NativeRun::Declined(why),
        Ok(procs) => NativeRun::Ran(m.call(rt, procs[0].1, &[], fuel).map_err(|t| t.what)),
    })
    .unwrap_or_else(|e| NativeRun::Ran(Err(e)))
}

/// With re-runs waiting, as at the REPL (TODO §29), compiled: `g` keeps
/// the old `f` and is out of date, not run again by the compiler written
/// in FX-26; `,rerun-outdated` runs it, once `f` takes an int again.
#[test]
fn reruns_wait_when_asked_compiled() {
    let mut s = session();
    s.strategy = Strategy::Cellular;
    s.set_defer_reruns(true);
    let out = run(&mut s, "(define f (subr pure (int) int) (lambda (n) (+ n 1)))\n(define* g (subr pure (int) int) (lambda (n) (f n)))\n(define f (subr pure (string) int) (lambda (s) (string-length s)))\n(g 1)");
    assert!(!out[2].contains("run again") && !out[2].contains("broken"), "{out:?}");
    assert_eq!(out[3], "2", "`g` keeps the old `f`: {out:?}");
    assert_eq!(s.outdated(), vec![(vec!["g".to_string()], vec!["f".to_string()])]);
    let again = s.rerun_outdated();
    assert!(again.len() == 1 && again[0].1.is_err(), "`g` does not check against the new `f`");
    assert_eq!(s.outdated().len(), 1, "and stays out of date");
    let out = run(&mut s, "(define f (subr pure (int) int) (lambda (n) (* n 100)))\n(g 1)");
    assert_eq!(out[1], "2", "still the old `f`: {out:?}");
    let again = s.rerun_outdated();
    assert!(again.len() == 1 && again[0].1.is_ok(), "{:?}", again.iter().map(|(n, o)| (n, o.as_ref().err().map(|e| &e.message))).collect::<Vec<_>>());
    assert!(s.outdated().is_empty());
    assert_eq!(run(&mut s, "(g 1)"), ["100"]);
}

/// A definition that fails as it runs gives its global no value: its name
/// is broken in both checkers until defined again, and what uses it is not
/// run again, broken too (`TODO.md` §349: a native procedure's read of the
/// global crashed). Lowered (the Rust checker) and compiled (both).
#[test]
fn a_definition_that_failed_breaks_its_name() {
    for strategy in [Strategy::Lower, Strategy::Cellular] {
        let mut s = session();
        s.strategy = strategy;
        let out = run(&mut s, include_str!("programs/redefine/failed.fx"));
        let said = |i: usize, what: &str| assert!(out[i].contains(what), "{strategy:?}, {i}: {out:?}");
        said(3, "!! no x");
        said(3, "broken until defined again: `y` (not run: it failed)");
        assert!(!out[3].contains("run again"), "{strategy:?}: {out:?}");
        said(4, "`x` is broken, as its definition failed when it ran: define it again");
        said(5, "`y` is broken, as it was not run: a definition it needs failed");
        said(6, "run again, as they use it: `y`");
        assert_eq!(out[7..], ["9", "6"], "{strategy:?}: defined again, both work");
    }
}
