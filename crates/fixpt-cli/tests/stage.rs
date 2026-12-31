//! `stage` (`docs/research/eval.md`), as `fixpt run` performs it: code a
//! program gives as a datum, checked against a module's type, an effect
//! and a type as the program runs, and made a procedure, or refused with a
//! value saying why and where (`programs/stage/`), on every machine: those
//! that compile with the compilers written in FX-26, the lowering's
//! (`rs-scheme-vm`, the code checked and lowered by the Rust front end, and
//! given Scheme's `eval`), and the evaluator's (`fx-ast-eval`, the code
//! checked by the checker written in Rust and run by the evaluator).
use std::process::{Command, Stdio};

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// The machines: the lowering's, the evaluator's, cellular words,
/// interpreted and compiled, register code, and native code where it runs.
const STAGING: &[&str] = &[
    "rs-scheme-vm",
    "fx-ast-eval",
    "fx-cells-rsinterp",
    "fx-cells-asminterp",
    "fx-cells-rsjit-cellcc",
    "fx-cells-fxjit-cellcc",
    "fx-regs-rsjit-cellcc",
    "fx-regs-fxjit-cellcc",
    "fx-cells-rsinterp-nativecc",
    "fx-regs-rsjit-nativecc",
    "fx-regs-fxjit-nativecc",
];

/// `program` run on `machine`: its status, standard output and error.
fn run(machine: &'static str, program: &str) -> (Option<i32>, String, String) {
    run_sliced(machine, program, None)
}

/// The same, at time slices of `slice` polls, if given (`FIXPT_SLICE`).
fn run_sliced(machine: &'static str, program: &str, slice: Option<u32>) -> (Option<i32>, String, String) {
    let path = format!("{}/tests/programs/stage/{program}", env!("CARGO_MANIFEST_DIR"));
    let mut cmd = Command::new(FIXPT);
    if let Some(n) = slice {
        cmd.env("FIXPT_SLICE", n.to_string());
    }
    let out = cmd.args(["--fx26-machine", machine, "run", &path]).stdin(Stdio::null()).output().expect("runs");
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// Whether `machine` runs here: the native convention's only where it
/// does, and a machine of machine code only where there is one.
fn runs_here(machine: &str) -> bool {
    let native = machine.ends_with("nativecc") && machine != "fx-cells-rsinterp-nativecc";
    let code = machine.contains("jit") || machine.contains("asm");
    (!native || fixpt_native::NATIVE_CONVENTION_AVAILABLE) && (!code || fixpt_native::CELLULAR_AVAILABLE)
}

const STAGED: &str = "42
43
refused 6 10: argument 1 is a string, where a int is expected
refused 6 7: unbound variable `z`
refused 0 20: a (subr pure () int) is expected here, and this is a (subr (io stdout) () int)
  beyond what is expected, it has (io stdout)
refused 1 7: unbound variable `define`
made
said
111111111111111111111111111111
84
";

#[test]
fn code_is_staged_or_refused() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "stage.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), STAGED), "{m}: {err}");
    }
}

/// A stage's and a session step's effect named: a `with`'s name, and a
/// `select` of a module's effect, each the module's effect (Heist's,
/// `TODO.md` §211, 2), held to as one written out is.
#[test]
fn a_stages_effect_may_be_a_modules() {
    let want = "11\n12\nrefused: a (subr (maxeff (read @heap) spin) () int) is expected here, and this is a (subr (io stdout) () int)\n  beyond what is expected, it has (io stdout)\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "named-effect.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// A session's steps name its module's types and effects (Heist's,
/// `TODO.md` §211, 3): a type it describes, a description function, an
/// effect, and a type it keeps abstract, which stays so.
#[test]
fn a_sessions_steps_name_its_modules_types() {
    let want = "4\ndefined g\n7\n2\ndefined h\nrefused: a (subr pure () int) is expected here, and this is a (subr (maxeff (read @heap) spin) () int)\n  \
                beyond what is expected, it has (maxeff (read @heap) spin)\n7\ndefined z\n7\nrefused: a stage-module..t is expected here, and this is a int\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-types.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// What a stage binds, refused or made, is gone for the next, though the
/// front end that checks them keeps the standard environment between
/// them (`check-staged`).
#[test]
fn a_stage_leaves_nothing_bound_for_the_next() {
    let want = "refused: argument 2 is a string, where a int is expected\nrefused: unbound variable `y`\n3\nrefused: unbound variable `y`\n\
                refused: a int is expected here, and this is a (moduleof (val x int) (val bump (subr pure (int) int)))\n42\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "kept.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// Staged code runs with what its checker found: a module's macro, and the
/// modules `extend` and `include` reshape (`checked-facts.fx`).
#[test]
fn staged_code_runs_with_what_its_checker_found() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "checked-facts.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "41\n321\n321\n"), "{m}: {err}");
    }
}

/// A session's steps run with what its checker found, on the evaluator as
/// it checked them (`session-checked-facts.fx`, `TODO.md` §346).
#[test]
fn session_steps_run_with_what_their_checker_found() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-checked-facts.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "41\n321\ndefined m\n321\n41\n"), "{m}: {err}");
    }
}

/// Staged code's module macros name the stage module's descriptions, each
/// with its kind, from the type it is checked as (`module-macro-kinds.fx`).
#[test]
fn staged_module_macros_name_the_modules_descriptions() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "module-macro-kinds.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "41\n3\n4\n5\n7\n8\n9\n"), "{m}: {err}");
    }
}

/// A stage against a module whose type names the program's own generative
/// types: the stage's checker makes each from the definition its rep
/// carries (`TODO.md` §206); refused, by text, before.
#[test]
fn a_stage_takes_the_programs_generative_types() {
    let want = "41\n6\nrefused: argument 1 is a int, where a id is expected\n10\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "generative.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// What staged code sees made of the modules a file is given, each
/// `include`d (`programs/stage/included/`): their names and types, none
/// restated, and an effect beyond the stage's refused.
#[test]
fn staged_code_sees_the_modules_included() {
    let want = "new 40\nrefused: a (subr spin ((select stage-module pt)) string) is expected here, and this is a (subr (io stdout) ((select stage-module pt)) string)\n  beyond what is expected, it has (io stdout)\nnew 40\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "included.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// Staged code that loads files (`programs/stage/loads.fx`): each a module
/// made afresh from the file's text as staging reads it, from the program's
/// directory or the one `stage-directory!` names, its own loads one module a
/// path within it; reading one is not the code's effect; a file not there
/// refused (`docs/research/eval.md`, "Decided (the user's, 2026-11-26)").
#[test]
fn staged_code_loads_files() {
    let want = "42\n10\n7\nrefused: cannot read `loads/missing.fx`: No such file or directory (os error 2)\n3\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "loads.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// A session's steps that load files (`programs/stage/session-loads.fx`):
/// each a module of the session's own, made as the step that first loads it
/// is checked, a later step's load of the path the same module (its types
/// the same), a definition's type naming its types; from the session's
/// directory, the program's until `session-directory!` says another.
#[test]
fn a_sessions_steps_load_files() {
    let want = "defined lib\n42\n4\nrefused: cannot read `loads/missing.fx`: No such file or directory (os error 2)\n9\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-loads.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// A session's step that loads a file refused, after 998 others
/// (`programs/stage/session-many-steps.fx`; `TODO.md` §366): the refusal
/// placed in the file. Before, on `rs-scheme-vm`, a session's texts were
/// numbered from 1 and its loads from 1001, so the text of the step's loads
/// and its first load were one, and placing the refusal never ended.
#[test]
fn a_session_of_many_steps_places_a_loads_refusal() {
    let want = "refused: in `loads/refused.fx`, 2:15: a int is expected here, and this is a string\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-many-steps.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// A session's macros (`programs/stage/session-macros.fx`): a
/// `define-syntax` step, pending, then committed, which the steps after
/// read with, a redefinition the new one after; and a file's macros,
/// imported from a module a step loaded, only those named; one naming its
/// file's value, which the FX-26 front end refused before (`TODO.md` §370):
/// the expander had the shapes of the globals a step's text names, not of
/// the file's hidden global its expansion opens. A malformed syntax step
/// refused when checked, on every machine (`TODO.md` §372): before, the
/// Rust front end's session read it only when it was committed.
#[test]
fn a_sessions_steps_define_syntax() {
    let want = "defined twice\n42\ndefined four\n6\ndefined twice\n20\ndefined kit\ndefined kit\n15\nrefused: unbound variable `unless-zero`\ndefined kv\ndefined kv\n5\nrefused: `(define-syntax name [signature] (syntax-rules [#:trailmarks (name …)] ((_ . pattern) template) …))`\nrefused: unbound variable `bad`\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-macros.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// A session's step that defines syntax defines nothing else
/// (`programs/stage/session-names.fx`, `TODO.md` §366): the program's own
/// `%syntax-0`, `%syntax-1` and `%import-1` kept, on every staging machine.
/// Before, each syntax step committed `(define %syntax-N #u)` too, over the
/// program's: "argument 1 is a unit, where a int is expected".
#[test]
fn a_sessions_syntax_step_defines_no_global() {
    let want = "defined %syntax-0\ndefined %syntax-1\ndefined %import-1\ndefined twice\ndefined kit\ndefined kit\n30\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-names.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// The names a stage's and a session's wrapping give the code's types are
/// the front end's own (`programs/stage/held-names.fx`, `TODO.md` §366):
/// the code's `%stage-type` and `%stage-result-type` unbound, the module's
/// `stage-module` the code's still; and a file's `¤k`, which the code
/// loads, read as the program's, on every staging machine. Before, the
/// first two were the stage's type and the session's, and the file's name
/// read as `¤¤¤k` in the type a trial wrote.
#[test]
fn a_wrappings_names_are_the_front_ends_own() {
    let want = "refused: `%stage-type` is not a type\n1\nrefused: `%stage-result-type` is not a type\ndefined kit\n5\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "held-names.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), want), "{m}: {err}");
    }
}

/// Staged code, and a session's step, that load a file using the
/// scheduler's forms (`programs/stage/attempting.fx`): `attempt` checked as
/// a program's load checks it, though the scheduler's module loaded under
/// it is the staging's own, its key marked (`TODO.md` §311).
#[test]
fn staged_loads_use_the_schedulers_forms() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "attempting.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "7\n7\n"), "{m}: {err}");
    }
}

/// Procedural macros where staging runs, inside a call-out from the
/// program's code (`programs/stage/procedural.fx`): a staged load of a file
/// that defines one, and a session's step that does, on every machine; in
/// the native convention the transformers' session one of a cellular front
/// end then, the thread's native machine held (`TODO.md` §312).
#[test]
fn procedural_macros_where_staging_runs() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "procedural.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "10\ndefined flip\n10\n"), "{m}: {err}");
    }
}

/// A process stages code while another runs, at tiny time slices: the
/// checker is not the program, and no poll in it switches to the program's
/// tasks (`TODO.md` §187: on native code, it ran them on a machine that
/// could not).
#[test]
fn a_process_stages_while_another_runs() {
    let runs: Vec<_> =
        STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run_sliced(m, "in-a-process.fx", Some(7))))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "210 4501507\n"), "{m}: {err}");
    }
}

/// Staged code changes the program's state through `m`: a reference it
/// holds, and a global one of its procedures names; the program sees both.
#[test]
fn staged_code_changes_what_the_module_reaches() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "state.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "made\n2 15\n"), "{m}: {err}");
    }
}

/// What `stage` refuses before the program runs, both checkers alike: a
/// module not given by its name, and what is not a module.
#[test]
fn a_module_is_named() {
    for (program, why) in [("unnamed.fx", "4:21: `stage` takes a module by its name"), ("not-a-module.fx", "4:21: `stage` takes a module, not a int")] {
        let path = format!("{}/tests/programs/stage/{program}", env!("CARGO_MANIFEST_DIR"));
        let out = Command::new(FIXPT).args(["check", &path]).output().expect("runs");
        let out = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
        assert!(out.contains(why) && out.contains("both checkers agree"), "{program}: {out}");
    }
}

/// The output of `programs/stage/session.fx` where a session is kept.
const SESSION: &str = "defined a
33
defined f
120
defined g
a: int to string, used by g
fresh
not defined: `a` is defined already, and the redefinition was refused
12
defined a
101
defined twice
3
not defined: the session changed since this definition was checked: check it again
refused: argument 2 is a string, where a int is expected
refused: argument 1 is a int, where a (oneof nil (pairof ? ? r)) is expected
defined a
refused: `g` is broken, since `a` was redefined (argument 2 is a string, where a int is expected): define it again to use it
";

/// Evidence (`docs/research/eval.md`, "Evidence"): `stage` within a
/// `plambda`, checked against its effect, type and region parameters as
/// they were instantiated, given their evidence; a session's steps too; a
/// bound standing for a larger effect.
/// Alike on every machine.
#[test]
fn staged_code_is_checked_against_what_a_variable_was_given() {
    for (program, want) in [("evidence.fx", EVIDENCE), ("evidence-region.fx", EVIDENCE_REGION), ("evidence-session.fx", EVIDENCE_SESSION), ("evidence-bound.fx", EVIDENCE_BOUND)] {
        let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, program)))).collect();
        for (m, t) in runs {
            let (status, out, err) = t.join().expect("ran");
            assert_eq!((status, out.as_str()), (Some(0), want), "{program} on {m}: {err}");
        }
    }
}

/// Evidence missing, a bound where its variable is taken, or in a list a
/// region variable names, and exact evidence made of a bound: each refused
/// as the program is checked, by either checker.
#[test]
fn staging_without_evidence_is_refused() {
    let refusals = [
        ("evidence-missing.fx", "a variable: give it its evidence, a `(effectrep e)`"),
        ("evidence-bound-taken.fx", "may stand only where less is safe"),
        ("evidence-bound-reify.fx", "makes exact evidence, so it is given exact evidence"),
        ("evidence-bound-region.fx", "a bound of `t`, which may be of less than `t` is"),
    ];
    for (program, said) in refusals {
        for m in ["rs-scheme-vm", "fx-cells-rsinterp"] {
            let (status, _, err) = run(m, program);
            assert_ne!(status, Some(0), "{program} on {m}");
            assert!(err.contains(said), "{program} on {m}: {err}");
        }
    }
}

const EVIDENCE: &str = "42
refused: a (subr pure () int) is expected here, and this is a (subr (io stdout) () int)
  beyond what is expected, it has (io stdout)
out
41
joined
41
82
text
refused: a string is expected here, and this is a int
";

const EVIDENCE_REGION: &str = "5
refused: a (subr (read %region-1) () int) is expected here, and this is a (subr (maxeff (read %region-1) (write %region-1)) () int)
  beyond what is expected, it has (write %region-1)
7
refused: a (subr (read @a) () int) is expected here, and this is a (subr (maxeff (read @a) (write @a)) () int)
  beyond what is expected, it has (write @a)
";

const EVIDENCE_BOUND: &str = "42
refused: a (subr pure () int) is expected here, and this is a (subr (io stdout) () int)
  beyond what is expected, it has (io stdout)
out
41
called
41
3
";

const EVIDENCE_SESSION: &str = "defined a
12
refused: a (subr pure () int) is expected here, and this is a (subr (io stdout) () int)
  beyond what is expected, it has (io stdout)
out
11
b
defined b
13
";

/// Sessions in the condition-raising style (`fx26:session-conditions.fx`):
/// a redefinition raised to the handler, which answers, refuses or
/// escapes; a fresh definition raising nothing. Alike on every machine.
#[test]
fn a_redefinition_is_raised_to_the_handler() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-conditions.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), RAISED), "{m}: {err}");
    }
}

const RAISED: &str = "defined a
11
redefines a: int to int
not defined: `a` is defined already, and the redefinition was refused
11
redefines a: int to int
defined a
30
escaped, redefining a
30
defined b
32
";

/// A commit's initializer runs as the program commits the definition, not
/// as it is checked: alike on every machine.
#[test]
fn a_commit_runs_as_the_program_calls_it() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "commit.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "checked\ninitializer\ndefined k\n"), "{m}: {err}");
    }
}

/// Staged code and the program's call each other in tail position on every
/// machine (Heist's request, `TODO.md` §201): a staged loop of a million
/// steps through a procedure of the program runs in constant space. On the
/// native-convention machines only if staged code is native code, as the
/// program's is: a call between native and cellular code is no tail call.
#[test]
fn a_staged_loop_through_the_programs_procedure_runs_in_constant_space() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "tail-across.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "42\n"), "{m}: {err}");
    }
}

/// A stage against a module a global seals, its abstract type read back by
/// the staged checker, on every machine (Heist's request, `TODO.md` §201).
#[test]
fn a_stage_against_a_sealed_module_is_checked() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "sealed.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), "2\n"), "{m}: {err}");
    }
}

/// Knots through a session's own globals refused as at the top level, at
/// their first definitions: a procedure kept in what a global holds that
/// reads any global, and a procedure that does (`Checker::no_reaching_itself`).
#[test]
fn a_session_refuses_knots_through_its_globals() {
    const WANT: &str = "refused: `tbl` keeps a procedure that reads `@globals`, so it could reach itself through a \
                        global: it must say `spin`, and it is a (subr (read @globals) () int)\nrefused: calling `g` may \
                        read any global, `g` too, so `g` may reach itself through a global: its type must say `spin`\n\
                        defined g\nrunning\n";
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session-knot.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), WANT), "{m}: {err}");
    }
}

/// A session (`docs/research/eval.md`, "Sessions"): forms checked in it, an
/// expression's procedure called, a definition committed as the program
/// decides; redefinitions
/// reported, refused, assigned, shadowing a host's name, and one whose
/// users run again, one broken; a pending one gone stale. Alike on every
/// machine.
#[test]
fn a_session_keeps_definitions() {
    let runs: Vec<_> = STAGING.iter().filter(|m| runs_here(m)).map(|m| (*m, std::thread::spawn(move || run(m, "session.fx")))).collect();
    for (m, t) in runs {
        let (status, out, err) = t.join().expect("ran");
        assert_eq!((status, out.as_str()), (Some(0), SESSION), "{m}: {err}");
    }
}

