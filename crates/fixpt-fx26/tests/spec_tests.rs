//! `fixpt test`'s runner (`fixpt_fx26::spec_tests`) over the specification
//! programs: a counterexample found for each that is false, and none for
//! the rest, so that a specification left open by the verifier because it
//! is false (`wrong-ensures.fx`) is told from one left open because it is
//! beyond the prover (`square.fx`). Those the checker refuses are not run.

use fixpt_engine::Backend;
use fixpt_fx26::session::Fx26Session;

/// The programs a counterexample shows false.
const FALSE: [&str; 26] = [
    "eq-lists.fx",
    "ghost-fails.fx",
    "harness-insert-wrong.fx",
    "held-array.fx",
    "held-pair.fx",
    "held-ref.fx",
    "ghost-empty.fx",
    "ghost-void.fx",
    "invariant-datatype-empty.fx",
    "invariant-datatype-other.fx",
    "invariant-datatype-redefined.fx",
    "invariant-datatype-wrong.fx",
    "invariant-empty.fx",
    "invariant-redefined.fx",
    "invariant-wrong.fx",
    "logic-bools-wrong.fx",
    "logic-harness-wrong.fx",
    "logic-nested-wrong.fx",
    "old-alias.fx",
    "old-wrong.fx",
    "redefined-logic.fx",
    "redefined-value.fx",
    "sealed-inc-wrong.fx",
    "logic-helper-names.fx",
    "wrong-ensures.fx",
    "wrong-requires.fx",
];

#[test]
fn specifications_tested_by_running() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/specs");
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    let mut wrong = Vec::new();
    for p in names {
        let text = std::fs::read_to_string(&p).unwrap();
        if text.starts_with("; Refused") {
            continue;
        }
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        let tested = fixpt_fx26::spec_tests::test_program(&mut s, &text, 100).unwrap_or_else(|e| panic!("{name}: {e}"));
        let found: Vec<String> = tested.iter().filter_map(|t| t.counterexample.as_ref().map(|c| format!("{}: {c}", t.name))).collect();
        eprintln!("{name}: {} tested, {}", tested.len(), if found.is_empty() { "no counterexample".to_string() } else { found.join("; ") });
        if found.is_empty() == FALSE.contains(&name.as_str()) {
            wrong.push(name);
        }
    }
    assert!(wrong.is_empty(), "counterexamples not as expected: {wrong:?}");
}

/// With an SMT solver (`fixpt_fx26::smt`; skipped without one), each VC the
/// verifier leaves open sorted (S2 of the note, its §8): `x * x ≥ 0`
/// proved; a specification shown false only of a program that is
/// (`FALSE`), and of those where a counterexample to the VC is one to the
/// program; the harness, true, not inductive, the call the proof took to
/// give what it does not named.
#[test]
fn open_obligations_sorted_by_a_solver() {
    if fixpt_fx26::smt::solver().is_none() {
        eprintln!("no SMT solver: skipped");
        return;
    }
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/specs");
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    let mut said = std::collections::BTreeMap::new();
    for p in names {
        let text = std::fs::read_to_string(&p).unwrap();
        if text.starts_with("; Refused") {
            continue;
        }
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        let (lines, _) = fixpt_fx26::verifying::report(&mut s.scheme, &text, Some(&name), Some(dir.into()), &[]).unwrap_or_else(|e| panic!("{name}: {e}"));
        said.insert(name, lines.join("\n"));
    }
    for (name, lines) in &said {
        assert!(!lines.contains(": false: ") || FALSE.contains(&name.as_str()), "{name} said false:\n{lines}");
    }
    let has = |name: &str, what: &str| said[name].contains(what);
    // Through a generative type's seal, by an abstraction function; a wrong
    // one's counterexample, a sealed value.
    assert!(has("sealed-inc.fx", "5 of 5 words verified"), "{}", said["sealed-inc.fx"]);
    assert!(has("sealed-purse.fx", "6 of 6 words verified"), "{}", said["sealed-purse.fx"]);
    assert!(has("sealed-inc-wrong.fx", "false: with c = (up 0), the result is 2"), "{}", said["sealed-inc-wrong.fx"]);
    // A logic function's helpers, each its own.
    let helpers = "logic-helper-names.fx";
    assert!(has(helpers, "`three`: verified") && has(helpers, "`one`: verified") && !has(helpers, "`wrong`: verified"), "{}", said[helpers]);
    // Between a global's definitions, and not across one.
    assert!(has("redefined-within.fx", "4 of 4 words verified"), "{}", said["redefined-within.fx"]);
    assert!(!has("redefined-value.fx", "1 of 1 words verified") && !has("redefined-logic.fx", "3 of 3 words verified"), "{said:?}");
    assert!(has("square.fx", "`square`: verified") && has("square.fx", "by the SMT solver"), "{}", said["square.fx"]);
    assert!(has("wrong-ensures.fx", "at wrong-ensures.fx:5:27, `x`: the ensures: false: with x = -1, the result is -1"), "{}", said["wrong-ensures.fx"]);
    assert!(has("wrong-requires.fx", "`(clamp x 0 5)`: the callee's requires: false: with x = 1, the requires of clamp does not hold"), "{}", said["wrong-requires.fx"]);
    let insert = "at harness-insert.fx:20:47, `(assert (sorted? (insert e xs)))`: `assert`'s requires: not proved, as the proof knows too little of a call. It holds for e = 0, xs = (the ints nil); but for all the proof knows, (sorted? (insert 0 (the ints nil))) could be #f, where it is #t.";
    assert!(has("harness-insert.fx", insert), "{}", said["harness-insert.fx"]);
    // Logic functions, defined for the solver (`smt_theory`): `insert`'s
    // inductive `ensures` proved; the one too weak to be, the recursive
    // call's value named; the wrong `insert` false, of lists the solver
    // found.
    assert!(has("logic-insert.fx", "`insert`: verified") && has("logic-insert.fx", "by the SMT solver"), "{}", said["logic-insert.fx"]);
    let weak = "not proved, as the proof knows too little of a call. It holds for e = ";
    assert!(has("logic-harness.fx", weak) && has("logic-harness.fx", "but for all the proof knows, (insert "), "{}", said["logic-harness.fx"]);
    assert!(has("logic-harness-wrong.fx", "the ensures: false: with e = ") && has("logic-harness-wrong.fx", "xs = (the ints (list "), "{}", said["logic-harness-wrong.fx"]);
    // Of lists of other sorts: of `bool`s, of lists of `int`s.
    for ok in ["logic-bools.fx", "logic-nested.fx"] {
        assert!(has(ok, "by the SMT solver") && !has(ok, "not verified"), "{}", said[ok]);
    }
    assert!(has("logic-bools-wrong.fx", "the ensures: false: with xs = (the bools (list #t))"), "{}", said["logic-bools-wrong.fx"]);
    assert!(has("logic-nested-wrong.fx", "the ensures: false: with xss = (the intss (list nil))"), "{}", said["logic-nested-wrong.fx"]);
}

/// `(tempest …)`'s code runs under `fixpt test`, where a history shows a
/// deposit of 4 kept as 5; and not in a build, which gives what it would
/// with none, wrong or not, in the same session after a test or another.
#[test]
fn tempest_code_runs_in_tests_alone() {
    let right = include_str!("programs/tempest/history.fx");
    let wrong = right.replace("(+ (get stash) n)", "(+ (get stash) (if (> n 3) 5 n))");
    assert_ne!(right, wrong);
    let found = |s: &mut Fx26Session, text: &str| -> Vec<String> {
        let tested = fixpt_fx26::spec_tests::test_program(s, text, 20).unwrap_or_else(|e| panic!("{e}"));
        tested.into_iter().filter_map(|t| t.counterexample).collect()
    };
    for (text, total, says) in [(right, "7", vec![]), (&wrong[..], "8", vec!["an `assert` does not hold".to_string()])] {
        let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(found(&mut s, text), says);
        // A build, after a test in one session, and before one in another.
        assert_eq!(s.run_program(text).expect("checks").as_deref(), Ok(total));
        let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(s.run_program(text).expect("checks").as_deref(), Ok(total));
        assert_eq!(found(&mut s, text), says);
    }
}

/// A specification that reads a test's own cell is tested. What one says of
/// ghost state is not, there being none in a run, and that is said; and
/// where its `requires` does, the procedure is not run at all.
#[test]
fn specifications_of_state_left_out() {
    let program = |region: &str, form: &str, clause: &str| {
        format!(
            "(define f (subr (maxeff (read @a) (write @a) (read {region}) (write {region})) ((x : (ref int @a)) (n : (ref int {region}))) unit {clause})
               (lambda (x n) (begin (set x 1) ({form} (set n (+ (get n) 1))))))"
        )
    };
    let counts = "(ensures r (and (= (new (get x)) 1) (= (new (get n)) (+ (old (get n)) 1))))";
    let run = |text: &str| {
        let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        let t = fixpt_fx26::spec_tests::test_program(&mut s, text, 20).unwrap_or_else(|e| panic!("{e}")).remove(0);
        (t.runs, t.ghost, t.counterexample.is_some())
    };
    assert_eq!(run(&program("@tempest", "tempest", counts)), (20, false, false));
    assert_eq!(run(&program("@tempest", "tempest", &counts.replace("1))))", "2))))"))), (1, false, true));
    assert_eq!(run(&program("@ghost", "ghost", counts)), (20, true, false));
    assert_eq!(run(&program("@ghost", "ghost", &counts.replace("(get x)) 1", "(get x)) 2"))), (1, true, true));
    assert_eq!(run(&program("@ghost", "ghost", "(requires (= (get n) 0)) (ensures r (= (new (get x)) 2))")), (0, true, false));
}

/// A module compiled to a `.fasl` has no `tempest` code in it, so a test
/// loads its source.
#[test]
fn a_test_reads_no_builds_code() {
    let dir = std::env::temp_dir().join(format!("fixpt-tempest-fasl-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("m.fx");
    std::fs::write(&file, "(define* f (subr pure ((n : int)) int) (lambda (n) (begin (tempest (assert (< n 3))) (+ n 1))))").unwrap();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    s.checker.base_dir = Some(dir.clone());
    s.compile_file(file.to_str().unwrap(), false).unwrap_or_else(|e| panic!("{e:?}"));
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    s.checker.base_dir = Some(dir.clone());
    let tested = fixpt_fx26::spec_tests::test_program(&mut s, "(define m (load-module \"m.fx\")) (with m (f 5))", 5);
    let made = file.with_extension("fasl").exists();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(made);
    assert_eq!(tested.expect("checks").iter().filter(|t| t.counterexample.is_some()).count(), 1);
}

/// No input drawn is a value that a type's invariant does not hold of, of a
/// type made of it too: `f` is run of counts alone.
#[test]
fn values_drawn_satisfy_their_invariants() {
    let program = include_str!("invariants-drawn.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let tested = fixpt_fx26::spec_tests::test_program(&mut s, program, 100).unwrap_or_else(|e| panic!("{e}"));
    let f = tested.iter().find(|t| t.name == "f").expect("tested");
    assert_eq!((f.runs, f.counterexample.as_deref()), (100, None));
    assert!(f.passed_over > 0 && f.passed_over < 100, "{f:?}");
}

/// Nor of a datatype's, one of its variants' invariants (`TODO.md` §362),
/// at any depth; and its trees are drawn, of more than one node.
#[test]
fn a_datatypes_values_drawn_satisfy_its_invariants() {
    let program = include_str!("invariant-datatype-drawn.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let tested = fixpt_fx26::spec_tests::test_program(&mut s, program, 100).unwrap_or_else(|e| panic!("{e}"));
    let f = tested.iter().find(|t| t.name == "f").expect("tested");
    assert_eq!((f.runs, f.counterexample.as_deref()), (100, None));
    assert!(f.passed_over > 0 && f.passed_over < 100, "{f:?}");
}

/// A program with a generative datatype (`TODO.md` §374) is tested as any.
#[test]
fn a_program_with_a_generative_datatype_is_tested() {
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let tested = fixpt_fx26::spec_tests::test_program(&mut s, include_str!("generative-datatype-tested.fx"), 100).unwrap_or_else(|e| panic!("{e}"));
    let twice = tested.iter().find(|t| t.name == "twice").expect("tested");
    assert!(twice.counterexample.is_some());
}
