//! `--cost-predictions lint|strict` (`docs/research/cost-predictions.md` §3;
//! `TODO.md` §366, step 3): the sites of the file given with no prediction,
//! listed and the program run, or refused, on `run` and `eval` alike. The
//! sites themselves are `fixpt-fx26`'s golden test, `tests/cost_predictions.rs`.
use std::process::Command;

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

fn run(args: &[&str]) -> (bool, String, String) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixpt-fx26/tests/programs/predict");
    let out = Command::new(FIXPT).args(args).current_dir(dir).env("FIXPT_NO_FASL", "1").output().expect("runs");
    (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

const FIRST: &str = "lint-cases.fx:8:10: no cost prediction: loop `sum-from`, over its parameter `xs`";
const COUNT: &str = "lint-cases.fx: 9 sites without a cost prediction";

#[test]
fn lint_lists_and_runs() {
    for cmd in ["run", "eval"] {
        let (ok, out, err) = run(&["--machine", "rs-scheme-vm", "--cost-predictions", "lint", cmd, "lint-cases.fx"]);
        assert!(ok, "{cmd}: {err}");
        assert!(err.contains(FIRST) && err.contains(COUNT), "{cmd}: {err}");
        assert!(!err.contains("fixpt: lint-cases"), "{cmd}: {err}");
        if cmd == "eval" {
            assert!(out.trim_end().ends_with("10"), "{cmd}: {out}");
        }
    }
}

#[test]
fn strict_refuses() {
    let (ok, out, err) = run(&["--machine", "rs-scheme-vm", "--cost-predictions=strict", "eval", "lint-cases.fx"]);
    assert!(!ok, "{out}{err}");
    assert!(err.contains(&format!("fixpt: {FIRST}")) && err.contains(COUNT), "{err}");
    assert!(!out.contains("10"), "{out}");
}

#[test]
fn neither_says_nothing() {
    let (ok, _, err) = run(&["--machine", "rs-scheme-vm", "eval", "lint-cases.fx"]);
    assert!(ok && !err.contains("cost prediction"), "{err}");
    let (ok, _, err) = run(&["--cost-predictions", "some", "eval", "lint-cases.fx"]);
    assert!(!ok && err.contains("takes `lint` or `strict`"), "{err}");
}
