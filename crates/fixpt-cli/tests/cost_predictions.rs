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

/// Check mode's standard error, golden in `predict/check/NAME.txt`
/// (`FIXPT_BLESS=1` rewrites it); the run must succeed.
fn check_golden(name: &str, args: &[&str]) {
    let (ok, out, err) = run(args);
    assert!(ok, "{out}{err}");
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixpt-fx26/tests/programs/predict/check/").to_owned() + name + ".txt";
    if std::env::var_os("FIXPT_BLESS").is_some() {
        std::fs::write(&file, &err).expect("writes the golden");
    }
    let want = std::fs::read_to_string(&file).unwrap_or_default();
    assert_eq!(err, want, "{name}: standard error differs from {file}");
}

/// The demo (`docs/research/cost-predictions.md` §5): A and B quiet through
/// 256 and each reported once at 512, blaming `dedup-a` and `dedup-b`'s
/// call; D, `total-of`'s list counted two procedures down, by `sum-from`;
/// C reported as `go` walks `xs`, blaming the top-level call.
#[test]
fn check_mode_demo() {
    check_golden("dedup", &["--machine", "rs-scheme-vm", "--check-cost-predictions", "run", "dedup.fx"]);
}

/// A loop past a bound in terms of an exact size, a walking call, an
/// undecided comparison, a level measured by a helper's walking operation,
/// a list a loop carries uncounted, `equal?` counted as far as it
/// compared, and a mapping's count; at k = 3 the smaller ones are within
/// their slack.
#[test]
fn check_mode_cases() {
    check_golden("check-cases.k1", &["--machine", "rs-scheme-vm", "--check-cost-predictions", "eval", "check-cases.fx"]);
    check_golden("check-cases.k3", &["--machine", "rs-scheme-vm", "--check-cost-predictions", "--cost-prediction-bits", "3", "eval", "check-cases.fx"]);
}

/// By fuel: each predicted loop's own steps against 32 per unit of its
/// bound; the loop scanning the whole list in each iteration is reported,
/// the one whose scan states its own prediction is not.
#[test]
fn check_mode_by_fuel() {
    check_golden("fuel-cases", &["--machine", "rs-scheme-vm", "--check-cost-predictions", "--cost-prediction-fuel", "32", "eval", "fuel-cases.fx"]);
    let (ok, _, err) = run(&["--machine", "rs-scheme-vm", "--cost-prediction-fuel", "32", "eval", "fuel-cases.fx"]);
    assert!(!ok && err.contains("goes with --check-cost-predictions"), "{err}");
    let (ok, _, err) = run(&["--machine", "rs-scheme-vm", "--check-cost-predictions", "--cost-prediction-fuel", "0", "eval", "fuel-cases.fx"]);
    assert!(!ok && err.contains("at least 1"), "{err}");
}

/// Off, nothing: no report and no summary.
#[test]
fn check_mode_off_says_nothing() {
    let (ok, out, err) = run(&["--machine", "rs-scheme-vm", "eval", "check-cases.fx"]);
    assert!(ok && !err.contains("cost prediction"), "{out}{err}");
    assert!(out.contains("1600") && out.contains("40") && out.contains("100"), "{out}");
}

#[test]
fn check_mode_refusals() {
    let (ok, _, err) = run(&["--check-cost-predictions", "eval", "check-cases.fx"]);
    assert!(!ok && err.contains("rs-scheme-vm"), "{err}");
    let (ok, _, err) = run(&["--machine", "rs-scheme-vm", "--cost-prediction-bits", "3", "eval", "check-cases.fx"]);
    assert!(!ok && err.contains("--check-cost-predictions"), "{err}");
}
