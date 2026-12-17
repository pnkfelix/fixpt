//! A typed `match` whose binders are `,x` (`TODO.md` §319;
//! `programs/macros/match-quasi.fx`): its literals' syntax types and its
//! clauses' pattern variables narrowed by those before them, expanded and
//! run on each machine FX-26 runs on, each giving the same values.

use std::process::Command;

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// The machines: the stencils only where this build found a nightly
/// compiler and the native convention's where it is.
fn machines() -> Vec<&'static str> {
    let stencils = !fixpt_native::stencil::opt_levels().is_empty();
    [
        "rs-scheme-vm",
        "fx-ast-eval",
        "fx-cells-rsinterp",
        "fx-cells-rsinterp-nativecc",
        "fx-cells-asminterp",
        "fx-cells-rsjit-cellcc",
        "fx-cells-fxjit-cellcc",
        "fx-cells-stencils-cellcc",
        "fx-regs-rsjit-cellcc",
        "fx-regs-rsjit-nativecc",
        "fx-regs-fxjit-cellcc",
        "fx-regs-fxjit-nativecc",
    ]
    .into_iter()
    .filter(|m| stencils || !m.contains("stencils"))
    .filter(|m| fixpt_native::NATIVE_CONVENTION_AVAILABLE || !m.ends_with("nativecc"))
    .collect()
}

/// What `fixpt --machine machine eval` of program `NAME` says, each
/// line as far as its type: a definition's name and its ` :`, an
/// expression's `:` alone, a value whole.
fn values(machine: &str, name: &str) -> Vec<String> {
    let path = format!("{}/../fixpt-fx26/tests/programs/{name}", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(FIXPT).args(["--machine", machine, "eval", &path]).output().expect("fixpt runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    text.lines()
        .map(|l| match l.split_once(": ") {
            Some((name, _)) if name.is_empty() || name.ends_with(' ') => format!("{name}:"),
            _ => l.to_string(),
        })
        .collect()
}

#[test]
fn a_typed_match_runs_on_every_machine() {
    let want = ["d :", "none :", ":", "((1 2 3) () (1 mul (2 3)) (3) (outer 1 (mul 2 3)) (x) (ok))"];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "macros/match-quasi.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}
