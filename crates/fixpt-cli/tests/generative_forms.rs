//! A `define-generative` run form by form, as `fixpt eval` of an expression
//! and the REPL run a program (`TODO.md` §271): its conversions, which the
//! front end written in FX-26 makes of the form itself, are not checked
//! again apart from it, where they would not see inside the type. On each
//! machine FX-26 runs on.

use std::process::Command;

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// The machines, the stencils only where this build found a nightly
/// compiler, the native convention only where it runs.
fn machines() -> Vec<&'static str> {
    let stencils = !fixpt_native::stencil::opt_levels().is_empty();
    [
        "rs-scheme-vm",
        "fx-ast-eval",
        "fx-cells-rsinterp",
        "fx-cells-asminterp",
        "fx-cells-rsjit-cellcc",
        "fx-cells-fxjit-cellcc",
        "fx-cells-stencils-cellcc",
        "fx-regs-rsjit-cellcc",
        "fx-regs-fxjit-cellcc",
        "fx-regs-rsjit-nativecc",
        "fx-regs-fxjit-nativecc",
    ]
    .into_iter()
    .filter(|m| stencils || !m.contains("stencils"))
    .filter(|m| fixpt_native::NATIVE_CONVENTION_AVAILABLE || !m.ends_with("nativecc"))
    .collect()
}

#[test]
fn a_generative_type_run_form_by_form() {
    let text = "(define-generative meters int #:seal up-meters #:unseal down-meters) (define d meters (up-meters 5)) (down-meters d)";
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| (m, std::thread::spawn(move || Command::new(FIXPT).args(["--fx26-machine", m, "eval", text]).output().expect("fixpt runs"))))
        .collect();
    for (m, t) in runs {
        let out = t.join().expect("ran");
        let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let lines: Vec<_> = said.lines().collect();
        assert!(out.status.success() && matches!(lines[..], [.., typed, "5"] if typed.starts_with(": int")), "{m}: {said}");
    }
}
