//! Data as bytes (`TODO.md` §337, 3): a datatype of kayak's kind written
//! and read back, a repeated part a reference, a small list's bytes exactly
//! as `fx26.md` says, integers one shape and each read against its range,
//! another type and bytes cut short refused, on every machine
//! (`programs/data-bytes.fx`). Agreement on each byte and each offset found
//! wrong: `fixpt-fx26/tests/programs/run/data-bytes.fx`.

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

#[test]
fn data_written_and_read_back_on_every_machine() {
    let program = format!("{}/tests/programs/data-bytes.fx", env!("CARGO_MANIFEST_DIR"));
    for m in machines() {
        let out = Command::new(FIXPT).args(["--machine", m, "run", &program]).output().expect("fixpt runs");
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
    }
}
