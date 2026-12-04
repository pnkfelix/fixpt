//! Pinned bytevectors (`TODO.md` §336; `programs/run/pinned-bytevector.fx`):
//! `make-pinned-bytevector` on each machine FX-26 runs on, every
//! bytevector operation taking one, what was written there after the heap
//! has collected (no step limit: the evaluators count the lists made); and
//! one a global holds, through a heap dump
//! (`programs/pinned-dump.fx`), which copies it as an ordinary bytevector.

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
fn written_bytes_stay_through_collections_on_every_machine() {
    let path = format!("{}/../fixpt-fx26/tests/programs/run/pinned-bytevector.fx", env!("CARGO_MANIFEST_DIR"));
    for m in machines() {
        let out = Command::new(FIXPT).args(["--machine", m, "--step-limit", "none", "eval", &path]).output().expect("fixpt runs");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let last = text.lines().last().unwrap_or("").split(" : ").next().unwrap_or("").to_string();
        assert_eq!(last, "(20000 181506 181521 0 3 0 1)", "{m}: {text}{}", String::from_utf8_lossy(&out.stderr));
    }
}

#[test]
fn a_dump_copies_a_global_pinned_bytevector() {
    let program = format!("{}/tests/programs/pinned-dump.fx", env!("CARGO_MANIFEST_DIR"));
    let dir = std::env::temp_dir().join(format!("fixpt-pinned-dump-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let image = dir.join("pinned.img");
    let image = image.to_str().unwrap();
    let ran = Command::new(FIXPT).args(["run", &program]).output().expect("fixpt runs");
    assert_eq!(ran.status.code(), Some(21), "{}", String::from_utf8_lossy(&ran.stderr));
    let dumped = Command::new(FIXPT).args(["dump", image, &program]).output().expect("fixpt runs");
    assert!(dumped.status.success(), "{}", String::from_utf8_lossy(&dumped.stderr));
    let resumed = Command::new(FIXPT).args(["resume", image]).output().expect("fixpt runs");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(resumed.status.code(), Some(21), "{}", String::from_utf8_lossy(&resumed.stderr));
}
