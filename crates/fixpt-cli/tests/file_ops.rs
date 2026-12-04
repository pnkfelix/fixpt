//! Files appended to, renamed, deleted, and directories made (`TODO.md`
//! §337, 6; `programs/file-ops.fx`), on each machine FX-26 runs on, each
//! in an empty directory of its own.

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
fn files_appended_renamed_deleted_and_directories_made_on_every_machine() {
    let program = format!("{}/tests/programs/file-ops.fx", env!("CARGO_MANIFEST_DIR"));
    for m in machines() {
        let dir = std::env::temp_dir().join(format!("fixpt-file-ops-{m}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let out = Command::new(FIXPT).args(["--machine", m, "run", &program, "--", dir.to_str().unwrap()]).output().expect("fixpt runs");
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
    }
}
