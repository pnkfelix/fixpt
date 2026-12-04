//! A mapping whose table lives in a file (`TODO.md` §337, 5): written,
//! mapped, looked up, walked, refused at the wrong types and at a file not
//! a mapping's, on every machine, each machine's file byte for byte the
//! others' (`programs/mapping-file.fx`); and one whose entries were written
//! over, its lookup failing the run, said (`programs/mapping-file-bad.fx`).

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

fn program(name: &str) -> String {
    format!("{}/tests/programs/{name}.fx", env!("CARGO_MANIFEST_DIR"))
}

/// A directory of its own, empty.
fn dir(tag: &str) -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!("fixpt-mapping-file-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn a_mapping_written_and_mapped_on_every_machine_the_same_bytes() {
    let mut first: Option<Vec<u8>> = None;
    for m in machines() {
        let d = dir(m);
        let out = Command::new(FIXPT).args(["--machine", m, "run", &program("mapping-file"), "--", d.to_str().unwrap()]).output().expect("fixpt runs");
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
        let bytes = std::fs::read(d.join("table")).unwrap();
        assert!(bytes.len() > 64 * 1024, "large enough to be mapped, not read");
        match &first {
            None => first = Some(bytes),
            Some(b) => assert!(*b == bytes, "{m}: the file differs"),
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}

#[test]
fn an_entry_written_over_fails_its_lookup_said() {
    let d = dir("bad");
    let out = Command::new(FIXPT).args(["run", &program("mapping-file"), "--", d.to_str().unwrap()]).output().expect("fixpt runs");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    // Every byte after the index made 0xff: each slot points at an entry
    // whose lengths are past the file's end.
    let path = d.join("table");
    let mut bytes = std::fs::read(&path).unwrap();
    let entries = u32::from_le_bytes(bytes[24..28].try_into().unwrap()) as usize;
    bytes[entries..].fill(0xff);
    std::fs::write(&path, &bytes).unwrap();
    let out = Command::new(FIXPT).args(["run", &program("mapping-file-bad"), "--", path.to_str().unwrap()]).output().expect("fixpt runs");
    let _ = std::fs::remove_dir_all(&d);
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(70), "{said}");
    assert!(said.contains("the file is malformed at byte"), "{said}");
}
