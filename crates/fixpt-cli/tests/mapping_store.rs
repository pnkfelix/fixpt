//! A mapping's store (the user's, 2026-12-07; `fixpt_runtime::mapstore`):
//! layers added, opened as one mapping, merged, a mapping opened before a
//! merge still read after it, refused at the wrong types, on every machine,
//! each machine's files byte for byte the others' (`programs/mapping-store.fx`);
//! a layer the manifest names gone, `failed`; and a file that is not a
//! manifest, `bad`. Its transactions (the user's, 2026-12-07: optimistic):
//! commits and conflicts, a file's bytes published, on every machine
//! (`programs/mapping-store-commit.fx`); and writers, a merger and a reader
//! at once, in processes of their own, no layer lost
//! (`programs/mapping-store-writer.fx`).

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
    let d = std::env::temp_dir().join(format!("fixpt-mapping-store-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// The files in directory `store`, by name.
fn files(store: &std::path::Path) -> Vec<(String, Vec<u8>)> {
    let mut out: Vec<(String, Vec<u8>)> = std::fs::read_dir(store)
        .unwrap()
        .map(|e| e.unwrap())
        .filter(|e| e.path().is_file())
        .map(|e| (e.file_name().to_string_lossy().into_owned(), std::fs::read(e.path()).unwrap()))
        .collect();
    out.sort();
    out
}

fn run(d: &std::path::Path, m: &str) -> std::process::Output {
    run_program("mapping-store", d, m)
}

fn run_program(name: &str, d: &std::path::Path, m: &str) -> std::process::Output {
    let p = program(name);
    Command::new(FIXPT).args(["--machine", m, "run", &p, "--", d.to_str().unwrap()]).output().expect("fixpt runs")
}

#[test]
fn a_store_layered_merged_and_mapped_on_every_machine_the_same_bytes() {
    let mut first: Option<Vec<(String, Vec<u8>)>> = None;
    for m in machines() {
        let d = dir(m);
        let out = run(&d, m);
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
        let names = |fs: &[(String, Vec<u8>)]| fs.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>();
        let mut fs = files(&d.join("store"));
        assert_eq!(names(&fs), ["LOCK", "MANIFEST", "layer-3.fxm"], "{m}: one layer left, the third");
        assert!(fs[2].1.len() > 64 * 1024, "large enough to be mapped, not read");
        // The second layer and its manifest, before the merge.
        let kept: Vec<_> = files(&d).into_iter().filter(|(n, _)| n.starts_with("kept-")).collect();
        assert_eq!(names(&kept), ["kept-MANIFEST", "kept-layer-2.fxm"], "{m}");
        fs.extend(kept);
        match &first {
            None => first = Some(fs),
            Some(f) => assert!(*f == fs, "{m}: the files differ"),
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}

/// A store's manifest naming a layer that is gone, and one whose manifest
/// is no manifest: the opening of each, as `programs/mapping-store-open.fx`
/// says it.
#[test]
fn a_layer_gone_fails_and_a_manifest_not_one_is_bad() {
    let d = dir("broken");
    let out = run(&d, "fx-regs-rsjit-cellcc");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let store = d.join("store");
    let open = |m: &str| {
        let p = program("mapping-store-open");
        let out = Command::new(FIXPT).args(["--machine", m, "run", &p, "--", store.to_str().unwrap()]).output().expect("fixpt runs");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for m in ["fx-regs-rsjit-cellcc", "fx-ast-eval"] {
        assert_eq!(open(m), "data 1950\n", "{m}");
    }
    std::fs::rename(store.join("layer-3.fxm"), store.join("elsewhere")).unwrap();
    for m in ["fx-regs-rsjit-cellcc", "fx-ast-eval"] {
        assert_eq!(open(m), "failed not-found\n", "{m}");
    }
    std::fs::write(store.join("MANIFEST"), b"FXS\x02").unwrap();
    for m in ["fx-regs-rsjit-cellcc", "fx-ast-eval"] {
        assert_eq!(open(m), "bad 0\n", "{m}");
    }
    let _ = std::fs::remove_dir_all(&d);
}

/// A store's commits, conflicts and published bytes, on every machine, as
/// `programs/mapping-store-commit.fx` says; each machine's files the
/// others', byte for byte.
#[test]
fn commits_conflict_once_the_store_moved_on_every_machine() {
    let mut first: Option<Vec<(String, Vec<u8>)>> = None;
    for m in machines() {
        let d = dir(&format!("commit-{m}"));
        let out = run_program("mapping-store-commit", &d, m);
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
        let fs = files(&d.join("store"));
        let names: Vec<_> = fs.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["LOCK", "MANIFEST", "layer-2.fxm", "layer-3.fxm", "layer-4.fxm"], "{m}");
        match &first {
            None => first = Some(fs),
            Some(f) => assert!(*f == fs, "{m}: the files differ"),
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}

/// Four writers adding 25 layers each, a merger merging and a reader
/// opening until all are in, each a process of its own, all at once: every
/// layer kept, each opening's walk its count; then the store's 100 keys
/// each where it should be, in one layer, the merger's last
/// (`programs/mapping-store-writer.fx`).
#[test]
fn writers_merging_and_reading_at_once_lose_no_layer() {
    let d = dir("writers");
    let store = d.join("store");
    std::fs::create_dir(&store).unwrap();
    let p = program("mapping-store-writer");
    let spawn = |who: &str| Command::new(FIXPT).args(["run", &p, "--", store.to_str().unwrap(), who]).spawn().expect("fixpt runs");
    let all: Vec<_> = ["a", "b", "c", "d", "merge", "read"].into_iter().map(|w| (w, spawn(w))).collect();
    for (w, mut c) in all {
        assert_eq!(c.wait().unwrap().code(), Some(0), "{w}");
    }
    let names: Vec<_> = files(&store).into_iter().map(|(n, _)| n).collect();
    assert_eq!(names.len(), 3, "the lock, the manifest and one layer: {names:?}");
    for m in ["fx-regs-rsjit-cellcc", "fx-ast-eval"] {
        let out = Command::new(FIXPT).args(["--machine", m, "run", &p, "--", store.to_str().unwrap(), "check"]).output().expect("fixpt runs");
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
    }
    let _ = std::fs::remove_dir_all(&d);
}
