//! `mmap-file` (`TODO.md` §337, 2): a file as frozen bytes, mapped where it
//! is large enough and read where not, on each machine FX-26 runs on
//! (`programs/mmap-file.fx`); and a mapped file cut short by another program
//! while it is read, which ends the run, said, with 70
//! (`programs/mmap-file-cut.fx`); a file the system will not map, read; and
//! `full`, the area mapped files share used up by files still held, and
//! made room in by a collection when they are not
//! (`programs/mmap-file-full.fx`).

use std::io::BufRead as _;
use std::process::{Command, Stdio};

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

/// A directory of its own (`tag`), with the large file (byte `i` is
/// `7i mod 251`, 200,003 of them) and a small one, "héllo".
fn files(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("fixpt-mmap-file-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("dir")).unwrap();
    std::fs::write(dir.join("large"), (0..200_003u32).map(|i| (i * 7 % 251) as u8).collect::<Vec<u8>>()).unwrap();
    std::fs::write(dir.join("small"), "héllo").unwrap();
    dir
}

fn program(name: &str) -> String {
    format!("{}/tests/programs/{name}.fx", env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn a_file_mapped_or_read_on_every_machine() {
    let dir = files("every");
    let p = |n: &str| dir.join(n).to_str().unwrap().to_string();
    // sysfs maps nothing (`ENODEV`); elsewhere, the small file again.
    let sys = "/sys/devices/system/cpu/online";
    let unmapped = if std::path::Path::new(sys).is_file() { sys.to_string() } else { p("small") };
    let args = [p("large"), p("small"), p("dir"), p("missing"), unmapped];
    for m in machines() {
        let out = Command::new(FIXPT).args(["--machine", m, "run", &program("mmap-file"), "--"]).args(&args).output().expect("fixpt runs");
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_mapped_file_cut_short_ends_the_run_said() {
    let dir = files("cut");
    let large = dir.join("large");
    let mut child = Command::new(FIXPT)
        .args(["run", &program("mmap-file-cut"), "--", large.to_str().unwrap()])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("fixpt runs");
    let mut line = String::new();
    std::io::BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).unwrap();
    assert_eq!(line, "mapped\n");
    std::fs::OpenOptions::new().write(true).open(&large).unwrap().set_len(0).unwrap();
    let out = child.wait_with_output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(70), "{said}");
    assert!(said.contains("was cut short while it was read"), "{said}");
}

/// The machines that map: the evaluator written in FX-26 reads a file
/// whole, which here would be 2 GiB each time.
#[test]
fn full_when_files_held_fill_the_area_and_mapped_once_let_go() {
    let dir = files("full");
    let big = dir.join("big");
    std::fs::File::create(&big).unwrap().set_len(1 << 31).unwrap();
    for m in machines().into_iter().filter(|m| *m != "fx-ast-eval") {
        let out = Command::new(FIXPT).args(["--machine", m, "run", &program("mmap-file-full"), "--"]).arg(&big).output().expect("fixpt runs");
        assert_eq!(out.status.code(), Some(0), "{m}: {}", String::from_utf8_lossy(&out.stderr));
    }
    let _ = std::fs::remove_dir_all(&dir);
}
