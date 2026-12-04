//! Sockets (`TODO.md` §337, 7): a listener, a connection and its accept, a
//! write and a read, a message framed by its length, the end; and a process
//! that connects and writes while a task waits with `pselect` arms, on
//! every machine (`programs/sockets.fx`), and on `poll` where io_uring is
//! not used (`FIXPT_NO_URING`). Run in a directory of its own, the paths
//! relative to it: a socket's path is at most 107 bytes.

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

/// The program run in a directory of its own, `poll` if `no_uring`.
fn run(m: &str, no_uring: bool) {
    let dir = std::env::temp_dir().join(format!("fixpt-sockets-{m}-{no_uring}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let program = format!("{}/tests/programs/sockets.fx", env!("CARGO_MANIFEST_DIR"));
    let mut cmd = Command::new(FIXPT);
    cmd.args(["--machine", m, "run", &program, "--", "."]).current_dir(&dir);
    if no_uring {
        cmd.env("FIXPT_NO_URING", "1");
    }
    let out = cmd.output().expect("fixpt runs");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(0), "{m} (poll: {no_uring}): {}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn sockets_on_every_machine() {
    for m in machines() {
        run(m, false);
    }
}

#[test]
fn sockets_on_poll() {
    run("fx-regs-fxjit-nativecc", true);
    run("rs-scheme-vm", true);
}
