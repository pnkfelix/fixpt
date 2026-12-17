//! One-shot continuations (`TODO.md` §98, kayak's request), on each machine
//! FX-26 runs on: resumed once, the answer; resumed twice, the same
//! failure everywhere, the run-time failure being what defines the meaning
//! (`programs/run/oneshot-*.fx`).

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
        "fx-regs-rsjit-nativecc",
    ]
    .into_iter()
    .filter(|m| stencils || !m.contains("stencils"))
    .filter(|m| fixpt_native::NATIVE_CONVENTION_AVAILABLE || !m.ends_with("nativecc"))
    .collect()
}

/// The last two lines `fixpt --fx26-machine machine eval` prints for
/// `programs/run/name`: what checking found of the last form, and its value
/// or failure.
fn last_lines(machine: &str, name: &str) -> (String, String) {
    let path = format!("{}/../fixpt-fx26/tests/programs/run/{name}", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(FIXPT).args(["--fx26-machine", machine, "eval", &path]).output().expect("fixpt runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let lines: Vec<_> = text.lines().collect();
    let at = |i: usize| lines.len().checked_sub(i).map_or("", |i| lines[i]).to_string();
    (at(2), at(1))
}

#[test]
fn resumed_once_it_answers_and_twice_it_fails() {
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| (m, std::thread::spawn(move || (last_lines(m, "oneshot-once.fx"), last_lines(m, "oneshot-twice.fx")))))
        .collect();
    for (m, t) in runs {
        let (once, twice) = t.join().expect("ran");
        assert!(once.0.starts_with(": int") && once.1 == "43", "{m}, once: {once:?}");
        assert!(twice.0.starts_with(": int"), "{m}, twice: {twice:?}");
        assert!(twice.1.contains("! evaluation failed") && twice.1.contains(fixpt_heap::ONE_SHOT_TWICE), "{m}, twice: {twice:?}");
    }
}
