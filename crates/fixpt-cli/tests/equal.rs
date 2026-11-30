//! `equal?` (`TODO.md` §321; `programs/run/equal.fx`): two data at any
//! regions, cyclic or not, the same tree, on each machine FX-26 runs on,
//! the evaluator written in FX-26 among them, each giving the same values.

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

/// What `fixpt --machine machine eval` of program `run/NAME` says, each
/// line as far as its type.
fn values(machine: &str, name: &str) -> Vec<String> {
    let path = format!("{}/../fixpt-fx26/tests/programs/run/{name}", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(FIXPT).args(["--machine", machine, "eval", &path]).output().expect("fixpt runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    text.lines().map(|l| l.split(" : ").next().unwrap_or(l).to_string()).collect()
}

#[test]
fn data_cyclic_or_not_compare_alike_on_every_machine() {
    let want = [
        "big",
        "nan",
        // Atoms by value and contents, floats by their bits, a vector.
        "(#t #t #t #f #t #f #t #t #t #f #t #f)",
        "ring",
        "ring4",
        "ring1",
        // Frozen cycles: a ring of 1 2 is one of 1 2 1 2, the same tree.
        "(#t #t #f #f)",
        "loop",
        "p",
        "q",
        // Mutable cycles, and against a frozen one.
        "(#t #t #f #t)",
        "long",
        // A list of 200000: no stack.
        "(#t #f)",
    ];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "equal.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}
