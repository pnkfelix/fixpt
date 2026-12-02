//! A module's member called by another, inlined unguarded (`TODO.md` §326):
//! `programs/run/module-members-inlined.fx` on each machine FX-26 runs on,
//! each giving the same values: the members inlined into a loop, and the
//! calls a name bound on the way hides (a parameter, a `let`, a `letrec`,
//! a `tagcase` arm, a `with` of a module inside) calling what it binds.
//! And stage 2's `programs/modules/inline-members.fx`, a file's members
//! re-exported into a program.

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
fn members_inlined_and_hidden_on_every_machine() {
    same_on_every_machine("run/module-members-inlined.fx", "(2047 2 70 700 21 6 15)");
}

/// A module file's members imported into a program through a name for its
/// load (stage 2), inlined where it calls them, and one defined again:
/// `programs/modules/inline-members.fx`, the same on every machine.
#[test]
fn reexported_members_inlined_on_every_machine() {
    same_on_every_machine("modules/inline-members.fx", "(252500 377250 42 0 5 7 10 9)");
}

/// A module file's members called by another module file importing them
/// (stage 2 in a module file), inlined behind a guard:
/// `programs/modules/import-members.fx`, the same on every machine.
#[test]
fn imported_members_inlined_in_a_module_file_on_every_machine() {
    same_on_every_machine("modules/import-members.fx", "(252500 7)");
}

/// Program `file` of `tests/programs`, its last value `want` on each
/// machine.
fn same_on_every_machine(file: &str, want: &str) {
    let path = format!("{}/../fixpt-fx26/tests/programs/{file}", env!("CARGO_MANIFEST_DIR"));
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| {
            let path = path.clone();
            (m, std::thread::spawn(move || Command::new(FIXPT).args(["--machine", m, "eval", &path]).output().expect("fixpt runs")))
        })
        .collect();
    for (m, t) in runs {
        let out = t.join().expect("ran");
        let text = String::from_utf8_lossy(&out.stdout);
        let last = text.lines().last().unwrap_or("").split(" : ").next().unwrap_or("");
        assert_eq!(last, want, "{m}: {text}{}", String::from_utf8_lossy(&out.stderr));
    }
}
