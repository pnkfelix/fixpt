//! A definition that fails as it runs, on each machine FX-26 runs on
//! (`TODO.md` §349): its name broken until defined again, in both checkers,
//! so that no form after reads its global, which was given no value (a
//! native procedure's read of it crashed): `programs/run/failed-definition.fx`.

use std::io::Write;
use std::process::{Command, Stdio};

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
        "fx-regs-fxjit-cellcc",
        "fx-regs-rsjit-nativecc",
        "fx-regs-fxjit-nativecc",
    ]
    .into_iter()
    .filter(|m| stencils || !m.contains("stencils"))
    .filter(|m| fixpt_native::NATIVE_CONVENTION_AVAILABLE || !m.ends_with("nativecc"))
    .collect()
}

fn path() -> String {
    format!("{}/../fixpt-fx26/tests/programs/run/failed-definition.fx", env!("CARGO_MANIFEST_DIR"))
}

/// Run whole: the failure, and nothing after it run.
#[test]
fn a_run_stops_at_a_failed_definition() {
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| (m, std::thread::spawn(move || Command::new(FIXPT).args(["--fx26-machine", m, "run", &path()]).output().expect("fixpt runs"))))
        .collect();
    for (m, t) in runs {
        let out = t.join().expect("ran");
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!((out.status.code(), text.trim()), (Some(70), "fixpt: no x"), "{m}");
    }
}

/// At the REPL: each use refused, saying why; defined again, it works.
#[test]
fn the_repl_refuses_a_failed_definitions_name() {
    let input = std::fs::read_to_string(path()).expect("reads");
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| {
            let input = input.clone();
            (m, std::thread::spawn(move || {
                let mut child = Command::new(FIXPT).args(["--fx26-machine", m]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("fixpt runs");
                child.stdin.take().expect("stdin").write_all(input.as_bytes()).expect("written");
                child.wait_with_output().expect("ran")
            }))
        })
        .collect();
    for (m, t) in runs {
        let out = t.join().expect("ran");
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.code(), Some(0), "{m}: {text}");
        let refused = text.matches("`x` is broken, as its definition failed when it ran: define it again to use it").count();
        assert_eq!(refused, 2, "{m}: {text}");
        let lines: Vec<_> = text.lines().collect();
        assert!(lines.windows(2).any(|w| w[0].trim_start_matches("fx26> ").starts_with(": int") && w[1] == "9"), "{m}: {text}");
    }
}
