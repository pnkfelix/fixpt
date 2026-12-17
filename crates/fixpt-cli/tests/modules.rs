//! First-class modules run the same way in every run mode
//! (`docs/research/first-class-modules.md`): lowered (the default), by the
//! evaluator written in FX-26, and compiled by the compiler written in FX-26
//! to cellular words run on each cellular machine (compiled to machine code
//! by the compiler written in Rust, or by `native.fx`), with each calling
//! convention. Each program, given whole to `fixpt eval` and typed form by
//! form at the REPL, gives the lowered answer its first line says.

use std::process::{Command, Stdio};

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// The programs, in `crates/fixpt-fx26/tests/programs/modules`: a module
/// read from a file (`load-module`), a functor (a dependent procedure), a
/// module reshaped where fewer values are wanted, and a module made in a
/// procedure over a region; a file of one expression (`load-input`), the
/// program's and a built-in one; and those also typed at the REPL, where
/// each form is checked alone, the hidden globals of the files it loads
/// before it (`TODO.md` §97: the front end written in FX-26 took a
/// `load-input`'s for its value, not its file's module). And files of module
/// parameters typed by what a file makes (`load-moduleof`), whose loads a
/// session makes as forms of their own first (Kayak's report, 2026-11-11:
/// the expander written in FX-26 took such a file's value for its module);
/// and such a file that uses its own macros (Heist's, the same day).
const PROGRAMS: [&str; 11] = [
    "load",
    "functor-max",
    "width",
    "region-parameter",
    "load-input",
    "load-input-built-in",
    "load-moduleof",
    "restrict-parameter",
    "module-parameters-modules",
    "load-moduleof-define-type",
    "own-macros-params",
];
const AT_THE_REPL: [&str; 4] = ["load", "functor-max", "load-input", "load-input-built-in"];

/// Each run mode, as options.
const MODES: [&[&str]; 11] = [
    &[],
    &["--machine", "fx-ast-eval"],
    &["--machine", "fx-cells-rsinterp"],
    &["--machine", "fx-cells-asminterp"],
    &["--machine", "fx-cells-rsjit-cellcc"],
    &["--machine", "fx-cells-fxjit-cellcc"],
    &["--machine", "fx-regs-rsjit-cellcc"],
    &["--machine", "fx-cells-stencils-cellcc"],
    &["--machine", "fx-regs-fxjit-cellcc"],
    &["--machine", "fx-cells-rsinterp-nativecc"],
    &["--machine", "fx-regs-rsjit-nativecc"],
];

/// The value `fixpt eval` shows last, its last line, with the line of its
/// checked type before it, `: T ! E`.
fn last_shown(out: &str) -> Option<(&str, &str)> {
    let lines: Vec<&str> = out.lines().filter(|l| !l.is_empty()).collect();
    match lines[..] {
        [.., checked, value] if checked.starts_with(": ") => Some((checked, value)),
        _ => None,
    }
}

/// Whether the REPL shows `value` as an expression's, the line before it
/// its checked type past the prompts, `: T ! E`.
fn shows(out: &str, value: &str) -> bool {
    let lines: Vec<&str> = out.lines().collect();
    lines.windows(2).any(|w| {
        let mut checked = w[0];
        while let Some(rest) = checked.strip_prefix("fx26> ") {
            checked = rest;
        }
        w[1] == value && checked.starts_with(": ")
    })
}

/// Whether a mode's machine runs here: every one on arm64 and x86_64 (the
/// stencils where the build made them, `stencils_built`); elsewhere only
/// those of no machine code.
fn runs_here(mode: &[&str]) -> bool {
    let name = mode.last().copied().unwrap_or("fast");
    if fixpt_native::AVAILABLE || matches!(name, "fast" | "fx-ast-eval" | "fx-cells-rsinterp") {
        return true;
    }
    if name.ends_with("nativecc") {
        return fixpt_native::NATIVE_CONVENTION_AVAILABLE;
    }
    fixpt_native::CELLULAR_AVAILABLE
}

fn dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../fixpt-fx26/tests/programs/modules")
}

/// `fixpt` with `args`, `stdin` given it, run in `cwd`: its output, or why
/// it failed.
fn fixpt(args: &[&str], stdin: &str, cwd: &std::path::Path) -> Result<String, String> {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(args)
        .current_dir(cwd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    child.stdin.take().expect("stdin is piped").write_all(stdin.as_bytes()).expect("can write");
    let out = child.wait_with_output().expect("fixpt finishes");
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
    if out.status.success() { Ok(stdout) } else { Err(format!("{stdout}{stderr}")) }
}

/// Whether this build runs the stencils machine (it needs nightly).
fn stencils_built() -> bool {
    fixpt(&["--machine", "fx-cells-stencils-cellcc", "eval", "(+ 1 2)"], "", &dir()).is_ok()
}

#[test]
fn module_programs_run_alike_in_every_mode() {
    let stencils = stencils_built();
    let mut runs = Vec::new();
    for p in PROGRAMS {
        let text = std::fs::read_to_string(dir().join(format!("{p}.fx"))).unwrap();
        let want = text.lines().next().and_then(|l| l.strip_prefix(";; => ")).expect("a program that runs").to_string();
        let forms: String = text.lines().filter(|l| !l.starts_with(";;")).collect::<Vec<_>>().join("\n") + "\n";
        for mode in MODES {
            if mode.contains(&"fx-cells-stencils-cellcc") && !stencils {
                continue;
            }
            if !runs_here(mode) {
                continue;
            }
            runs.push((p, mode, want.clone(), forms.clone()));
        }
    }
    // In parallel: each run starts the front end afresh.
    let wrong: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = runs
            .iter()
            .map(|(p, mode, want, forms)| {
                s.spawn(move || {
                    let mut wrong = Vec::new();
                    let file = format!("{p}.fx");
                    let eval: Vec<&str> = mode.iter().copied().chain(["eval", file.as_str()]).collect();
                    match fixpt(&eval, "", &dir()) {
                        Ok(out) if last_shown(&out).is_some_and(|(_, v)| v == want) => {}
                        got => wrong.push(format!("{p} {mode:?}, eval: {got:?}, want {want}")),
                    }
                    if !AT_THE_REPL.contains(p) {
                        return wrong;
                    }
                    let repl: Vec<&str> = ["--dialect", "fx26"].into_iter().chain(mode.iter().copied()).chain(["repl"]).collect();
                    match fixpt(&repl, forms, &dir()) {
                        Ok(out) if shows(&out, want) => {}
                        got => wrong.push(format!("{p} {mode:?}, repl: {got:?}, want {want}")),
                    }
                    wrong
                })
            })
            .collect();
        handles.into_iter().flat_map(|h| h.join().expect("a run")).collect()
    });
    assert!(runs.len() >= PROGRAMS.len() * MODES.iter().filter(|m| runs_here(m) && !m.contains(&"fx-cells-stencils-cellcc")).count(), "only {} runs", runs.len());
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A built-in module's load far into a program is found where it is, by
/// both checkers: the module's text, read on the side, leaves the
/// program's places as they are. Read as file 0, its text took the
/// program's places' table, and a load past the module's length
/// (`conditions.fx`'s 2179 characters) was "not read" (Kayak's report,
/// 2026-11-13). Of a program all ASCII, and of one that is not.
#[test]
fn a_built_in_load_past_the_modules_length_is_found() {
    for before in ["", "; λ\n"] {
        let text = format!("{before};{}\n(define c (load-module \"fx26:conditions.fx\"))\n42", "-".repeat(3000));
        let out = Command::new(FIXPT).args(["eval", &text]).output().expect("fixpt runs");
        let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success() && last_shown(&stdout).is_some_and(|(t, v)| t.starts_with(": int") && v == "42"), "{before:?}: {stdout}{stderr}");
    }
}
