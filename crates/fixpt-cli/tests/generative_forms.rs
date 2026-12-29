//! A `define-generative` run form by form, as `fixpt eval` of an expression
//! and the REPL run a program (`TODO.md` §271): its conversions, which the
//! front end written in FX-26 makes of the form itself, are not checked
//! again apart from it, where they would not see inside the type. On each
//! machine FX-26 runs on.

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
        "fx-regs-fxjit-cellcc",
        "fx-regs-rsjit-nativecc",
        "fx-regs-fxjit-nativecc",
    ]
    .into_iter()
    .filter(|m| stencils || !m.contains("stencils"))
    .filter(|m| fixpt_native::NATIVE_CONVENTION_AVAILABLE || !m.ends_with("nativecc"))
    .collect()
}

#[test]
fn a_generative_type_run_form_by_form() {
    each_machine("(define-generative meters int #:seal up-meters #:unseal down-meters) (define d meters (up-meters 5)) (down-meters d)", "int", "5");
}

/// Generative datatypes that name each other (`TODO.md` §374), whose
/// constructors see inside their types by their names, which the native
/// convention's expressions have not: at the top level, in a module, and
/// one that names its conversions.
#[test]
fn generative_datatypes_run_form_by_form() {
    let group = include_str!("programs/datatypes/tree.fx");
    let tree = "(node (fcons (leaf 1) (fcons (node (fcons (leaf 20) (fnil))) (fcons (leaf 300) (fnil)))))";
    each_machine(&format!("{group} (sum-tree {tree})"), "int", "321");
    each_machine(&format!("(define m (module {group})) (with m (sum-tree {tree}))"), "int", "321");
    each_machine("(define-datatype t #:generative #:seal up #:unseal down (a int) (b)) (tagcase (down (up (sum #:a (product (1 7))))) (a (n) n) (b () 0))", "int", "7");
    each_machine("(define-datatype t #:generative (a int) (b)) (define f (subr pure (t) int) (lambda (x) (tagcase x (b () 0) (else y (tagcase y (a (n) n) (b () 1)))))) (f (a 9))", "int", "9");
}

/// Program `text`'s value on each machine: of a type shown starting `ty`,
/// and `value`.
fn each_machine(text: &str, ty: &str, value: &str) {
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| {
            let text = text.to_string();
            (m, std::thread::spawn(move || Command::new(FIXPT).args(["--fx26-machine", m, "eval", &text]).output().expect("fixpt runs")))
        })
        .collect();
    for (m, t) in runs {
        let out = t.join().expect("ran");
        let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let lines: Vec<_> = said.lines().collect();
        assert!(out.status.success() && matches!(lines[..], [.., typed, v] if typed.starts_with(&format!(": {ty}")) && v == value), "{m}: {text}\n{said}");
    }
}
