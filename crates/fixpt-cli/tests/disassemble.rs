//! `fixpt disassemble FILE… -- NAME…`: the files run as `fixpt run` runs
//! them, but not `main`; then each NAME's code: in the native convention,
//! as the REPL's `,native NAME` shows it, or, with `--cells`, its cellular
//! code and each word's machine code, as `,disassemble-asm NAME` does.

#![cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]

use std::process::{Command, Output};

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// A loop, and a `main` that says it ran.
const PROGRAM: &str = include_str!("programs/disassemble-count.fx");

/// `fixpt --machine MACHINE disassemble ARGS…` of `PROGRAM`, in a
/// directory of its own (`tag`).
fn disassemble(tag: &str, machine: &str, args: &[&str]) -> Output {
    let dir = std::env::temp_dir().join(format!("fixpt-disassemble-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let program = dir.join("count.fx");
    std::fs::write(&program, PROGRAM).unwrap();
    let mut all = vec!["--machine", machine, "disassemble"];
    all.extend(args.iter().map(|a| if *a == "FILE" { program.to_str().unwrap() } else { a }));
    let out = Command::new(FIXPT).args(&all).output().expect("fixpt runs");
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn text(o: &[u8]) -> String {
    String::from_utf8_lossy(o).into_owned()
}

#[test]
fn shows_a_procedure_in_the_native_convention_without_calling_main() {
    let out = disassemble("native", "fx-regs-rsjit-nativecc", &["FILE", "count"]);
    assert!(out.status.success(), "{}", text(&out.stderr));
    let shown = text(&out.stdout);
    assert!(shown.contains("instructions:"), "{shown}");
    assert!(!shown.contains("main ran"), "main was called: {shown}");
}

#[test]
fn cells_shows_each_word_and_its_machine_code() {
    let out = disassemble("cells", "fx-cells-rsjit-cellcc", &["--cells", "FILE", "--", "count"]);
    assert!(out.status.success(), "{}", text(&out.stderr));
    let shown = text(&out.stdout);
    assert!(shown.contains("word count") && shown.contains("compiled to machine code"), "{shown}");
}

#[test]
fn a_name_not_defined_fails() {
    let out = disassemble("unbound", "fx-regs-rsjit-nativecc", &["FILE", "nowhere"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stdout));
}

#[test]
fn a_machine_that_compiles_nothing_says_so() {
    let out = disassemble("eval", "fx-ast-eval", &["FILE", "count"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).contains("no compiled code to show"), "{}", text(&out.stderr));
}

/// A build keeps nothing of a `(tempest …)` or a `(ghost …)`: the instructions are those of
/// the `#u` it stands for, addresses aside; nor of a type's `#:invariant`.
#[test]
fn a_tempest_is_not_in_a_build() {
    let dir = std::env::temp_dir().join(format!("fixpt-disassemble-tempest-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let tempest = include_str!("programs/disassemble-tempest.fx");
    let instructions = |name: &str, program: &str| -> Vec<String> {
        let file = dir.join(name);
        std::fs::write(&file, program).unwrap();
        let out = Command::new(FIXPT).args(["disassemble", file.to_str().unwrap(), "bump!"]).output().expect("fixpt runs");
        assert!(out.status.success(), "{}", text(&out.stderr));
        // `  12: 49 83 6f  sub …`: the mnemonic alone.
        let bytes = |w: &&str| w.len() == 2 && w.chars().all(|c| c.is_ascii_hexdigit());
        text(&out.stdout).lines().filter_map(|l| l.trim().split_once(": ")).filter_map(|(at, l)| at.parse::<u32>().ok().and_then(|_| l.split_whitespace().find(|w| !bytes(w)).map(String::from))).collect()
    };
    let left_out = |with: String, form: &str, by: &str| {
        let without = with.replace(form, by);
        (with, without)
    };
    let form = |word: &str| format!("({word} (set hist (+ (get hist) n)) (assert (= (get hist) (get real))))");
    // Nor of a type's invariant (`TODO.md` §362).
    let counted = "(define-generative t int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 0)
        (define bump! (subr (read (globals up down)) ((a : t)) t) (lambda (a) (up (+ (down a) 1))))";
    let made = "(define-datatype t #:generative (none) (some (n : int) #:invariant (<= 0 n)))
        (define bump! (subr (read (globals some)) ((a : t)) t) (lambda (a) (tagcase a (none () a) (some (n) (some (+ n 1))))))";
    for (with, without) in [
        left_out(tempest.to_string(), &form("tempest"), "#u"),
        left_out(tempest.replace("tempest", "ghost"), &form("ghost"), "#u"),
        left_out(counted.to_string(), " #:invariant (x (<= 0 x)) #:witness 0", ""),
        left_out(made.to_string(), " #:invariant (<= 0 n)", ""),
    ] {
        assert_ne!(with, without);
        let (with, without) = (instructions("with.fx", &with), instructions("without.fx", &without));
        assert!(with.len() > 10, "{with:?}");
        assert_eq!(with, without);
    }
    let _ = std::fs::remove_dir_all(&dir);
}
