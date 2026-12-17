//! A kernel's word defined at the REPL (`TODO.md` §341, 2): the prompt says
//! that a list the word heads calls the definition from then on, and that
//! `#%fx::w` is the form; a file says nothing.

use std::io::Write as _;
use std::process::{Command, Stdio};

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// What `fixpt` prints, out and error, given `input`, with `args`.
fn fixpt(args: &[&str], input: &str) -> String {
    let mut child = Command::new(FIXPT).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("starts");
    child.stdin.take().expect("piped").write_all(input.as_bytes()).expect("writes");
    let out = child.wait_with_output().expect("finishes");
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// Whether `out` shows a value `value` whose checked type, on the line
/// before it past the prompts, starts `: ty`.
fn shows(out: &str, value: &str, ty: &str) -> bool {
    let lines: Vec<&str> = out.lines().collect();
    lines.windows(2).any(|w| {
        let mut checked = w[0];
        while let Some(rest) = checked.strip_prefix("fx26> ") {
            checked = rest;
        }
        w[1] == value && checked.starts_with(&format!(": {ty}"))
    })
}

const DEFINE_IF: &str = "(define if (subr pure (int int int) int) (lambda (a b c) (+ a (+ b c))))\n";

#[test]
fn the_prompt_says_a_kernels_word_is_shadowed() {
    let out = fixpt(&["repl"], &format!("{DEFINE_IF}(if 1 2 3)\n(#%fx::if #t 1 2)\n(define x 4)\n"));
    let said = "; `(if …)` calls this definition from here on; `(#%fx::if …)` is the kernel's form";
    assert!(out.matches(said).count() == 1 && shows(&out, "6", "int") && shows(&out, "1", "int ! pure"), "{out}");
}

#[test]
fn a_file_says_nothing_of_it() {
    let out = fixpt(&["eval", "-"], &format!("{DEFINE_IF}(if 1 2 3)\n"));
    assert!(shows(&out, "6", "int") && !out.contains("kernel's form"), "{out}");
}
