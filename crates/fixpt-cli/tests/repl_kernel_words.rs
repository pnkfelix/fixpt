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

const DEFINE_IF: &str = "(define if (subr pure (int int int) int) (lambda (a b c) (+ a (+ b c))))\n";

#[test]
fn the_prompt_says_a_kernels_word_is_shadowed() {
    let out = fixpt(&["repl"], &format!("{DEFINE_IF}(if 1 2 3)\n(#%fx::if #t 1 2)\n(define x 4)\n"));
    let said = "; `(if …)` calls this definition from here on; `(#%fx::if …)` is the kernel's form";
    assert!(out.matches(said).count() == 1 && out.contains("6 : int") && out.contains("1 : int ! pure"), "{out}");
}

#[test]
fn a_file_says_nothing_of_it() {
    let out = fixpt(&["eval", "-"], &format!("{DEFINE_IF}(if 1 2 3)\n"));
    assert!(out.contains("6 : int") && !out.contains("kernel's form"), "{out}");
}
