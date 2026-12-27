//! `--dialect` selects a language, and the FX-91 one actually type-checks.
//!
//! The thing being guarded here is a trap the CLI used to have: `--dialect`
//! once set only the *reader*, so `--dialect fx91` read FX-91 tokens and then
//! handed them to the Scheme expander. It looked wired up and was not. These
//! tests assert that the checker really runs — by requiring an inferred type
//! and effect on the output, and by requiring an ill-typed program to fail.

mod scratch;

use std::process::Command;

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// Whether FX-26's `eval` or REPL shows an expression's value `value`: a
/// line of it alone, the line before it, past any prompts, what checking
/// found, starting `: ty` (`""` for any type).
fn shows(out: &str, value: &str, ty: &str) -> bool {
    let lines: Vec<&str> = out.lines().collect();
    lines.windows(2).any(|w| w[1] == value && checked(w[0]).starts_with(&format!(": {ty}")))
}

/// A line past the REPL's prompts.
fn checked(line: &str) -> &str {
    let mut line = line;
    while let Some(rest) = line.strip_prefix("fx26> ") {
        line = rest;
    }
    line
}

/// The values FX-26's `eval` shows, in order: each line after one of what
/// checking found, `: T ! E`.
fn values_shown(out: &str) -> Vec<&str> {
    let lines: Vec<&str> = out.lines().collect();
    lines.windows(2).filter(|w| checked(w[0]).starts_with(": ")).map(|w| w[1]).collect()
}

fn fx91(args: &[&str], stdin: &str) -> (bool, String, String) {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(["--dialect", "fx91"])
        .args(args)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    child.stdin.take().expect("stdin is piped").write_all(stdin.as_bytes()).expect("can write");
    let out = child.wait_with_output().expect("fixpt finishes");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn the_repl_infers_types_and_effects() {
    let (ok, out, err) = fx91(&["repl"], "(+ 3 4)\n");
    assert!(ok, "the FX-91 repl failed: {err}");
    // The reference's own notation: `:` type, `!` effect, `=` value.
    assert!(out.contains(": int"), "no inferred type in:\n{out}");
    assert!(out.contains("! (maxeff)"), "no inferred effect in:\n{out}");
    assert!(out.contains("= 7"), "no value in:\n{out}");
}

#[test]
fn effects_are_inferred_not_merely_parsed() {
    // Reading, writing and allocating a reference each contribute an effect.
    // A Scheme expander handed this text could not produce these lines, which
    // is exactly what makes them worth asserting.
    let (_, out, _) =
        fx91(&["eval", "(let ((r (new 0))) (begin (set! r 5) (^ r)))"], "");
    assert!(out.contains(": int"), "{out}");
    for effect in ["write", "read", "init"] {
        assert!(out.contains(effect), "expected the {effect} effect in:\n{out}");
    }

    // A lambda is itself pure; the effect of its body is *latent* in its type.
    let (_, out, _) = fx91(&["eval", "(lambda ((r (refof int))) (^ r))"], "");
    assert!(out.contains("(-> read ((r (refof int))) int)"), "wrong latent effect:\n{out}");
    assert!(out.contains("! (maxeff)"), "the lambda itself should be pure:\n{out}");
}

#[test]
fn an_ill_typed_program_is_rejected() {
    let (ok, _, err) = fx91(&["eval", "(+ 1 #t)"], "");
    assert!(!ok, "an ill-typed program should fail");
    assert!(!err.is_empty(), "a rejection should say why");
}

#[test]
fn polymorphism_and_projection_work() {
    let (ok, out, err) =
        fx91(&["eval", "([ (plambda ((t type)) (lambda ((x t)) x)) int ] 42)"], "");
    assert!(ok, "{err}");
    assert!(out.contains(": int") && out.contains("= 42"), "{out}");
}

fn fx87(args: &[&str], stdin: &str) -> (bool, String, String) {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(["--dialect", "fx87"])
        .args(args)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    child.stdin.take().expect("stdin is piped").write_all(stdin.as_bytes()).expect("can write");
    let out = child.wait_with_output().expect("fixpt finishes");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// FX-87 reports in its own reference's layout — value first, then
/// ` : type ! effect` — which is not FX-91's, and the difference is kept.
#[test]
fn fx87_checks_types_and_effects() {
    let (ok, out, err) = fx87(&["eval", "(+ 1 2)"], "");
    assert!(ok, "{err}");
    assert_eq!(out.trim(), "3 : int ! pure");

    // A latent effect: the lambda is pure, the `read` is in its type.
    let (_, out, _) = fx87(&["eval", "(lambda ((r (ref int @!))) (get r))"], "");
    assert!(out.contains("(subr (read @!) ((ref int @!)) int) ! pure"), "{out}");

    // And masking: a private mutable cell costs nothing observable.
    let (_, out, _) = fx87(&["eval", "(let ((x 3 @!)) (set! x 4))"], "");
    assert!(out.contains("unit ! pure"), "{out}");
}

/// The rule that licenses compiling FX more aggressively than Scheme.
#[test]
fn fx87_rejects_assigning_a_standard_binding() {
    let (ok, _, err) = fx87(&["eval", "(set! + -)"], "");
    assert!(!ok, "assigning a standard binding should fail");
    assert!(err.contains("mutable variable"), "{err}");
}

/// `,code` shows the erased Scheme *with* the metadata the checker proved —
/// which is the point of carrying it as inert data: it is inspectable.
#[test]
fn fx87_shows_the_metadata_it_emits() {
    let (ok, out, err) = fx87(&["repl"], ",code\n(+ 1 2)\n");
    assert!(ok, "{err}");
    assert!(out.contains("%fx-note"), "no metadata in the erased code:\n{out}");
    assert!(out.contains("integrable"), "{out}");
    assert!(out.contains("basis checked"), "the basis should be recorded:\n{out}");
}

#[test]
fn a_file_runs_and_its_output_reaches_stdout() {
    let dir = std::env::temp_dir().join("fixpt-fx91-run");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("can make a directory");
    let path = dir.join("demo.fx");
    std::fs::write(
        &path,
        "(with (module (define (fact (n int)) (if (= n 0) 1 (* n (fact (- n 1))))))
           (stream-write-sexp standard-output (int->sexp (fact 10))))",
    )
    .expect("can write");
    let (ok, out, err) = fx91(&["run", path.to_str().expect("utf-8")], "");
    assert!(ok, "{err}");
    assert_eq!(out.trim(), "3628800");
}

#[test]
fn fx26_runs_cellular_on_each_machine() {
    // The same answer from each machine the compiled words can run on; the
    // stencils only where this build found a nightly compiler.
    let src = "(letrec ((f (subr spin (int) int) (lambda (n) (if (< n 2) n (+ (f (- n 1)) (f (- n 2))))))) (f 15))";
    let stencils = !fixpt_native::stencil::opt_levels().is_empty();
    // Only the Rust one where the hand-encoded machine cannot run.
    let native = fixpt_native::CELLULAR_AVAILABLE;
    for machine in ["fx-cells-rsinterp", "fx-cells-asminterp", "fx-cells-rsjit-cellcc", "fx-regs-rsjit-cellcc", "fx-cells-stencils-cellcc", "fx-regs-fxjit-cellcc"]
        .into_iter()
        .filter(|m| stencils || *m != "fx-cells-stencils-cellcc")
        .filter(|m| native || *m == "fx-cells-rsinterp")
    {
        let out = Command::new(FIXPT)
            .args(["--machine", machine, "eval", src])
            .output()
            .expect("fixpt runs");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(shows(&stdout, "610", "int"), "{machine}: {stdout}{}", String::from_utf8_lossy(&out.stderr));
    }
    let out = Command::new(FIXPT).args(["--machine", "forth", "eval", "1"]).output().expect("fixpt runs");
    assert!(!out.status.success(), "an unknown machine is refused");
    // Where no machine code runs (neither arm64 nor x86_64), a machine of
    // it is refused.
    if !fixpt_native::CELLULAR_AVAILABLE {
        let out = Command::new(FIXPT).args(["--machine", "fx-cells-stencils-cellcc", "eval", "1"]).output().expect("fixpt runs");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.code() == Some(2) && err.contains("arm64"), "a machine that cannot run here is refused: {err}");
    }
}

#[test]
fn the_fx26_repl_shows_cellular_code() {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(["--machine", "fx-cells-rsinterp", "repl"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    let input = "(define* f (subr spin (int) int) (lambda (n) (if (< n 2) n (+ (f (- n 1)) (f (- n 2))))))\n(f 10)\n,disassemble f\n";
    child.stdin.take().expect("piped").write_all(input.as_bytes()).expect("writes");
    let out = child.wait_with_output().expect("finishes");
    let out = String::from_utf8_lossy(&out.stdout);
    assert!(shows(&out, "55", "int"), "{out}");
    for line in ["0branch", "global f", "call 1", "return"] {
        assert!(out.contains(line), "no `{line}` in:\n{out}");
    }
}

/// `,disassemble` of a polymorphic value projects it first, any description
/// standing in for each binder (`proj` compiles to nothing), a place made
/// for one by `letrena`: no `proj` to write to see `cons`'s code.
#[test]
fn the_fx26_repl_disassembles_a_polymorphic_value_projected() {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(["--machine", "fx-cells-rsinterp", "repl"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    let app = "(define app (poly ((p place) (r region p) (e effect) (f (=> (type) type))) \
               (subr e ((subr e ((f int)) int) (f int)) int)) \
               (plambda ((p place) (r region p) (e effect) (f (=> (type) type))) (lambda (g x) (g x))))";
    let input = format!(",disassemble cons\n{app}\n,disassemble app\n");
    child.stdin.take().expect("piped").write_all(input.as_bytes()).expect("writes");
    let out = child.wait_with_output().expect("finishes");
    let (out, err) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    for line in [
        "; as (proj (proj cons @heap) unit unit)",
        "word cons",
        "; as (proj app %p1 %p1 pure (dlambda ((a1 type)) unit))",
        "word app",
    ] {
        assert!(out.contains(line), "no `{line}` in:\n{out}\n{err}");
    }
}

/// `,disassemble` of a native closure names a module's members for
/// themselves and the definition they are in, and says where each was
/// written (`TODO.md` §255): not `lambda/lambda@1001:2257`.
#[test]
fn the_fx26_repl_names_where_each_procedure_was_written() {
    use std::io::Write as _;
    let dir = scratch::Scratch::new("disassemble-names");
    std::fs::write(dir.join("lib.fx"), ";; a file of one procedure\n(define g (subr pure (int) int) (lambda (x) (+ x 2)))\n").expect("written");
    let mut child = Command::new(FIXPT)
        .arg("repl")
        .current_dir(&dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    let input = "(define m (module (define f (subr pure (int) int) (lambda (x) (+ x 1)))))\n\
                 ,disassemble (with m f)\n\
                 (define lm (load-module \"lib.fx\"))\n\
                 ,disassemble (with lm g)\n";
    child.stdin.take().expect("piped").write_all(input.as_bytes()).expect("writes");
    let out = child.wait_with_output().expect("finishes");
    let (out, err) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.contains("procedure define m/f@"), "{out}\n{err}");
    assert!(out.contains("procedure define §shared:lib.fx/g@"), "{out}\n{err}");
    assert!(out.contains("of register code, lib.fx:2):"), "{out}\n{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A `nativecc` machine: procedure types are native unless they
/// say otherwise, and `,native` shows a procedure's code in that convention
/// and calls it; what it cannot compile yet it says.
#[test]
#[cfg_attr(not(target_arch = "aarch64"), ignore = "runs arm64 machine code")]
fn the_fx26_repl_compiles_in_the_native_convention() {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(["--machine", "fx-cells-rsinterp-nativecc", "repl"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    let input = include_str!("programs/native-convention.fx");
    child.stdin.take().expect("piped").write_all(input.as_bytes()).expect("writes");
    let done = child.wait_with_output().expect("finishes");
    let out = String::from_utf8_lossy(&done.stdout);
    for want in [
        // Defined in the native convention, `id` is native code already.
        "a native closure over 0 value(s)",
        "2 instructions",
        "mov x0, x1",
        "\n7\n",
        "832040",
        // Expressions, run as machine code: a call, closures made and passed,
        // and a closure as the value.
        "#<native-closure",
        // A lambda applied at once is a `let`: `(+ 41 1)`, folded.
        "movz x0, #0x150",
        // State kept from form to form: each is compiled alone, against
        // the globals the ones before made.
        // `,disassemble` shows what a native procedure was compiled from,
        // `,disassemble-asm` its machine code.
        "compiled from the register code below",
        "cells of register code):",
        "a native closure over 0 value(s):",
    ] {
        assert!(out.contains(want), "no `{want}` in:\n{out}");
    }
    // Expressions, run as machine code: a call, closures made and passed,
    // and a closure as the value; state kept from form to form.
    for value in ["75025", "42", "1041"] {
        assert!(shows(&out, value, "int"), "no `{value}` of an `int` in:\n{out}");
    }
    assert!(!out.contains("not in the native convention yet"), "{out}");
    // A cellular procedure is called from native code, and a native one
    // given where a cellular one is expected is converted: an adapter.
    assert!(shows(&out, "2001", "int"), "{out}");
    // The parts' options are gone, and say so.
    let out = Command::new(FIXPT).args(["--calling-convention", "native", "eval", "1"]).output().expect("fixpt runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.code() == Some(2) && err.contains("--machine NAME"), "{err}");
}

/// `--step-limit`: a count stops a long run, `none` lets it finish, and
/// anything else is refused; `,step-limit` shows and sets it in the REPL.
#[test]
fn the_step_limit_can_be_set_or_lifted() {
    let long = "(letrec ((f (subr spin (int) int) (lambda (n) (if (< n 1) 0 (f (- n 1)))))) (f 30000000))";
    let run = |args: &[&str]| {
        let out = Command::new(FIXPT).args(args).output().expect("runs");
        (out.status.code(), String::from_utf8_lossy(&out.stdout).to_string(), String::from_utf8_lossy(&out.stderr).to_string())
    };
    let (code, _, err) = run(&["eval", "--dialect", "fx26", "--step-limit", "1000", long]);
    assert!(code != Some(0) && err.contains("step limit"), "{err}");
    let (code, out, err) = run(&["eval", "--dialect", "fx26", "--step-limit", "none", long]);
    assert!(code == Some(0) && out.starts_with(": int") && out.lines().nth(1) == Some("0"), "{out}{err}");
    let (code, _, err) = run(&["eval", "--step-limit", "lots", "1"]);
    assert!(code == Some(2) && err.contains("--step-limit"), "{err}");
    let (_, out, _) = fx91(&["repl", "--dialect", "fx26"], ",step-limit\n,step-limit none\n,step-limit\n");
    assert!(out.contains("step limit: 20000000") && out.contains("step limit: none"), "{out}");
}

/// `fixpt verify` and the REPL's `,verify`: a word whose `ensures` does not
/// hold is not verified, its obligation said; one that does is.
#[test]
fn verify_says_which_words_verify() {
    let bad = "(define bad (-> ((x : int)) int (ensures r (<= 0 r))) (lambda (x) (if (< x 0) x (- 0 x))))";
    let good = "(define good (-> ((x : int)) int (ensures r (<= 0 r))) (lambda (x) (if (< x 0) (- 0 x) x)))";
    let out = Command::new(FIXPT).args(["--dialect", "fx26", "verify", &format!("{bad} {good}")]).output().expect("runs");
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.code() == Some(1), "{said}");
    assert!(said.contains("`bad`: not verified") && said.contains("the ensures") && said.contains("`good`: verified"), "{said}");
    let out = Command::new(FIXPT).args(["--dialect", "fx26", "verify", good]).output().expect("runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    let (_, out, _) = fx91(&["repl", "--dialect", "fx26"], &format!(",verify\n{bad}\n{good}\n,verify good\n,verify bad\n"));
    assert!(out.contains("nothing to verify yet"), "{out}");
    assert!(out.contains("; `good`: verified") && out.contains("; `bad`: not verified"), "{out}");
}

/// An exact ratio, read by the FX-26 reader written in FX-26 (the REPL's)
/// and by the Rust one (`fixpt eval`): a read error at the literal, which
/// panicked the front end (`TODO.md` §320).
#[test]
fn a_ratio_is_refused_where_it_is_read() {
    let said = "`1/2` is an exact ratio: FX-26 has none";
    let (_, out, err) = fx91(&["repl", "--dialect", "fx26"], "'1/2\n'a/b\n");
    assert!(format!("{out}{err}").contains(said) && shows(&out, "a/b", "symbol"), "{out}{err}");
    let out = Command::new(FIXPT).args(["--dialect", "fx26", "eval", "(+ 1 1/2)"]).output().expect("runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.code() == Some(1) && err.contains(said) && !err.contains("internal error"), "{err}");
}

/// The REPL's `,verify` of what a macro defined there is used by: its
/// `define-syntax`, which makes no form, kept in the program it verifies
/// (`TODO.md` §216: "unbound variable `twice`" before).
#[test]
fn verify_at_the_repl_keeps_a_macro() {
    let macro_ = "(define-syntax twice (syntax-rules ((_ e) (+ e e))))";
    let input = format!("{macro_}\n(define* f (subr pure (int) int) (lambda (x) (twice x)))\n,verify\n");
    let (_, out, _) = fx91(&["repl", "--dialect", "fx26"], &input);
    assert!(out.contains("; `f`: verified") && !out.contains("unbound"), "{out}");
}

/// `fixpt ARGS` with `stdin`, no dialect given: whether it succeeded, and
/// its standard output.
fn fixpt(args: &[&str], stdin: &str) -> (bool, String) {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(args)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    child.stdin.take().expect("stdin is piped").write_all(stdin.as_bytes()).expect("can write");
    let out = child.wait_with_output().expect("fixpt finishes");
    (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn fx26_checks_compiles_and_evaluates_a_file_or_text() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixpt-fx26/tests/programs/run/acyclic-in-a-place.fx");
    // Both checkers, and both compilers; `check` and `compile` imply FX-26.
    let (ok, out) = fixpt(&["check", file], "");
    assert!(ok && out.contains("int ! (read (globals len))") && out.ends_with("; both checkers agree\n"), "{out}");
    let (ok, out) = fixpt(&["--check", "(+ 1 #t)"], "");
    assert!(!ok && out.contains("! <argument>:1:6:"), "{out}");
    let (ok, out) = fixpt(&["compile", "-"], "(define f (subr pure (int) int) (lambda (x) (+ x 1))) (f 2)");
    assert!(ok && out.contains("its register code") && out.ends_with("; both compilers made this\n"), "{out}");
    // A `.fx` file is FX-26, and a whole program.
    let (ok, out) = fixpt(&["eval", file], "");
    assert!(ok && shows(&out, "3", "int"), "{out}");
    let (ok, out) = fixpt(&["--machine", "fx-cells-rsinterp", "--eval", "(+ 1 2)"], "");
    assert!(ok && shows(&out, "3", ""), "{out}");
}

/// `check --reps` (kayak's request): a line for each name defined, a
/// `define-rec`'s each, with its type's rep in hexadecimal, read back as
/// the rep `--reps=text` writes; none for an expression; and a form
/// refused ends them, and then 1.
#[test]
fn check_reps_gives_each_definitions_rep() {
    let program = include_str!("programs/check-reps.fx");
    let (ok, out) = fixpt(&["check", "--reps", "-"], program);
    let lines: Vec<&str> = out.lines().collect();
    assert!(!ok && lines.len() == 3, "{out}");
    let (ok, text) = fixpt(&["check", "--reps=text", "-"], program);
    let texts: Vec<&str> = text.lines().collect();
    assert!(!ok && texts.len() == 3 && texts[0] == "n (base int)", "{text}");
    for ((line, readable), name) in lines.iter().zip(&texts).zip(["n", "even?", "odd?"]) {
        let hex = line.strip_prefix(&format!("{name} ")).unwrap_or_else(|| panic!("{line}"));
        let bytes: Vec<u8> = (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect();
        let rep = fixpt_reps::binary::decode(&bytes, true).unwrap();
        assert_eq!(format!("{name} {}", fixpt_reps::text::write(&rep)), *readable);
    }
    let (ok, out) = fixpt(&["check", "--reps=binary", "-"], program);
    assert!(!ok && out.is_empty(), "{out}");
}

/// `car` of `nil`, whose type (a list) allows it, traps on every machine
/// instead of reading below address 0: machine code used to load from the
/// pair without a look at it, and crashed.
#[test]
fn car_of_nil_traps_on_every_machine() {
    for (m, text) in on_every_machine("(define xs (listof int @heap) nil)\n(car xs)\n") {
        assert!(text.contains("pair-car") || text.contains("car or cdr of a non-pair") || text.contains("expected a pair"), "{m:?}: {text}");
    }
}

/// A call that fails fails on every machine, its value used or not
/// (`DONE.md` §85): the lowering once claimed `(pure)` of a `begin`'s
/// `(error …)`, `(quotient 1 0)` and `(car nil)`, and the bytecode compiler
/// dropped them, so `rs-scheme-vm` gave 3 where the others failed.
#[test]
fn an_unused_failing_call_still_fails_on_every_machine() {
    for call in ["(error \"boom\")", "(quotient 1 0)", "(car (the (listof int @heap) nil))"] {
        let program = format!("(define f (subr pure () int) (lambda () (begin {call} 3)))\n(f)\n");
        for (m, text) in on_every_machine(&program) {
            assert!(!shows(&text, "3", "int"), "{call} on {m:?} did not fail: {text}");
        }
    }
}

/// A standard operation as a value, of any runtime primitive's
/// (`char-downcase`), on every machine; `parse-nat` of a bad radix fails
/// there, instead of panicking (`programs/standard-values.fx`).
#[test]
fn standard_values_and_parse_nat_on_every_machine() {
    for (m, text) in on_every_machine(include_str!("programs/standard-values.fx")) {
        assert!(shows(&text, "\"hello\"", "string"), "{m:?}: {text}");
        assert!(shows(&text, "254", "int"), "{m:?}: {text}");
        assert!(text.contains("a radix is from 2 to 36"), "{m:?}: {text}");
    }
}

/// Past a fixnum, an `int` is a bignum alike on every machine, the lowered
/// program too (`programs/overflow.fx`).
#[test]
fn ints_are_bignums_on_every_machine() {
    for (m, text) in on_every_machine(include_str!("programs/overflow.fx")) {
        assert!(shows(&text, "1180591620717411303424", "int"), "{m:?}: {text}");
    }
}

/// The fixed-width integers wrap alike on every machine
/// (`programs/fixed-width.fx`).
#[test]
fn fixed_width_integers_on_every_machine() {
    for (m, text) in on_every_machine(include_str!("programs/fixed-width.fx")) {
        assert_eq!(values_shown(&text), ["1335831723", "-2147483648", "1", "(-4 1073741820 -1)"], "{m:?}: {text}");
    }
}

/// `fixpt eval --raw`: the last form's string, its characters exactly,
/// and nothing else; non-zero, and nothing on standard output, for a last
/// form that is no string or a run that fails (kayak's request,
/// 2026-10-11).
#[test]
fn eval_raw_prints_a_string_exactly() {
    let raw = |program: &str| {
        let mut child = Command::new(FIXPT)
            .args(["--dialect", "fx26", "eval", "--raw", "-"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("fixpt starts");
        use std::io::Write as _;
        child.stdin.take().expect("piped").write_all(program.as_bytes()).expect("writes");
        child.wait_with_output().expect("finishes")
    };
    let out = raw("(define x int 1)\n\"a\\nb\\\"c\\x7;\"\n");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.stdout, b"a\nb\"c\x07");
    for program in ["(define x int 1)\nx\n", "(string-append \"a\" (car (the (listof string @r) nil)))\n"] {
        let out = raw(program);
        assert!(!out.status.success() && out.stdout.is_empty(), "{program}: {}", String::from_utf8_lossy(&out.stdout));
    }
}

/// Literals of `i64` and `u64`, past a fixnum too, alike on every machine
/// (`fixpt-fx26`'s `programs/sizes/fixed-width-64-literals.fx`).
#[test]
fn fixed_width_64_literals_on_every_machine() {
    for (m, text) in on_every_machine(include_str!("../../fixpt-fx26/tests/programs/sizes/fixed-width-64-literals.fx")) {
        assert!(shows(&text, "(3 9223372036854775805 18446744073709551615 -9223372036854775808)", ""), "{m:?}: {text}");
    }
}

/// Unions' shape predicates and `typecase` alike on every machine, no
/// shape taken for another (`programs/unions.fx`).
#[test]
fn union_shapes_on_every_machine() {
    for (m, text) in on_every_machine(include_str!("programs/unions.fx")) {
        assert_eq!(values_shown(&text), ["(1 2 1 2 3 9 500 -1 7)", "(2 50 -1 7)", "(0 0 0 1 0 1 1 0)", "(0 42)", "(2 1 3 3 1 7)"], "{m:?}: {text}");
    }
}

/// Quoted data interned alike on every machine (`programs/quote-identity.fx`):
/// a quote is one object, as an equal quote and a quasiquote's constant
/// part are; a quasiquote with an unquote is made anew each time.
#[test]
fn quotes_interned_on_every_machine() {
    for (m, text) in on_every_machine(include_str!("programs/quote-identity.fx")) {
        assert!(shows(&text, "(#t #t #t #t #f)", ""), "{m:?}: {text}");
    }
}

/// The bits of `int`s alike on every machine, bignums too
/// (`programs/bitwise.fx`).
#[test]
fn bitwise_on_every_machine() {
    for (m, text) in on_every_machine(include_str!("programs/bitwise.fx")) {
        assert!(
            shows(&text, "(8 14 6 -6 48 -5 1180591620717411303424 1180591620717411303424 255 -18446744073709551617)", ""),
            "{m:?}: {text}"
        );
    }
}

/// `program` run by `fixpt eval` on every machine, all at once (each
/// loads the front end): each machine's options and what it printed, none
/// killed by a signal.
fn on_every_machine(program: &str) -> Vec<(&'static [&'static str], String)> {
    let machines: [&'static [&'static str]; 6] = [
        &["--fx26-machine", "rs-scheme-vm"],
        &["--fx26-machine", "fx-cells-rsinterp"],
        &["--fx26-machine", "fx-cells-asminterp"],
        &["--fx26-machine", "fx-cells-rsjit-cellcc"],
        &["--fx26-machine", "fx-regs-rsjit-cellcc"],
        &["--fx26-machine", "fx-cells-rsinterp-nativecc"],
    ];
    // Where no machine code runs, only the first two; where the native
    // convention does not (x86_64), all but the last.
    let here = if fixpt_native::NATIVE_CONVENTION_AVAILABLE {
        machines.len()
    } else if fixpt_native::CELLULAR_AVAILABLE {
        machines.len() - 1
    } else {
        2
    };
    let children: Vec<_> = machines
        .iter()
        .take(here)
        .map(|m| {
            let mut child = Command::new(FIXPT)
                .args(["--dialect", "fx26"])
                .args(*m)
                .args(["--dialect", "fx26", "eval", "-"])
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("fixpt starts");
            use std::io::Write as _;
            child.stdin.take().expect("piped").write_all(program.as_bytes()).expect("writes");
            (*m, child)
        })
        .collect();
    children
        .into_iter()
        .map(|(m, child)| {
            let out = child.wait_with_output().expect("finishes");
            let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.code().is_some(), "{m:?}: killed by a signal: {text}");
            (m, text)
        })
        .collect()
}

/// `--emacs` (`editors/emacs/fx26-mode.el`): no continuation prompt, and
/// `,at FILE LINE COL` makes the next form's errors name where it was
/// sent from; the form after it is the REPL's own again.
#[test]
fn the_fx26_repl_for_emacs_places_errors_where_forms_were_sent_from() {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(["--dialect", "fx26", "--emacs", "repl"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    let input = include_str!("programs/emacs-at.repl");
    child.stdin.take().expect("piped").write_all(input.as_bytes()).expect("writes");
    let out = child.wait_with_output().expect("finishes");
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(!stdout.contains("     | "), "a continuation prompt:\n{stdout}");
    assert!(shows(&stdout, "3", ""), "{stdout}");
    assert!(stderr.contains("/some dir/f.fx:41:8: argument 1 is a int"), "{stderr}");
    assert!(stderr.contains("<fx26:3>:1:6: argument 1 is a int"), "{stderr}");
}

/// At the REPL, a redefinition at another type leaves the definitions that
/// use the name out of date, as they were, until `,rerun-outdated` (TODO
/// §29): `g` keeps the old `f`, and so `h` works; run again while `f`
/// takes a string, `g` does not check and stays as it was; once `f` takes
/// an int again, it runs again, and `h` sees it. In the native convention,
/// so that both checkers defer.
#[test]
#[cfg_attr(not(target_arch = "aarch64"), ignore = "runs arm64 machine code")]
fn the_fx26_repl_reruns_outdated_definitions_when_asked() {
    use std::io::Write as _;
    let mut child = Command::new(FIXPT)
        .args(["--machine", "fx-regs-rsjit-nativecc", "repl"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    let input = include_str!("programs/rerun-outdated.repl");
    child.stdin.take().expect("piped").write_all(input.as_bytes()).expect("writes");
    let out = child.wait_with_output().expect("finishes");
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let said = |s: &str| assert!(stdout.contains(s), "not said: {s}\n{stdout}\n{stderr}");
    said("; out of date (1), using what was defined again: `g`; `,rerun-outdated` runs them again");
    assert!(shows(&stdout, "3", "int"), "not said: 3\n{stdout}\n{stderr}");
    said("; `g` uses `f`, defined again since at another type");
    said("; `g` stays out of date: argument 1 is a int, where a string is expected");
    said("; `g` redefined: every use sees the new one");
    assert!(shows(&stdout, "200", "int"), "not said: 200\n{stdout}\n{stderr}");
    said("fx26> ; nothing is out of date");
    assert!(!stdout.contains("run again, as they use it"), "{stdout}");
}

/// A word too long for a conditional branch to reach its end (PLAN.md B1):
/// `ocaml/boyer`'s largest register word is over 441,000 instructions,
/// and its branches to the trap stubs placed at its end panicked, "does
/// not fit 19 signed bits". Such a word is assembled again with long
/// branches; native code too long is refused and runs as cellular code.
#[test]
#[cfg_attr(not(target_arch = "aarch64"), ignore = "runs arm64 machine code")]
fn a_word_too_long_for_its_branches_runs() {
    let boyer = concat!(env!("CARGO_MANIFEST_DIR"), "/../../mllang-bench/fx/ocaml/boyer.fx");
    for convention in ["cellcc", "nativecc"] {
        let out = Command::new(FIXPT)
            .args(["--step-limit", "none", "--machine", &format!("fx-regs-rsjit-{convention}"), "eval", boyer])
            .output()
            .expect("fixpt runs");
        let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(values_shown(&stdout).last() == Some(&"30") && shows(&stdout, "30", "int"), "{convention}:\n{stdout}\n{stderr}");
    }
}

/// `fixpt front-end-files`: the front end's module files built in, then its
/// files in the order it joins them, each with its lines and path, then the
/// bootstrap's driver.
#[test]
fn front_end_files_lists_what_the_front_end_is_made_of() {
    let out = Command::new(FIXPT).arg("front-end-files").output().expect("fixpt runs");
    let text = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), fixpt_fx26::FRONT_END_MODULES.len() + fixpt_fx26::FRONT_END_FILES.len() + 1, "{text}");
    assert!(lines[0].contains("/eager-reader-types.fx "), "{text}");
    assert!(lines.last().is_some_and(|l| l.contains("/bootstrap.fx")), "{text}");
    for l in &lines {
        let path = l.split_whitespace().nth(1).expect("a path");
        assert!(std::path::Path::new(path).is_file(), "{path} is not a file");
    }
}

/// The FX-26 machines by name (`TODO.md` §78): with none named, the
/// fastest, `fx-regs-rsjit-nativecc` (`fast`); a bare `fixpt`, and `fixpt
/// fx26`, are the FX-26 REPL; an unknown name, and the parts' options that
/// are gone, are refused.
#[test]
fn fx26_machines_by_name() {
    let banner = |args: &[&str]| {
        let mut child = Command::new(FIXPT)
            .args(args)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("fixpt starts");
        use std::io::Write as _;
        child.stdin.take().expect("piped").write_all(b",q\n").expect("writes");
        let out = child.wait_with_output().expect("finishes");
        String::from_utf8_lossy(&out.stdout).lines().find(|l| l.contains("Machine:")).unwrap_or("").to_string()
    };
    // Where native code cannot run, the fastest that can.
    let fast = if fixpt_native::NATIVE_CONVENTION_AVAILABLE {
        "Machine: fx-regs-rsjit-nativecc;"
    } else if fixpt_native::CELLULAR_AVAILABLE {
        "Machine: fx-regs-rsjit-cellcc;"
    } else {
        "Machine: fx-cells-rsinterp;"
    };
    assert!(banner(&["fx26"]).contains(fast));
    assert!(banner(&["--dialect", "fx26", "repl"]).contains(fast));
    assert!(banner(&["--dialect", "fx26", "--fx26-machine", "fast", "repl"]).contains(fast));
    if fixpt_native::AVAILABLE {
        assert!(banner(&["--dialect", "fx26", "--fx26-machine", "fx-cells-fxjit-cellcc", "repl"]).contains("Machine: fx-cells-fxjit-cellcc;"));
    }
    assert!(banner(&[]).contains(fast), "a bare `fixpt` is the FX-26 REPL");
    assert!(banner(&["--machine", "fx-cells-rsinterp"]).contains("Machine: fx-cells-rsinterp;"));
    assert!(banner(&["--machine", "rs-scheme-vm", "repl"]).contains("Machine: rs-scheme-vm;"));
    for args in [&["--fx26-machine", "nope", "eval", "1"][..], &["--fx26-machine", "fast", "--fx26-run", "lower", "eval", "1"]] {
        let out = Command::new(FIXPT).args(args).output().expect("runs");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
    }    // `fixpt machines` lists them all, the default marked.
    let out = Command::new(FIXPT).arg("machines").output().expect("runs");
    let list = String::from_utf8_lossy(&out.stdout);
    assert!(list.lines().any(|l| l.starts_with('*') && fast.contains(l[1..].split_whitespace().next().unwrap_or("?"))), "{list}");
    assert!(list.contains("rs-scheme-vm") && list.contains("fx-cells-rsinterp-nativecc"), "{list}");
    // A misspelt option is refused, with the one meant.
    let out = Command::new(FIXPT).args(["--fix26-machine", "rs-scheme-vm", "eval", "1"]).output().expect("runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.code() == Some(2) && err.contains("did you mean `--fx26-machine`?"), "{err}");
}

/// `fixpt prewarm` makes both of the executable's caches of the front end,
/// and its reader's, each said; and with no cache, says it keeps none.
#[test]
fn prewarm_makes_both_caches_of_the_front_end() {
    let out = Command::new(FIXPT).arg("prewarm").output().expect("runs");
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{said}{}", String::from_utf8_lossy(&out.stderr));
    assert!(said.contains("the front end's register code"), "{said}");
    if fixpt_native::NATIVE_CONVENTION_AVAILABLE {
        assert!(said.contains("the front end's native code cached"), "{said}");
    }
    assert!(said.contains("the reader's lowering cached"), "{said}");
    let out = Command::new(FIXPT).arg("prewarm").env("FIXPT_NO_CACHE", "1").output().expect("runs");
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("keeps no cache"));
}

/// `fixpt FILE ARG...` runs FILE as `fixpt run FILE -- ARG...` does; a
/// `.fx` file is FX-26, a `.scm` file Scheme, with no `--dialect`.
#[test]
fn a_file_runs_by_its_name_alone() {
    let dir = std::env::temp_dir().join(format!("fixpt-file-alone-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    // Its arguments its own, an option's look-alike too.
    let fx = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/io/args-clock.fx");
    let out = Command::new(FIXPT).args([fx, "a", "--b"]).output().expect("runs");
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout) == "a;--b;", "{out:?}");
    let scm = dir.join("hello.scm");
    std::fs::write(&scm, "(display (+ 1 2))\n").expect("writes");
    let out = Command::new(FIXPT).arg(&scm).output().expect("runs");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "3", "{}", String::from_utf8_lossy(&out.stderr));
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module file's lambda typed `->*` whose type names what the file
/// imports: both checkers find its effect alike, where the type is made
/// again with the imports resolved.
#[test]
fn an_arrow_star_over_imported_types_checks_alike() {
    use std::io::Write as _;
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixpt-fx26/tests/programs/module-files");
    let mut child = Command::new(FIXPT)
        .args(["check", "-"])
        .current_dir(dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    let program = "(define b ((proj (load-module \"arrow-star-uses.fx\") @r)))\n((with b f) (lambda (y) y) 1)";
    child.stdin.take().expect("stdin is piped").write_all(program.as_bytes()).expect("can write");
    let out = child.wait_with_output().expect("fixpt finishes");
    let out = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.contains("(val f (subr (maxeff (read @r) spin)") && out.ends_with("; both checkers agree\n"), "{out}");
}

/// `compile --full-literals` (kayak's request, 2026-10-16): every literal
/// in full, read back exactly (`docs/fx26.md`, "The compile listing's
/// literals"), where the listing otherwise cuts one short.
#[test]
fn compile_writes_literals_in_full_when_asked() {
    let program = "(define s string \"a string longer than sixty characters, with \\\"quotes\\\" in it\")\n\
                   (define f f64 0.1)\n(string-length s)";
    let (ok, short) = fixpt(&["--fx26-machine", "fx-cells-rsinterp", "compile", "-"], program);
    assert!(ok && short.contains("…"), "{short}");
    let (ok, full) = fixpt(&["--fx26-machine", "fx-cells-rsinterp", "compile", "--full-literals", "-"], program);
    assert!(ok && !full.contains("…"), "{full}");
    assert!(full.contains("lit \"a string longer than sixty characters, with \\x22;quotes\\x22; in it\""), "{full}");
    assert!(full.contains("#f64x3fb999999999999a"), "{full}");
}

/// A type a whole program defines twice (`TODO.md` §34): warned of, by both
/// checkers alike, and on `eval`'s standard error at the second definition;
/// not refused, since every value sees the last, and no use mistakes one
/// for the other.
#[test]
fn a_type_defined_twice_is_warned_of() {
    let program = "(define-type t int)\n(define-type t bool)\n(define v (the t #t))\nv";
    let warning = "warning: `t` is defined as a type more than once; every value sees the last";
    let (ok, out) = fixpt(&["check", "-"], program);
    assert!(ok && out.starts_with(&format!("{warning}\n")) && out.ends_with("; both checkers agree\n"), "{out}");
    let mut child = Command::new(FIXPT)
        .args(["--dialect", "fx26", "eval", "-"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt starts");
    std::io::Write::write_all(&mut child.stdin.take().expect("piped"), program.as_bytes()).expect("can write");
    let out = child.wait_with_output().expect("fixpt finishes");
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    // `t` is `bool`'s alias, which abbreviates nothing: `bool` is shown.
    assert!(out.status.success() && shows(&stdout, "#t", "bool"), "{stdout}\n{stderr}");
    assert_eq!(stderr, format!("fixpt: <stdin>:2:1: {warning}\n"));
}

/// A program's names spelled as the front end's were (`TODO.md` §366),
/// each the program's own, by both checkers: a global `%template:x`,
/// shown (a template's check was named so, its line left out); a
/// generative type's `#:seal %none` and a `moduleof`'s binder `%none`
/// (the FX-26 checker's "none", refused there); a type `%pt`, shown by
/// its name (the step's types were named so, which no type was shown by);
/// and a file's `¤k`, which its macro names, imported (the FX-26 checker
/// took it to be `¤k`, held again). `programs/spelled-as-own.fx`.
#[test]
fn a_programs_names_spelled_as_the_front_ends_were_are_its_own() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/spelled-as-own.fx");
    let (ok, out) = fixpt(&["check", file], "");
    let want = "define %template:x : int ! pure\ndefine z : int ! (read (globals %template:x))\n\
                define %none : (subr pure (int) t) ! pure\ndefine un : (subr pure (t) int) ! pure\n\
                define v : int ! (read (globals %none un))\n\
                define h : (subr pure ((moduleof (abs t type) (val zero t))) int) ! pure\n\
                define p : %pt ! (alloc @heap)\n; both checkers agree\n";
    assert!(ok && out == want, "{out}");
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/stage/held-import.fx");
    let (ok, out) = fixpt(&["check", file], "");
    assert!(ok && out.contains("define v : int") && out.ends_with("; both checkers agree\n"), "{out}");
}

/// The standard bindings the front end alone names are its own, `§`
/// (`TODO.md` §366): a program's `%fasl-value`, which both checkers took
/// for a value of any type (each machine refused it only at run), and
/// `%written`, are unbound, by both checkers.
#[test]
fn the_front_ends_standard_bindings_are_its_own() {
    for (program, name) in [("(+ 1 (the int %fasl-value))", "%fasl-value"), ("(%written 'a)", "%written")] {
        let (ok, out) = fixpt(&["check", "-"], program);
        assert!(!ok && out.contains(&format!("unbound variable `{name}`")) && out.contains("; both checkers agree"), "{out}");
    }
}
