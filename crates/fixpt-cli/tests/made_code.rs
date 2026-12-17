//! Code a program makes and runs (`TODO.md` §97, `docs/research/
//! declared-conventions.md`), on each machine FX-26 runs on: machine code a
//! program wrote into a bloblet, sealed into the code area and made a
//! native procedure, called from every machine that runs native code; and
//! on the one that runs none (the evaluator written in FX-26), the program's
//! own fallback. arm64's programs are `programs/made-code-arm64/`, x86_64's
//! `programs/made-code-x86_64/`, each the other's twin, to the convention
//! of its machine (`native-arm64.conv`, `native-x86_64.conv`).

use std::process::Command;

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

/// The programs' directory: this machine's twins.
const DIR: &str = if cfg!(target_arch = "x86_64") { "made-code-x86_64" } else { "made-code-arm64" };
/// The `target` clause of this machine's convention.
const TARGET: &str = if cfg!(target_arch = "x86_64") { "\"(target x86_64)\"" } else { "\"(target arm64)\"" };

/// The machines, the stencils only where this build found a nightly
/// compiler; and whether each runs the native code a
/// program makes, which is arm64's or x86_64's: elsewhere none does, and
/// each takes the program's fallback.
fn machines() -> Vec<(&'static str, bool)> {
    let stencils = !fixpt_native::stencil::opt_levels().is_empty();
    [
        ("rs-scheme-vm", true),
        ("fx-ast-eval", false),
        ("fx-cells-rsinterp", true),
        ("fx-cells-asminterp", true),
        ("fx-cells-rsjit-cellcc", true),
        ("fx-cells-fxjit-cellcc", true),
        ("fx-cells-stencils-cellcc", true),
        ("fx-regs-rsjit-cellcc", true),
        ("fx-regs-rsjit-nativecc", true),
        ("fx-regs-fxjit-cellcc", true),
        ("fx-regs-fxjit-nativecc", true),
    ]
    .into_iter()
    .filter(|(m, _)| stencils || !m.contains("stencils"))
    .filter(|(m, _)| fixpt_native::NATIVE_CONVENTION_AVAILABLE || !m.ends_with("nativecc"))
    .map(|(m, native)| (m, native && fixpt_native::NATIVE_CONVENTION_AVAILABLE))
    .collect()
}

/// `fixpt --fx26-machine machine eval` of `programs/DIR/name`: its last
/// `n` lines, a definition's its name, an expression's type line `: T`
/// without its effect, a value's or a failure's as it is.
fn values(machine: &str, name: &str, n: usize) -> Vec<String> {
    values_with(machine, name, n, &[])
}

/// The same, with these variables in the environment.
fn values_with(machine: &str, name: &str, n: usize, vars: &[(&str, &str)]) -> Vec<String> {
    let path = format!("{}/../fixpt-fx26/tests/programs/{DIR}/{name}", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(FIXPT).args(["--fx26-machine", machine, "eval", &path]).envs(vars.iter().copied()).output().expect("fixpt runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let lines: Vec<&str> = text.lines().collect();
    let short = |l: &&str| match l.split_once(" : ") {
        Some((name, _)) if !l.starts_with(": ") => name.to_string(),
        _ if l.starts_with(": ") => l.split(" ! ").next().unwrap_or(l).to_string(),
        _ => l.to_string(),
    };
    lines[lines.len().saturating_sub(n)..].iter().map(short).collect()
}

/// A leaf that adds two fixnums, and one that reads its own field, a pair,
/// across the collections a loop's allocation makes; the adder again,
/// passed as a procedure of the program's convention and called so.
#[test]
fn leaves_made_and_run() {
    let runs: Vec<_> = machines().into_iter().map(|(m, native)| (m, native, std::thread::spawn(move || values(m, "leaves.fx", 9)))).collect();
    for (m, native, t) in runs {
        let want = [": bool", if native { "#t" } else { "#f" }, ": int", "42", ": int", "41", "apply2", ": int", "40"];
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// A program that declares the convention it makes code to
/// (`define-convention`, `programs/made-code-arm64/declared.fx`): the native
/// convention, named so, its clauses as the program reads them, and a leaf
/// that subtracts, made at it.
#[test]
fn code_made_to_a_declared_convention() {
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values(m, "declared.fx", 4)))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), [": string", TARGET, ": int", "42"], "{m}");
    }
}

/// Typed calls of a made procedure in procedures, in tail position and
/// not (`programs/made-code-arm64/typed-calls.fx`): on the arm64 cellular
/// machines a typed tail call of one stopped ("no routine is numbered
/// 40"), and register code's `invoke` crashed.
#[test]
fn typed_calls_of_a_made_procedure() {
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values(m, "typed-calls.fx", 6)))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), [": int", "42", ": int", "42", ": int", "42"], "{m}");
    }
}

/// Code a program makes that is not a leaf (`programs/made-code-arm64/
/// frames.fx`): a frame with its stack map, the stack's limit, a million
/// pairs by `cons` across collections, fuel and `poll`, and a call of a
/// procedure it is given, native or not; and made at every depth of a
/// recursion. The bytecode VM's procedures cannot be called back, which it
/// says. Then on two machines with time slices of 3, a small nursery and a
/// small stack cache, where the made code's own entry passes the stack's
/// limit (`overflow`).
#[test]
fn code_with_a_frame_made_and_run() {
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values(m, "frames.fx", 4)))).collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        if m == "rs-scheme-vm" {
            assert!(got.last().is_some_and(|l| l.contains("cannot call back a procedure of the bytecode VM")), "{m}: {got:?}");
            continue;
        }
        assert_eq!(got, [": int", "500000500000", ": int", "165055"], "{m}");
    }
    let stress = [("FIXPT_SLICE", "3"), ("FIXPT_NURSERY", "4096"), ("FIXPT_NATIVE_STACK_CACHE", "1024")];
    for m in ["fx-cells-rsinterp", "fx-regs-rsjit-nativecc"] {
        assert_eq!(values_with(m, "frames.fx", 4, &stress), [": int", "500000500000", ": int", "165055"], "{m}, stressed");
    }
}

/// Code made by a generator that reads the convention as data
/// (`programs/made-code-arm64/generated.fx`, `fx26:convention.fx`): `frames.fx`'s
/// procedure, every register, offset, tag and routine's entry taken from
/// the declaration read as a `convention`. It is word for word (on x86_64,
/// byte for byte) the code `frames.fx` writes out, and runs as that does.
#[test]
fn code_made_from_the_convention_read_as_data() {
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values(m, "generated.fx", 4)))).collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        if m == "rs-scheme-vm" {
            assert!(got.last().is_some_and(|l| l.contains("cannot call back a procedure of the bytecode VM")), "{m}: {got:?}");
            continue;
        }
        assert_eq!(got, [": int", "500000500000", ": int", "165055"], "{m}");
    }
    let dir = format!("{}/../fixpt-fx26/tests/programs/{DIR}", env!("CARGO_MANIFEST_DIR"));
    let frames = std::fs::read_to_string(format!("{dir}/frames.fx")).expect("reads");
    // Each line's words (or bytes) before its comment, to the list's end.
    let written: Vec<&str> = frames
        .lines()
        .skip_while(|l| !l.trim_end().ends_with("(list"))
        .skip(1)
        .map(|l| l.split(';').next().unwrap_or("").split_whitespace().map(|w| w.trim_end_matches(')')).filter(|w| w.parse::<u32>().is_ok()).collect::<Vec<_>>())
        .take_while(|ws| !ws.is_empty())
        .flatten()
        .collect();
    assert_eq!(written.len(), if cfg!(target_arch = "x86_64") { 235 } else { 51 });
    let generated = std::fs::read_to_string(format!("{dir}/generated.fx")).expect("reads");
    let path = format!("{}/generated-words.fx", env!("CARGO_TARGET_TMPDIR"));
    let made = if cfg!(target_arch = "x86_64") { "(code-bytes conv)" } else { "(build-code conv)" };
    std::fs::write(&path, format!("{generated}\n{made}\n")).expect("writes");
    let out = Command::new(FIXPT).args(["--fx26-machine", "fx-regs-rsjit-nativecc", "eval", &path]).output().expect("fixpt runs");
    let text = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = text.lines().collect();
    let last = lines.last().copied().unwrap_or("");
    assert!(lines.len() >= 2 && lines[lines.len() - 2].starts_with(": (listof int "), "{text}");
    let made: Vec<&str> = last.trim_matches(['(', ')']).split(' ').collect();
    assert_eq!(made, written, "{last}");
}

/// A primitive reached by made code through a field of its code bloblet,
/// not by a number (`programs/made-code-arm64/linked.fx`): `*`, the standard
/// operation as a value, then a procedure of the program's own, each
/// called by the code that holds it; a hundred thousand calls, `poll`
/// among them. Then on two machines with time slices of 3 and a small
/// nursery. On the bytecode VM, whose `*` is its primitive object, native
/// code called that out of the machine's reach ("a call of what is not a
/// procedure"); a simple primitive now runs as it is.
#[test]
fn a_primitive_reached_through_a_field() {
    let want = [": int", "49", ": int", "333338333350000", ": int", "48"];
    let runs: Vec<_> = machines().into_iter().filter(|(m, _)| *m != "rs-scheme-vm").map(|(m, _)| (m, std::thread::spawn(move || values(m, "linked.fx", 6)))).collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        assert_eq!(got, want, "{m}");
    }
    // The bytecode VM calls the primitive (a simple one needs no machine),
    // and cannot be called back for the program's own procedure.
    let got = values("rs-scheme-vm", "linked.fx", 6);
    assert_eq!(got[..5], want[..5], "{got:?}");
    assert!(got[5].contains("cannot call back a procedure of the bytecode VM"), "{got:?}");
    let stress = [("FIXPT_SLICE", "3"), ("FIXPT_NURSERY", "4096"), ("FIXPT_NATIVE_STACK_CACHE", "1024")];
    for m in ["fx-cells-rsinterp", "fx-regs-rsjit-nativecc"] {
        assert_eq!(values_with(m, "linked.fx", 6, &stress), want, "{m}, stressed");
    }
}

/// A bloblet made by made code, by the convention's `bloblet` routine
/// (`programs/made-code-arm64/allocated.fx`): its fields stored, twenty thousand
/// kept across the collections their making makes, and a size it refuses,
/// the trap.
#[test]
fn a_bloblet_made_by_the_routine() {
    let want = [": string", "\"made 24 24\"", ": int", "1000000", ": string"];
    let refused = "no bloblet of -1 bytes and 2 fields";
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values(m, "allocated.fx", 6)))).collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        assert_eq!(got[..5], want, "{m}");
        assert!(got[5].contains(refused), "{m}: {got:?}");
    }
    let stress = [("FIXPT_SLICE", "3"), ("FIXPT_NURSERY", "4096"), ("FIXPT_NATIVE_STACK_CACHE", "1024")];
    for m in ["fx-cells-rsinterp", "fx-regs-rsjit-nativecc"] {
        let got = values_with(m, "allocated.fx", 6, &stress);
        assert_eq!(got[..5], want, "{m}, stressed");
        assert!(got[5].contains(refused), "{m}, stressed: {got:?}");
    }
}

/// A store into an object made code is given, with each barrier this
/// implementation supports (`TODO.md` §347, `programs/made-code-arm64/
/// barrier.fx`): the cards' after the store, and the routine's before it
/// with its tests in line; new strings and fixnums stored into bloblets
/// collections made old, a minor collection after nearly every one in a
/// nursery of 4096 words, each field still holding what was stored. Then
/// the checking mode: the runtime's `check` at every store agreeing with
/// the declared skips, and failing at the first store a wrong fast path
/// (one that always skips) passed.
#[test]
fn a_store_with_each_barrier_into_an_old_object() {
    let small = [("FIXPT_NURSERY", "4096")];
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values_with(m, "barrier.fx", 8, &small)))).collect();
    for (m, t) in runs {
        // The last form's type, no value, then why it failed.
        let got = t.join().expect("ran");
        assert_eq!(got[..7], [": int", "3000", ": int", "3000", ": int", "3000", ": int"], "{m}");
        assert!(got[7].contains("the barrier's skip 1 passed a store that needs the barrier"), "{m}: {got:?}");
    }
}

/// An allocation made in line, in each state of the heap (`TODO.md` §350,
/// `programs/made-code-x86_64/heap.fx`): a list 100000 long, each pair made
/// by `cvx-bump` after a recursive call, or by `cons`, in fixpt's own state
/// and in the one that holds the heap's next word and limit in registers
/// (`held-cons`, `held-poll`, `held-overflow`), each entered from fixpt's;
/// collections in a nursery of 4096 words, and a stack cache of 1024 words,
/// its frames flushed and returned into. On arm64, fixpt's own state only:
/// it supports no convention that holds the heap in registers.
#[test]
fn a_heap_allocated_in_line_in_each_state() {
    let small = [("FIXPT_NURSERY", "4096"), ("FIXPT_NATIVE_STACK_CACHE", "1024")];
    let n = if cfg!(target_arch = "x86_64") { 2 } else { 1 };
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values_with(m, "heap.fx", 2 * n, &small)))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), [": int", "5000050000"].repeat(n), "{m}");
    }
}

/// Procedures of the other state and the program's meeting through the
/// adapters the checkers insert (`TODO.md` §352, `programs/made-code-x86_64/
/// states.fx`): `walk`, made code holding the heap's next word and limit in
/// registers, called by the program, as `fx`, as `native`, through a
/// procedure polymorphic in its argument's convention and from a small
/// procedure's body; given the program's procedure, which allocates, as
/// one of its state; collections moving the heap under it and the stack
/// cache flushing its frames. x86_64's alone: arm64's runtime has no second
/// state. On the bytecode VM, `walk`'s call of the program's procedure is
/// refused, as any call back from native code is.
#[cfg(target_arch = "x86_64")]
#[test]
fn procedures_of_another_state_called_and_given() {
    let small = [("FIXPT_NURSERY", "4096"), ("FIXPT_NATIVE_STACK_CACHE", "1024")];
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values_with(m, "states.fx", 16, &small)))).collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        if m == "rs-scheme-vm" {
            assert!(got[15].contains("native code cannot call back a procedure of the bytecode VM"), "{m}: {got:?}");
            continue;
        }
        // The values and their types, past the names of the definitions among them.
        let values: Vec<&String> = got.iter().filter(|l| l.starts_with(": ") || l.bytes().all(|b| b.is_ascii_digit())).collect();
        assert_eq!(values, [": int", "600030000"].repeat(6), "{m}: {got:?}");
    }
}

/// Both machines' declarations, read as data (`fx26:convention.fx`) on
/// this one and printed back clause for clause: arm64's registers and
/// x86_64's, and x86_64's places in the state (`(state reg4)`, `(state
/// fuel)`, …) and its `pushed` return address; and each with the barrier
/// that calls a routine before a store (§347); and x86_64's that holds the
/// heap's next word and limit in registers (§350).
#[test]
fn both_declarations_read_as_data() {
    for target in ["arm64", "x86_64", "arm64-before", "x86_64-before", "x86_64-held"] {
        let conv = std::fs::read_to_string(format!("{}/../fixpt-runtime/src/native-{target}.conv", env!("CARGO_MANIFEST_DIR"))).expect("reads");
        let lines: Vec<String> = conv.lines().map(|l| format!("{l:?}")).collect();
        let program = format!(
            "(define cv (load-input \"fx26:convention.fx\"))\n(define ts (listof string acyclic) (the (listof string acyclic) (list {})))\n(tagcase ((with cv cv-read-clauses) ts) (ok c (extract c target)) (refused w w))\n",
            lines.join(" ")
        );
        let path = format!("{}/read-{target}.fx", env!("CARGO_TARGET_TMPDIR"));
        std::fs::write(&path, program).expect("writes");
        let out = Command::new(FIXPT).args(["--fx26-machine", "fx-cells-rsinterp", "eval", &path]).output().expect("fixpt runs");
        let text = String::from_utf8_lossy(&out.stdout);
        let machine = target.trim_end_matches("-before").trim_end_matches("-held");
        let last: Vec<&str> = text.lines().rev().take(2).collect();
        let said = last.len() == 2 && last[0] == format!("{machine:?}") && last[1].starts_with(": string ");
        assert!(said, "{target}: {text}{}", String::from_utf8_lossy(&out.stderr));
    }
}

/// A closure of the program's passed to made code as a procedure of the
/// native convention, called there with no test of what it is
/// (`programs/made-code-arm64/callback.fx`, `TODO.md` §348): an adapter
/// that runs it; on the bytecode VM, the Scheme procedure itself, whose
/// code field is the `foreign` stub, so `foreign` refuses the call.
#[test]
fn a_closure_passed_as_native_code_runs_or_is_refused() {
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values(m, "callback.fx", 2)))).collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        if m == "rs-scheme-vm" {
            assert_eq!(got[0], ": int", "{m}: {got:?}");
            assert!(got[1].contains("native code cannot call back a procedure of the bytecode VM"), "{m}: {got:?}");
            continue;
        }
        assert_eq!(got, [": int", "43"], "{m}");
    }
}

/// Every procedure's code runs (`docs/research/code-stubs.md`,
/// `programs/made-code-arm64/stubs.fx`): made code declared with
/// `(code-always-runs)` calls what it is given with no test, its code at
/// its field 2 plus the code distance, native code or a stub that enters
/// `foreign`. Given a primitive, a continuation, and a closure kept
/// cellular, a word's: on the bytecode VM, its own primitive, and its
/// continuation, which `foreign` refuses as it always has. Then on two
/// machines with time slices of 3 and a small nursery.
#[test]
fn every_procedures_code_runs() {
    // The values, past a machine's note that the closure stays cellular.
    let values = |m: &str, vars: &[(&str, &str)]| {
        let got: Vec<String> = values_with(m, "stubs.fx", 8, vars).into_iter().filter(|l| !l.starts_with("; ")).collect();
        got[got.len().saturating_sub(6)..].to_vec()
    };
    let runs: Vec<_> = machines().into_iter().map(|(m, _)| (m, std::thread::spawn(move || values(m, &[])))).collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        if m == "rs-scheme-vm" {
            // The first value, the second's type, and why it failed.
            assert_eq!(got[2..5], [": int", "-42", ": int"], "{m}: {got:?}");
            assert!(got[5].contains("a call of what is not a procedure"), "{m}: {got:?}");
            continue;
        }
        assert_eq!(got, [": int", "-42", ": int", "42", ": int", "42"], "{m}");
    }
    let stress = [("FIXPT_SLICE", "3"), ("FIXPT_NURSERY", "4096"), ("FIXPT_NATIVE_STACK_CACHE", "1024")];
    for m in ["fx-cells-rsinterp", "fx-regs-rsjit-nativecc"] {
        assert_eq!(values(m, &stress), [": int", "-42", ": int", "42", ": int", "42"], "{m}, stressed");
    }
}
