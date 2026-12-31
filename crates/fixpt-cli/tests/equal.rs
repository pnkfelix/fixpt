//! `equal?` (`TODO.md` §321; `programs/run/equal.fx`): two data at any
//! regions, cyclic or not, the same tree, on each machine FX-26 runs on,
//! the evaluator written in FX-26 among them, each giving the same values;
//! and `eqv-by?` and `eqv?` (§322; `programs/run/eqv.fx`), two values
//! compared as a table by `(identity-of T)` compares its keys.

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
/// line as far as its type, but the lines of what the check found of an
/// expression, each before its value.
fn values(machine: &str, name: &str) -> Vec<String> {
    let path = format!("{}/../fixpt-fx26/tests/programs/run/{name}", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(FIXPT).args(["--machine", machine, "eval", &path]).output().expect("fixpt runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    text.lines().filter(|l| !l.starts_with(": ")).map(|l| l.split(" : ").next().unwrap_or(l).to_string()).collect()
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

#[test]
fn values_compare_as_table_keys_on_every_machine() {
    let want = [
        "big",
        "nan",
        // Atoms by value: a bignum, floats by their bits, a symbol, a
        // string and a `utf8` by contents.
        "(#t #f #t #f #t #t #t #t)",
        "leaf",
        "node",
        // Products, sums and frozen lists by structure.
        "(#t #f #t #f #t #f)",
        "a",
        "b",
        // Refs by identity, within a product too.
        "(#f #t #t #f)",
        "floats",
        "#u",
        // A table of floats: the NaNs one entry, -0.0 another.
        "(2 2)",
        "same-int?",
        "same-slot?",
        // `eqv?`, its witness its operands' type: within procedures, and of
        // strings, floats, frozen lists, sums and refs.
        "(#t #f #t #f #t #t #f #t #f #f)",
    ];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "eqv.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// The calls given a description no program writes (`TODO.md` §358;
/// `programs/run/described-proj.fx`), written with `proj`, each run as the
/// forms are, on every machine; and a description written as an operand,
/// refused at the call, so that it never reaches the runtime's tables or
/// its reader of bytes (`programs/datum/*-forged.fx`).
#[test]
fn descriptions_are_the_checkers_on_every_machine() {
    let want = ["m", "4", "(#t #f #t #t)", "(7 8)"];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "described-proj.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
    let forged = [
        ("identity-of-forged.fx", "5:58: unbound variable `%identity-of`"),
        ("eqv-forged.fx", "5:19: argument 1 is a datum, where a (identity int) is expected"),
        ("data-forged.fx", "5:26: argument 1 is a datum, where a (datarep int) is expected"),
    ];
    for m in machines() {
        for (name, why) in forged {
            let path = format!("{}/../fixpt-fx26/tests/programs/datum/{name}", env!("CARGO_MANIFEST_DIR"));
            let out = Command::new(FIXPT).args(["--machine", m, "eval", &path]).output().expect("fixpt runs");
            let text = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success() && text.contains(why), "{m} {name}: {text}");
        }
    }
}

/// `equal?` as its operands' types say it runs (`TODO.md` §326, 3;
/// `programs/run/equal-kinds.fx`): `eq?`, `=`, `string=?`, `utf8=?`,
/// `bytevector=?`, or itself, each giving what `equal?` would, on every
/// machine, the evaluator written in FX-26 (which runs `equal?` itself)
/// among them.
#[test]
fn equal_runs_as_its_operands_types_say_on_every_machine() {
    let mut want: Vec<String> = ["b", "syms", "ints", "strs", "texts", "bvs", "opt", "small", "wide", "lit", "both", "big", "s1", "v1"].map(String::from).to_vec();
    want.push("(1 0 1 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 1 2 0 1 0)".to_string());
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "equal-kinds.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// `eqv?` as its witness's description says it runs (`TODO.md` §326, 3;
/// `programs/run/eqv-kinds.fx`): `eq?`, `=`, `string=?`, `utf8=?`,
/// `bytevector=?`, or itself, each giving what `eqv?` would, on every
/// machine.
#[test]
fn eqv_runs_as_its_witness_says_on_every_machine() {
    let mut want: Vec<String> = ["b", "syms", "ints", "strs", "texts", "bvs", "opt", "refs", "flos", "lists", "both", "big", "s1", "v1", "r1"].map(String::from).to_vec();
    want.push("(1 0 1 1 0 1 0 1 0 1 0 1 1 0 1 0 0 1 1 0 1 0)".to_string());
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "eqv-kinds.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// `(string->symbol "name")` of a literal, made as the quote `'name`
/// (`TODO.md` §326, 2; `programs/run/string-symbol.fx`): the symbol one
/// made at run time is, a name written with bars and the empty one too, and
/// a program's own `string->symbol` still called, on every machine.
#[test]
fn literal_string_symbols_are_their_quotes_on_every_machine() {
    let want = ["b", "op-of", "made", "(1 2 3 0 1 1 0 1)"];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "string-symbol.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// Both checkers check `equal?`'s program, `datumof` and all: the standard
/// family's body read in the table of the checker `fixpt check` makes (a
/// table of its own: `Checker::own_kept`), where it once was syntax held in
/// the table the standard ones were defined in, and the check panicked.
#[test]
fn both_checkers_check_it() {
    let path = format!("{}/../fixpt-fx26/tests/programs/run/equal.fx", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(FIXPT).args(["check", &path]).output().expect("fixpt runs");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && text.contains("; both checkers agree"), "{text}{}", String::from_utf8_lossy(&out.stderr));
}
