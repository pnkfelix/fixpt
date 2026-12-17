//! `mapping-lookup` (`TODO.md` §324; `docs/fx26.md`, "Mappings"): a key's
//! value or none, a sum, `programs/run/mapping-lookup.fx` on each machine
//! FX-26 runs on, the evaluator written in FX-26 among them, each giving
//! the same values; and a `tagcase` on the call allocating nothing on each
//! that compiles (the evaluator written in FX-26 does not), as
//! `FIXPT_GC_SUMMARY` reports: its entry read in place of the sum. And
//! `mapping-update!`; and keys of generative types, `#:identity-via-rep`.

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

fn path(name: &str) -> String {
    format!("{}/../fixpt-fx26/tests/programs/run/{name}", env!("CARGO_MANIFEST_DIR"))
}

/// What `fixpt --machine machine eval` of program `NAME` says, each line as
/// far as its type, but the lines of what the check found of an expression,
/// each before its value; and the millions of words it allocated.
fn run(machine: &str, name: &str) -> (Vec<String>, f64) {
    run_path(machine, &path(name))
}

/// The same, of the program at `path`.
fn run_path(machine: &str, path: &str) -> (Vec<String>, f64) {
    let name = path;
    let out = Command::new(FIXPT)
        .env("FIXPT_GC_SUMMARY", "1")
        .args(["--machine", machine, "eval", path])
        .output()
        .expect("fixpt runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let words = text
        .split(" M words allocated")
        .next()
        .and_then(|s| s.rsplit(' ').next())
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("{machine}, {name}: no summary in {text}"));
    (text.lines().filter(|l| !l.starts_with(';') && !l.starts_with(": ")).map(|l| l.split(" : ").next().unwrap_or(l).to_string()).collect(), words)
}

#[test]
fn lookups_on_every_machine() {
    let want = ["m", "ps", "#u", "look", "tag-of", "xy", "kept", "(10 20 -1 7 0 2 0)", "(found missing)", "(0 -1 0)", "(1 50)"];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || run(m, "mapping-lookup.fx").0))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// `mapping-update!` (`programs/run/mapping-update.fx`): counting; a
/// procedure that deletes its own key, empties the mapping or sets another
/// key before its value is written; its operands made once each, in order.
#[test]
fn updates_on_every_machine() {
    let want = ["counts", "add!", "#u", "(3 1 2)", "(30 2)", "(101 -1 1)", "(102 7 2)", "order", "note", "(45 5 4 3 2 1)"];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || run(m, "mapping-update.fx").0))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// `#:identity-via-rep` (`programs/run/identity-via-rep.fx`): a generative
/// type keying a mapping at top level, and one through a signature that
/// says so; and two of a file's module's in a product, `eqv?` on them
/// (`programs/identity-via-rep/main.fx`, here).
#[test]
fn identity_via_rep_on_every_machine() {
    let main = format!("{}/tests/programs/identity-via-rep/main.fx", env!("CARGO_MANIFEST_DIR"));
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| {
            let main = main.clone();
            (m, std::thread::spawn(move || [run(m, "identity-via-rep.fx").0, run_path(m, &main).0].concat()))
        })
        .collect();
    for (m, t) in runs {
        let got = t.join().expect("ran");
        for want in ["(x none)", "(12 0 1 0)", "40"] {
            assert!(got.iter().any(|l| l == want), "{m}: no `{want}` in {got:?}");
        }
    }
}

/// 200000 lookups by a `tagcase` on the call allocate what 10 do, to the
/// summary's tenth of a million words; bound by a `let` first, a sum each
/// that finds (half of them, some 0.4 M words), which shows the summary
/// sees a sum made.
#[test]
fn a_tagcase_on_a_lookup_allocates_nothing() {
    let compiling: Vec<_> = machines().into_iter().filter(|m| *m != "fx-ast-eval").collect();
    let runs: Vec<_> = compiling
        .into_iter()
        .map(|m| {
            (
                m,
                std::thread::spawn(move || {
                    ["mapping-lookup-few.fx", "mapping-lookup-many.fx", "mapping-lookup-kept.fx"].map(|f| run(m, f))
                }),
            )
        })
        .collect();
    for (m, t) in runs {
        let [few, many, kept] = t.join().expect("ran");
        assert_eq!(few.0.last(), Some(&"30".to_string()), "{m}");
        assert_eq!(many.0.last(), Some(&"600000".to_string()), "{m}");
        assert_eq!(kept.0.last(), Some(&"600000".to_string()), "{m}");
        assert!(many.1 - few.1 < 0.15, "{m}: {} M words allocated by 200000 lookups, {} by 10", many.1, few.1);
        assert!(kept.1 - few.1 > 0.25, "{m}: {} M words by 200000 kept, {} by 10: the summary missed the sums", kept.1, few.1);
    }
}

/// Walks (`programs/run/mapping-walk.fx`, `fx26:mappings.fx`): the same
/// order on every machine, a mapping's (a delete moving its last entry to
/// the place emptied) and an ordered one's (the order its keys were added,
/// through its holes dropped); and a walk that fails, once its mapping
/// gains a key mid-walk, and once read before its first step.
#[test]
fn walks_on_every_machine() {
    let want = [
        "ms",
        "mapping-fold",
        "mapping-for-each",
        "mapping-keys",
        "mapping-values",
        "mapping->list",
        "fill!",
        "drop!",
        "m",
        "#u",
        "(0 11 2 3 8 5 6 9)",
        "(0 110 20 30 80 50 60 90)",
        "((0 . 0) (11 . 110) (2 . 20) (3 . 30) (8 . 80) (5 . 50) (6 . 60) (9 . 90))",
        "440",
        "o",
        "om",
        "#u",
        "(0 3 6 9 12 15 18 21 24 27 2)",
        "(0 30 60 90 120 150 180 210 240 270 -2)",
        "#u",
        "((5 . 50))",
        "#u",
        "()",
        "4",
        "total",
        "64",
        "(0 1)",
    ];
    let changed = ["ms", "mapping-fold", "m", "filled", "! evaluation failed: mapping-walk: the mapping changed during the walk"];
    let nowhere = ["m", "filled", "! evaluation failed: mapping-walk: the walk is at no entry"];
    let runs: Vec<_> = machines()
        .into_iter()
        .map(|m| {
            (
                m,
                std::thread::spawn(move || {
                    [run(m, "mapping-walk.fx").0, run(m, "mapping-walk-changed.fx").0, run(m, "mapping-walk-nowhere.fx").0]
                }),
            )
        })
        .collect();
    for (m, t) in runs {
        let [walks, c, n] = t.join().expect("ran");
        assert_eq!(walks, want, "{m}");
        assert_eq!(c, changed, "{m}");
        assert_eq!(n, nowhere, "{m}");
    }
}
