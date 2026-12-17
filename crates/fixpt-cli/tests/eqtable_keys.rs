//! Tables keyed by value and by structure, `(identity-of T)` (`TODO.md`
//! §317; `docs/fx26.md`, "Identity"): `programs/run/eqtable-keys.fx` on
//! each machine FX-26 runs on, the evaluator written in FX-26 among them,
//! each giving the same values: equal keys one entry, made however.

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
fn keys_by_value_and_by_structure_on_every_machine() {
    let want = [
        "syms",
        "kws",
        "ints",
        "floats",
        "p50",
        "p48",
        "#u",
        // Symbols, keywords, bignums, floats: counts, and what a key made
        // again finds (0.0 and -0.0 two keys).
        "(2 2 1 2 1 2 3 3 1)",
        "strs",
        "#u",
        "texts",
        "#u",
        // Strings and `utf8`, by their contents.
        "(2 2 0 1 3)",
        "pts",
        "#u",
        "circle",
        "rect",
        "shapes",
        "#u",
        "lists",
        "#u",
        // Products, sums (one deleted), frozen lists.
        "(2 2 1 2 0 3 2 4)",
        "slots",
        "a",
        "b",
        "#u",
        // A product whose ref is compared by identity.
        "(2 2)",
        "leaf",
        "node",
        "trees",
        "#u",
        "nan",
        "f3",
        "u8s",
        "ms",
        "s1",
        "#u",
        // A recursive datatype; a NaN one key; an `f32`, a `u8`; a string
        // at a region by identity.
        "(2 2 4 5 1 1 2 3)",
        // Witnesses: the descriptions the tables read.
        "(5 1 2)",
        "(9 0 (6 (leaf (5 1)) (node (5 (10 0) (10 0)))))",
    ];
    let runs: Vec<_> = machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "eqtable-keys.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}

/// Keys whose descriptions name types within named types, as a table's
/// plan compiles them (`TODO.md` §324, step 4): `programs/run/mapping-plan-shapes.fx`
/// on each machine, each giving the same values.
#[test]
fn keys_of_named_types_within_named_types_on_every_machine() {
    let want = [
        "grids",
        "#u",
        // Lists of lists: counts, and what a key made again finds.
        "(4 2 3 0 5)",
        "bud",
        "stem",
        "roses",
        "#u",
        // A rose tree, its list of itself within it.
        "(4 2 3 5 0)",
        // `eqv?` by the same plan.
        "(#t #f #t #f)",
        "cells",
        "key",
        "fill!",
        "found",
        // A product of a sum and a list, 3000 keys, each found again.
        "(3000 3000 -1)",
    ];
    let runs: Vec<_> =
        machines().into_iter().map(|m| (m, std::thread::spawn(move || values(m, "mapping-plan-shapes.fx")))).collect();
    for (m, t) in runs {
        assert_eq!(t.join().expect("ran"), want, "{m}");
    }
}
