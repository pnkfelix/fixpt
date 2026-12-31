//! FX-26: the tooling's own language. See `docs/fx26.md`.
//!
//! Step 1 of that plan: the kernel — KFX, the kernel of FX-87 that Jouvelot &
//! Gifford state their rules over, with the changes the design document lists
//! — and **control effects**. `(goto r)` is the effect of an expression that
//! may not return to its continuation; `(comefrom r)` of one that may keep its
//! continuation for later (PLDI '89, §3). `cwcc` carries them in its type, and
//! masking removes them under the paper's conditions (§5).
//!
//! Checking is bidirectional (`infer`): an expression is checked against a
//! type when one is expected, which supplies `lambda` parameter types and
//! solves the binders of a polymorphic operator, so that most `proj`s and
//! `plambda`s need not be written. Written out, they mean the same thing.
//!
//! This crate depends on neither FX-87 nor FX-91. It borrows FX-87's
//! algorithms — regions, subtyping, masking — by reading them; each place that
//! does says where from.

pub mod typed_cells;
pub mod logic;
pub mod ast;
pub mod chars;
pub mod debug_stack;

/// A module file of the front end's: its text, in the program; or, with
/// the feature `sources-outside` (the web's module, `docs/web.md`), empty,
/// and read where it is wanted from the directory `FIXPT_FX26_SOURCES`
/// names ([`built_in_module`]). A session started from the front end's
/// image reads none of them, and a page downloads them only to make it.
#[cfg(not(feature = "sources-outside"))]
macro_rules! module_text {
    ($file:literal) => {
        include_str!($file)
    };
}
#[cfg(feature = "sources-outside")]
macro_rules! module_text {
    ($file:literal) => {
        ""
    };
}

/// The eager reader, written in FX-26: see the file's own header. A module
/// file of the reader's regions, built in ([`FRONT_END_MODULES`]).
/// The parser's types, of the reader's regions and its own: a module file
/// of no state (`TODO.md` §68).
pub const PARSER_TYPES: &str = module_text!("parser-types.fx");

/// The types of `check-types.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_TYPES_TYPES: &str = module_text!("check-types-types.fx");

/// The types of `check-env.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_ENV_TYPES: &str = module_text!("check-env-types.fx");

/// The types of `check-print.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_PRINT_TYPES: &str = module_text!("check-print-types.fx");

/// The types of `check-unions.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_UNIONS_TYPES: &str = module_text!("check-unions-types.fx");

/// The types of `check-holds.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_HOLDS_TYPES: &str = module_text!("check-holds-types.fx");

/// The types of `check-read.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_READ_TYPES: &str = module_text!("check-read-types.fx");

/// The types of `check-syntax.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_SYNTAX_TYPES: &str = module_text!("check-syntax-types.fx");

/// The types of `check-subst.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_SUBST_TYPES: &str = module_text!("check-subst-types.fx");

/// The types of `check-generative.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_GENERATIVE_TYPES: &str = module_text!("check-generative-types.fx");

/// The types of `check-resolve.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_RESOLVE_TYPES: &str = module_text!("check-resolve-types.fx");

/// The types of `arm64.fx`: a module file of no state (`TODO.md` §68).
pub const ARM64_TYPES: &str = module_text!("arm64-types.fx");

/// The types of `convention.fx`: a module file of no state (`TODO.md` §97).
pub const CONVENTION_TYPES: &str = module_text!("convention-types.fx");
/// FX-26's standard core of a native convention, by target: generated from
/// fixpt's tables (`tests/layout.rs`).
pub const CONVENTION_STANDARD: &str = module_text!("convention-standard.fx");

/// The types of `x86_64.fx`: a module file of no state (`TODO.md` §68).
pub const X86_64_TYPES: &str = module_text!("x86_64-types.fx");

/// The types of `native.fx`: a module file of no state (`TODO.md` §68).
pub const NATIVE_TYPES: &str = module_text!("native-types.fx");

/// The signature of `layout.fx` as its clients use it (`TODO.md` §68).
pub const LAYOUT_TYPES: &str = module_text!("layout-types.fx");

/// The signature of `native-layout.fx` as its clients use it (`TODO.md`
/// §68).
pub const NATIVE_LAYOUT_TYPES: &str = module_text!("native-layout-types.fx");

/// The types of `compile.fx`: a module file of no state (`TODO.md` §68).
pub const COMPILE_TYPES: &str = module_text!("compile-types.fx");

/// The types of `compile-lift.fx`: a module file of no state (`TODO.md` §68).
pub const COMPILE_LIFT_TYPES: &str = module_text!("compile-lift-types.fx");

/// The types of `compile-exps.fx`: a module file of no state (`TODO.md` §68).
pub const COMPILE_EXPS_TYPES: &str = module_text!("compile-exps-types.fx");

/// The types of `compile-plan.fx`: a module file of no state (`TODO.md` §68).
pub const COMPILE_PLAN_TYPES: &str = module_text!("compile-plan-types.fx");

/// The types of `regcode.fx`: a module file of no state (`TODO.md` §68).
pub const REGCODE_TYPES: &str = module_text!("regcode-types.fx");

/// The types of `regcode-exps.fx`: a module file of no state (`TODO.md` §68).
pub const REGCODE_EXPS_TYPES: &str = module_text!("regcode-exps-types.fx");

/// The types of `regcode-helpers.fx`: a module file of no state (`TODO.md` §68).
pub const REGCODE_HELPERS_TYPES: &str = module_text!("regcode-helpers-types.fx");

/// The types of `regcode-modules.fx`: a module file of no state (`TODO.md` §68).
pub const REGCODE_MODULES_TYPES: &str = module_text!("regcode-modules-types.fx");

/// The types of `regcode-entry.fx`: a module file of no state (`TODO.md` §68).
pub const REGCODE_ENTRY_TYPES: &str = module_text!("regcode-entry-types.fx");

/// The types of `compile-programs.fx`: a module file of no state (`TODO.md` §68).
pub const COMPILE_PROGRAMS_TYPES: &str = module_text!("compile-programs-types.fx");

/// The signatures of `compile-twins.fx` and `compile-inline.fx` as their
/// clients use them (`TODO.md` §68).
pub const COMPILE_TWINS_TYPES: &str = module_text!("compile-twins-types.fx");
pub const COMPILE_INLINE_TYPES: &str = module_text!("compile-inline-types.fx");

/// The compiler's loop over a program's forms: a `load-input` file, which
/// the conductor applies to the modules it uses (`TODO.md` §68).
pub const COMPILE_PROGRAMS: &str = module_text!("compile-programs.fx");

/// `compile-inline.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const COMPILE_INLINE: &str = module_text!("compile-inline.fx");

/// `compile-twins.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const COMPILE_TWINS: &str = module_text!("compile-twins.fx");

/// `regcode-entry.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const REGCODE_ENTRY: &str = module_text!("regcode-entry.fx");

/// `regcode-core-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const REGCODE_CORE_TYPES: &str = module_text!("regcode-core-types.fx");

/// `regcode-core.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const REGCODE_CORE: &str = module_text!("regcode-core.fx");

/// `regcode-modules.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const REGCODE_MODULES: &str = module_text!("regcode-modules.fx");

/// `regcode-helpers.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const REGCODE_HELPERS: &str = module_text!("regcode-helpers.fx");

/// `regcode-places-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const REGCODE_PLACES_TYPES: &str = module_text!("regcode-places-types.fx");

/// `regcode-places.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const REGCODE_PLACES: &str = module_text!("regcode-places.fx");

/// `regcode-exps.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const REGCODE_EXPS: &str = module_text!("regcode-exps.fx");

/// `standard-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const STANDARD_TYPES: &str = include_str!("standard-types.fx");

/// `compile-plan.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const COMPILE_PLAN: &str = module_text!("compile-plan.fx");

/// `check-program-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_PROGRAM_TYPES: &str = module_text!("check-program-types.fx");

/// `compile-state-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const COMPILE_STATE_TYPES: &str = module_text!("compile-state-types.fx");

/// `compile-exps.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const COMPILE_EXPS: &str = module_text!("compile-exps.fx");

/// `compile-state.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const COMPILE_STATE: &str = module_text!("compile-state.fx");

/// `compile-lift.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const COMPILE_LIFT: &str = module_text!("compile-lift.fx");

/// The types of `check-modules.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_MODULES_TYPES: &str = module_text!("check-modules-types.fx");

/// The types of `check-subtype.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_SUBTYPE_TYPES: &str = module_text!("check-subtype-types.fx");

/// The types of `check-calls.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_CALLS_TYPES: &str = module_text!("check-calls-types.fx");

/// The types of `check-dependent.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_DEPENDENT_TYPES: &str = module_text!("check-dependent-types.fx");

/// The types of `check-bounds.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_BOUNDS_TYPES: &str = module_text!("check-bounds-types.fx");

/// The types of `check-infer.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_INFER_TYPES: &str = module_text!("check-infer-types.fx");

/// The types of `check-terminate.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_TERMINATE_TYPES: &str = module_text!("check-terminate-types.fx");

/// The types of `check-test-facts.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_TEST_FACTS_TYPES: &str = module_text!("check-test-facts-types.fx");

/// The types of `check-letrec.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_LETREC_TYPES: &str = module_text!("check-letrec-types.fx");

/// The types of `check-synth.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_SYNTH_TYPES: &str = module_text!("check-synth-types.fx");

/// The types of `check-modorder.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_MODORDER_TYPES: &str = module_text!("check-modorder-types.fx");

/// The types of `check-module-rules.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_MODULE_RULES_TYPES: &str = module_text!("check-module-rules-types.fx");
/// The types of `check-processes.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_PROCESSES_TYPES: &str = module_text!("check-processes-types.fx");
/// The types of `check-allof.fx`: a module file of no state (`TODO.md` §68).
pub const CHECK_ALLOF_TYPES: &str = module_text!("check-allof-types.fx");

/// `check-proofs-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_PROOFS_TYPES: &str = module_text!("check-proofs-types.fx");

/// `check-program.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_PROGRAM: &str = include_str!("check-program.fx");

/// `check-program-defs.fx`: what a program's top-level forms define, made by
/// [`CHECK_PROGRAM`] of the modules it is given (`TODO.md` §188).
pub const CHECK_PROGRAM_DEFS: &str = module_text!("check-program-defs.fx");

/// `check-reps.fx`: the checker's types as reps (`docs/research/heap-types.md`),
/// made by [`CHECK_PROGRAM`] of the modules it is given.
pub const CHECK_REPS: &str = module_text!("check-reps.fx");
/// The types of `check-reps.fx`: its signature.
pub const CHECK_REPS_TYPES: &str = module_text!("check-reps-types.fx");

/// `check-effects-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_EFFECTS_TYPES: &str = module_text!("check-effects-types.fx");

/// `check-errors-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_ERRORS_TYPES: &str = module_text!("check-errors-types.fx");

/// `check-expect-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_EXPECT_TYPES: &str = module_text!("check-expect-types.fx");

/// `check-read-descs-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_READ_DESCS_TYPES: &str = module_text!("check-read-descs-types.fx");

/// `check-rules-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_RULES_TYPES: &str = module_text!("check-rules-types.fx");

/// `reader-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const READER_TYPES: &str = module_text!("reader-types.fx");

/// `check-proofs.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_PROOFS: &str = module_text!("check-proofs.fx");

/// `check-rules.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_RULES: &str = module_text!("check-rules.fx");

/// `check-close-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_CLOSE_TYPES: &str = module_text!("check-close-types.fx");

/// `check-data-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_DATA_TYPES: &str = module_text!("check-data-types.fx");

/// `check-mask-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_MASK_TYPES: &str = module_text!("check-mask-types.fx");

/// `check-proving-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_PROVING_TYPES: &str = module_text!("check-proving-types.fx");

/// `check-logic-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_LOGIC_TYPES: &str = module_text!("check-logic-types.fx");

/// `check-specs-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_SPECS_TYPES: &str = module_text!("check-specs-types.fx");
/// `check-read-made-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_READ_MADE_TYPES: &str = module_text!("check-read-made-types.fx");

/// `check-module-rules.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_MODULE_RULES: &str = module_text!("check-module-rules.fx");
/// The checker's rules for processes and `par`: a `load-input` file, which
/// the conductor applies (`TODO.md` §68).
pub const CHECK_PROCESSES: &str = module_text!("check-processes.fx");
/// The checker's rules for `allof`: a `load-input` file, which the
/// conductor applies (`TODO.md` §68).
pub const CHECK_ALLOF: &str = module_text!("check-allof.fx");

/// `check-modorder.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_MODORDER: &str = module_text!("check-modorder.fx");

/// `check-synth.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_SYNTH: &str = include_str!("check-synth.fx");

/// `check-synth-parts.fx`: parts of the rules, made by
/// [`CHECK_SYNTH`] of the modules it is given (`TODO.md` §188).
pub const CHECK_SYNTH_PARTS: &str = module_text!("check-synth-parts.fx");

/// `check-blobrefs-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_BLOBREFS_TYPES: &str = module_text!("check-blobrefs-types.fx");

/// `check-blobrefs.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_BLOBREFS: &str = module_text!("check-blobrefs.fx");

/// `check-facts-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_FACTS_TYPES: &str = module_text!("check-facts-types.fx");

/// `check-facts.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_FACTS: &str = module_text!("check-facts.fx");

/// `check-letrec.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_LETREC: &str = module_text!("check-letrec.fx");

/// `check-test-facts.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_TEST_FACTS: &str = module_text!("check-test-facts.fx");

/// `check-sc-graphs-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_SC_GRAPHS_TYPES: &str = module_text!("check-sc-graphs-types.fx");

/// `check-terminate.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_TERMINATE: &str = module_text!("check-terminate.fx");

/// `check-sc-graphs.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_SC_GRAPHS: &str = module_text!("check-sc-graphs.fx");

/// `check-close.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_CLOSE: &str = module_text!("check-close.fx");

/// `check-binders-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_BINDERS_TYPES: &str = module_text!("check-binders-types.fx");

/// `check-infer.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_INFER: &str = module_text!("check-infer.fx");

/// `check-kinds-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_KINDS_TYPES: &str = module_text!("check-kinds-types.fx");

/// `check-binders.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_BINDERS: &str = module_text!("check-binders.fx");

/// `check-bounds.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_BOUNDS: &str = module_text!("check-bounds.fx");

/// `check-data.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_DATA: &str = module_text!("check-data.fx");

/// `check-dependent.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_DEPENDENT: &str = module_text!("check-dependent.fx");

/// `check-calls.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_CALLS: &str = module_text!("check-calls.fx");

/// `check-expect.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_EXPECT: &str = module_text!("check-expect.fx");

/// `check-sub-env-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_SUB_ENV_TYPES: &str = module_text!("check-sub-env-types.fx");

/// `check-subtype.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_SUBTYPE: &str = module_text!("check-subtype.fx");

/// `check-sub-env.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_SUB_ENV: &str = module_text!("check-sub-env.fx");

/// `check-modules-read-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_MODULES_READ_TYPES: &str = module_text!("check-modules-read-types.fx");

/// `check-modules.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_MODULES: &str = module_text!("check-modules.fx");

/// `check-modules-read.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_MODULES_READ: &str = module_text!("check-modules-read.fx");

/// `check-errors.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_ERRORS: &str = module_text!("check-errors.fx");

/// `check-kinds.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_KINDS: &str = module_text!("check-kinds.fx");

/// `check-mask.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_MASK: &str = module_text!("check-mask.fx");

/// `check-resolve.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_RESOLVE: &str = module_text!("check-resolve.fx");

/// `check-generative.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_GENERATIVE: &str = module_text!("check-generative.fx");

/// `check-read-helpers-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_READ_HELPERS_TYPES: &str = module_text!("check-read-helpers-types.fx");

/// `check-read-descs.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_READ_DESCS: &str = include_str!("check-read-descs.fx");

/// `check-read-ahead.fx`: what a program declares ahead, made by
/// [`CHECK_READ_DESCS`] of the modules it is given (`TODO.md` §188).
pub const CHECK_READ_AHEAD: &str = module_text!("check-read-ahead.fx");

/// `check-read-allof.fx`: an `allof` made of its members, made by
/// [`CHECK_READ_DESCS`] of the modules it is given (`TODO.md` §188).
pub const CHECK_READ_ALLOF: &str = module_text!("check-read-allof.fx");

/// `check-read-helpers.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_READ_HELPERS: &str = module_text!("check-read-helpers.fx");

/// `check-flat-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_FLAT_TYPES: &str = module_text!("check-flat-types.fx");

/// `check-flat.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_FLAT: &str = module_text!("check-flat.fx");

/// `check-proving.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_PROVING: &str = module_text!("check-proving.fx");

/// `check-logic.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_LOGIC: &str = module_text!("check-logic.fx");

/// `check-specs.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_SPECS: &str = module_text!("check-specs.fx");
/// `check-read-made.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_READ_MADE: &str = module_text!("check-read-made.fx");

/// `check-subst.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_SUBST: &str = module_text!("check-subst.fx");

/// `check-syntax.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_SYNTAX: &str = module_text!("check-syntax.fx");

/// `check-read.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_READ: &str = module_text!("check-read.fx");

/// `check-holds.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_HOLDS: &str = module_text!("check-holds.fx");

/// `check-unions.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_UNIONS: &str = module_text!("check-unions.fx");

/// `check-print-parts-types.fx`: types and signatures, a module file of no state (`TODO.md` §68).
pub const CHECK_PRINT_PARTS_TYPES: &str = module_text!("check-print-parts-types.fx");

/// `check-print.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_PRINT: &str = module_text!("check-print.fx");

/// `check-print-parts.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_PRINT_PARTS: &str = include_str!("check-print-parts.fx");

/// `check-sizes.fx`: sizes, linear, and what the facts in force say of them, made by
/// [`CHECK_PRINT_PARTS`] of the modules it is given (`TODO.md` §188).
pub const CHECK_SIZES: &str = module_text!("check-sizes.fx");

/// `check-env.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_ENV: &str = module_text!("check-env.fx");

/// `check-effects.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_EFFECTS: &str = module_text!("check-effects.fx");

/// `check-types.fx`: a `load-input` file, which the conductor applies (`TODO.md` §68).
pub const CHECK_TYPES: &str = include_str!("check-types.fx");

/// `check-types-arena.fx`: the arena of type nodes and their interning, made by
/// [`CHECK_TYPES`] of the tables it is given (`TODO.md` §188).
pub const CHECK_TYPES_ARENA: &str = module_text!("check-types-arena.fx");

/// Hash tables' types: a module file of no state (`TODO.md` §68).
pub const TABLE_TYPES: &str = module_text!("table-types.fx");

/// The eager reader's types, of its regions: a module file of no state,
/// which the reader and any of its clients load (`TODO.md` §68).
pub const EAGER_READER_TYPES: &str = module_text!("eager-reader-types.fx");

/// The eager reader's states, which hold its continuations: a module file
/// of no state, which only the reader loads, so that the types its clients
/// load mention no continuation.
pub const EAGER_READER_STATES: &str = module_text!("eager-reader-states.fx");

/// The eager reader's characters: what each is to the reader, and a
/// string's escapes; a module file of no state, which only the reader loads.
pub const EAGER_READER_CHARS: &str = module_text!("eager-reader-chars.fx");

/// `syn->datum`, apart from the reader: a module file of no state, which the
/// reader and the parser load, so that the parser loads no reader.
pub const SYN: &str = module_text!("syn.fx");

pub const EAGER_READER: &str = include_str!("eager-reader.fx");

/// The parser written in FX-26, which needs the reader's types: a module
/// file of the reader's regions and its own, loading the reader at them.
pub const PARSER: &str = include_str!("parser.fx");
/// The forms of processes and `par`, as syntax for the parser to parse.
pub const PARSER_FORMS: &str = module_text!("parser-forms.fx");

/// The parser's top-level forms, and a program of them.
pub const PARSER_TOP: &str = include_str!("parser-top.fx");

/// Each expression's identity, numbered after the parse (`ids.rs` the
/// Rust front end's alike). After [`PARSER_EXPS`], before [`PARSER_TOP`].
pub const PARSER_IDS: &str = module_text!("parser-ids.fx");

/// The parser's record of the files a program loads, its `include`s and its
/// shared loads: loaded by [`PARSER`], which gives on what it defines.
pub const PARSER_LOADS: &str = module_text!("parser-loads.fx");

/// The macros' kernel: the kernel's forms' syntax types and the keywords, as
/// data, which both expanders read (`macros.rs`, [`MACROS`]).
pub const MACROS_KERNEL: &str = module_text!("macros-kernel.fx");

/// What the expander asks of syntax, which no syntax type is of.
pub const MACROS_SYNTAX: &str = module_text!("macros-syntax.fx");
/// Text the expander writes and reads of its own: syntax written as the
/// reader reads it back, and a phase-1 form as it is held.
pub const MACROS_WRITTEN: &str = module_text!("macros-written.fx");
/// The expander's syntax types, read and compared (`macros.rs`'s first half).
pub const MACROS_TYPES: &str = module_text!("macros-types.fx");

/// The macros defined, and the nodes syntax is aligned into, with the
/// types of pattern variables and environments.
/// The environments the expander's walk resolves names in, abstract: their
/// levels and operations (`env-ops`), and two implementations of them, a
/// list of levels and each import's ribs indexed by name (`TODO.md` §234).
pub const MACROS_ENV_TYPES: &str = module_text!("macros-env-types.fx");
pub const MACROS_ENV_LIST: &str = module_text!("macros-env-list.fx");
pub const MACROS_ENV_INDEXED: &str = module_text!("macros-env-indexed.fx");

pub const MACROS_WORDS: &str = module_text!("macros-words.fx");
pub const MACROS_PARAMS: &str = module_text!("macros-params.fx");
pub const MACROS_WORLDS: &str = module_text!("macros-worlds.fx");
/// A shape's family keyed by its graph (`macros/graph.rs`'s twin).
pub const MACROS_GRAPH: &str = module_text!("macros-graph.fx");
/// The library's constructors that no signature gives (step 2b), put after
/// what both front ends write of it.
pub const MACROS_LIBRARY_PRELUDE: &str = include_str!("macros-library-prelude.fx");
pub const MACROS_ELABORATE: &str = module_text!("macros-elaborate.fx");
/// The elaborator's worlds, types and terms (step 2b), below it.
pub const MACROS_ELABORATE_TERMS: &str = module_text!("macros-elaborate-terms.fx");
/// One checker for macros, step 2f: the macros a template defines, each clause aligned with the
/// defined macro's signature, and the elaborator's state (`macros-elaborate.fx` loads it).
pub const MACROS_INNER: &str = module_text!("macros-inner.fx");
/// The elaborator's view of the library: its entries indexed, whether a part fits a signature, a
/// family member's arm (`macros-elaborate.fx` loads it, and it `macros-inner.fx`).
pub const MACROS_ELABORATE_LIB: &str = module_text!("macros-elaborate-lib.fx");
/// One checker for macros, step 2b: a macro's own library, the macros its template uses and its
/// own families, after the kernel's (step 2g: the binders of macros of signatures).
pub const MACROS_LIBRARY_OWN: &str = module_text!("macros-library-own.fx");
/// One checker for macros, step 2f, B: the macros a template defines, held to their signatures
/// where the macro whose template defines them is defined (`macros.fx` loads it).
pub const MACROS_DEFINES: &str = module_text!("macros-defines.fx");
pub const MACROS_NODES: &str = module_text!("macros-nodes.fx");
/// A clause's pattern's lists by ellipsis, its groups (step 2b).
pub const MACROS_GROUPS: &str = module_text!("macros-groups.fx");

/// The expander's aligning of syntax with syntax types (`macros.rs`'s
/// second half).
pub const MACROS_ALIGN: &str = module_text!("macros-align.fx");

/// A program's binding structure walked (`macros/shapes.rs`'s `walked`).
pub const MACROS_WALK: &str = module_text!("macros-walk.fx");

/// The shapes of the modules a program's forms open, as its walk finds
/// them (`macros/shapes.rs`'s `Shaper`).
pub const MACROS_SHAPER: &str = module_text!("macros-shaper.fx");

/// A program's aligned tree as its shaper asks of it: parents, places in
/// lists, and what is under what, found once (`TODO.md` §239).
pub const MACROS_TREE: &str = module_text!("macros-tree.fx");

/// What each module a program's forms open was relied on for, written into
/// the forms, and each loaded file's shape (`macros/shapes.rs`'s
/// `Macros::shaped`).
pub const MACROS_SHAPES: &str = module_text!("macros-shapes.fx");

/// Hygiene: each alias an expansion left free made the name it stands for
/// where its macro is defined (`macros/hygiene.rs`).
pub const MACROS_HYGIENE: &str = module_text!("macros-hygiene.fx");

/// What binds what in a template's nodes, walked by Herman's rules, and a
/// pattern variable placed checked (`macros.rs`'s `walk`, `placed`).
pub const MACROS_SCOPES: &str = module_text!("macros-scopes.fx");

/// Signatures inferred, a `syntax-rules` macro's: its shape, kinds and
/// placements (`macros/infer.rs`'s first half).
pub const MACROS_INFER: &str = include_str!("macros-infer.fx");

/// A signature inferred, as written and as a message says it
/// (`macros/infer.rs`'s `shown_sty`, `sig_text`), on top of [`MACROS_INFER`].
pub const MACROS_SHOW: &str = include_str!("macros-show.fx");
/// A signature inferred shown in shapes and facts, if one says it
/// (`macros/shown.rs`), on top of [`MACROS_SHOW`].
pub const MACROS_SHOWN: &str = module_text!("macros-shown.fx");

/// Signatures inferred: the scopes and the iterations (`macros/infer.rs`'s
/// second half), on top of [`MACROS_SHOW`].
pub const MACROS_SOLVE: &str = include_str!("macros-solve.fx");
/// Procedural macros, a prototype (`TODO.md` §228), on top of
/// [`MACROS_SOLVE`].
pub const MACROS_PROCEDURAL: &str = include_str!("macros-procedural.fx");
/// A procedural macro's contract checked at a use, under [`MACROS_PROCEDURAL`],
/// on top of [`MACROS_SOLVE`].
pub const MACROS_CONTRACTS: &str = module_text!("macros-contracts.fx");

/// A use matched against a clause's pattern (`macros.rs`'s `matches`).
pub const MACROS_MATCH: &str = module_text!("macros-match.fx");

/// What a template's exports bind, compared and said, and the names its
/// nested uses bind (`macros.rs`'s `exports`, `binders_under`).
pub const MACROS_EXPORTS: &str = include_str!("macros-exports.fx");

/// A signature in shapes and facts elaborated to Herman's form
/// (`macros/contract.rs`'s), on top of [`MACROS_EXPORTS`].
pub const MACROS_FACTS: &str = module_text!("macros-facts.fx");

/// What the expander reads of a file's macros and of the forms ahead, which
/// holds no state of its own (`macros.rs`'s `import_file_macros`).
pub const MACROS_FILES: &str = module_text!("macros-files.fx");

/// Each typed macro's templates checked once, where it is defined
/// (`macros.rs`'s `template_checks`), on top of [`MACROS`].
pub const MACROS_TEMPLATES: &str = include_str!("macros-templates.fx");
/// The names the expander makes fresh, numbered within each top-level form.
pub const MACROS_FRESH: &str = module_text!("macros-fresh.fx");

/// A `module`'s macros (`macros.rs`'s `module_syntax_defined`), on top of
/// [`MACROS_TEMPLATES`].
pub const MACROS_MODULES: &str = include_str!("macros-modules.fx");

/// A file's macros, which `import-with-syntax` brings (`macros.rs`'s
/// `define_file`), on top of [`MACROS_MODULES`].
pub const MACROS_IMPORTS: &str = module_text!("macros-imports.fx");

/// The expander of the front end written in FX-26: `define-syntax` checked
/// and defined, each use of a macro expanded (`macros.rs`'s).
pub const MACROS: &str = include_str!("macros.fx");

/// The parser's expressions, and its `load-module`
/// (`docs/research/first-class-modules.md`, M7): the files a program names,
/// as the driver read them. After [`PARSER`], before [`PARSER_TOP`].
pub const PARSER_EXPS: &str = include_str!("parser-exps.fx");

/// The evaluator written in FX-26, which runs the parser's trees: a
/// metacircular evaluator (rewritten 2026-10-08). Its values, a union of the
/// program's own where FX-26 has their shape;
/// its primitives, in a table by symbol; its bloblets and blobrefs; and the
/// evaluator proper, with its entry points.
pub const EVAL_VALUES: &str = module_text!("eval-values.fx");
pub const EVAL_PRIMS: &str = module_text!("eval-prims.fx");
pub const EVAL_BLOBLETS: &str = module_text!("eval-bloblets.fx");
pub const EVAL_DATA: &str = module_text!("eval-data.fx");
pub const EVAL_CORE: &str = module_text!("eval-core.fx");
/// `eval-sessions.fx`: a session's steps on the evaluator, checked by its
/// own front end, run as that checker found them (`TODO.md` §346).
pub const EVAL_SESSIONS: &str = module_text!("eval-sessions.fx");

/// The evaluator's types and the signatures of its modules: a module file of
/// no state (`TODO.md` §68).
pub const EVAL_TYPES: &str = module_text!("eval-types.fx");

/// The conductor: the front end's modules made and linked (`TODO.md` §68).
/// Last but one of [`FRONT_END_FILES`].
pub const CONDUCTOR: &str = include_str!("conductor.fx");
/// Last of [`FRONT_END_FILES`]: what Rust calls of the front end, named at
/// top level after [`CONDUCTOR`] and `make-front-end`.
pub const CONDUCTOR_ENTRIES: &str = include_str!("conductor-entries.fx");

/// The compiler from FX-26 to cellular words, written in FX-26.
pub const COMPILER: &str = include_str!("compile.fx");

/// What the checker found of the program being compiled, by expression:
/// made by [`COMPILER`] of the modules it is given (`TODO.md` §188).
pub const COMPILE_FACTS: &str = module_text!("compile-facts.fx");

/// Its other parts, in order: lambda lifting and the standard operations;
/// expressions; the middle phase's plan of a form. Then the register
/// compiler ([`REGCODE`]), and after it [`COMPILER_DRIVER`].
pub const COMPILER_PARTS: [(&str, &str); 0] = [
];

/// The compiler's last parts written as top-level files, after the register
/// compiler, which they call (`docs/research/compiler-middle-phase.md`,
/// step 4): none now. The twin phase, inlining and programs are
/// `load-input` files the conductor applies (`TODO.md` §68).
pub const COMPILER_DRIVER: [(&str, &str); 0] = [
];

/// The register compiler written in FX-26 (PLAN.md 13h′ (e)): register code
/// for each lambda, as its word's twin, when `c-registers` is set.
pub const REGCODE: &str = include_str!("regcode.fx");

/// Register code's other parts, in order: expressions; the helpers of the
/// expressions' compiler proper; modules' helpers; it, one recursive group
/// (modules and a leaf's tail calls in it); and the entry.
pub const REGCODE_PARTS: [(&str, &str); 0] = [
];

/// The standard operations the compiler written in FX-26 runs as runtime
/// primitives, generated from the lowering's table.
pub const STANDARD_OPS: &str = module_text!("standard.fx");

/// The arm64 encoder written in FX-26, the Rust one its oracle: a
/// `load-input` file, its module of no state, which the conductor loads.
pub const ARM64: &str = include_str!("arm64.fx");

/// A native convention's declaration read as data a generator reads
/// (`TODO.md` §97): a `load-input` file, its module of no state.
pub const CONVENTION: &str = module_text!("convention.fx");
/// A native convention's own operations, emitted for each machine from the
/// convention read as data (`TODO.md` §347): a store of a value into a
/// field, with the barrier the convention declares. `load-input` files.
pub const CONVENTION_X86_64: &str = module_text!("convention-x86_64.fx");
pub const CONVENTION_ARM64: &str = module_text!("convention-arm64.fx");

/// The types of `native-x64.fx`, and the signature of what it is given of
/// the x86_64 machine: a module file of no state (`TODO.md` §68).
pub const NATIVE_X64_TYPES: &str = module_text!("native-x64-types.fx");

/// Words compiled to x86_64 machine code, in FX-26: the x86_64 machine's
/// `assemble_word`, over [`X86_64`], as [`NATIVE`] is for arm64.
pub const NATIVE_X64: &str = include_str!("native-x64.fx");

/// The x86_64 encoder written in FX-26, the Rust one its oracle, as
/// [`ARM64`] is for arm64.
pub const X86_64: &str = include_str!("x86_64.fx");

/// What the compiler to x86_64 written in FX-26 knows of the x86_64
/// machine, generated from it, as [`NATIVE_LAYOUT`] is for arm64.
pub const NATIVE_X64_LAYOUT: &str = include_str!("native-x64-layout.fx");

/// Register code compiled to x86_64 machine code, in FX-26: the x86_64
/// machine's `assemble_register_word`, over [`NATIVE_X64`]'s assembler.
pub const NATIVE_X64_REGS: &str = include_str!("native-x64-regs.fx");

/// Its fast paths and what it does inline, and the helpers they share.
pub const NATIVE_X64_REGS_OPS: &str = module_text!("native-x64-regs-ops.fx");

/// What [`NATIVE_X64_REGS`] knows of the x86_64 machine's register code
/// beyond [`NATIVE_X64_LAYOUT`], generated from it.
pub const NATIVE_X64_REGS_LAYOUT: &str = module_text!("native-x64-regs-layout.fx");

/// The native convention's procedures compiled to x86_64, in FX-26:
/// `fixpt-native/src/direct/x64.rs`'s `procedure_x64`, in the files below,
/// as [`NATIVE_X64_REGS`] is for register code. Their types, and the
/// signatures of their modules as each other use them.
pub const NATIVE_DIRECT_X64_TYPES: &str = module_text!("native-direct-x64-types.fx");

/// What they know of the native convention on x86_64, generated from it,
/// and its signature, generated beside it.
pub const NATIVE_DIRECT_X64_LAYOUT: &str = module_text!("native-direct-x64-layout.fx");
pub const NATIVE_DIRECT_X64_LAYOUT_TYPES: &str = module_text!("native-direct-x64-layout-types.fx");

/// Their assembler, and the machine sequences they share.
pub const NATIVE_DIRECT_X64_ASM: &str = module_text!("native-direct-x64-asm.fx");

/// Where native code keeps raw values (`fixpt-native/src/direct/reps.rs`),
/// in FX-26: the analysis, of no machine's.
pub const NATIVE_REPS: &str = module_text!("native-reps.fx");

/// Its webs: a frame slot's writes and reads, joined where a write reaches
/// a read, by basic block.
pub const NATIVE_REPS_WEBS: &str = module_text!("native-reps-webs.fx");

/// Raw values, and the operations on them native code does in line.
pub const NATIVE_DIRECT_X64_RAW: &str = module_text!("native-direct-x64-raw.fx");

/// Flat arrays, suffix refs, bytevectors and shapes, in line.
pub const NATIVE_DIRECT_X64_FLAT: &str = module_text!("native-direct-x64-flat.fx");

/// The procedure being compiled: what Rust gave of it, its analysis, its
/// fields and the version being made.
pub const NATIVE_DIRECT_X64_PROC: &str = module_text!("native-direct-x64-proc.fx");

/// Its instructions: moves, frames, globals, `int` operations, calls and
/// branches; and primitives, control and call-outs.
pub const NATIVE_DIRECT_X64_OPS: &str = module_text!("native-direct-x64-ops.fx");
pub const NATIVE_DIRECT_X64_PRIMS: &str = include_str!("native-direct-x64-prims.fx");

/// `native-direct-x64-strings.fx`: the primitives of strings and characters, made by
/// [`NATIVE_DIRECT_X64_PRIMS`] of the modules it is given (`TODO.md` §188).
pub const NATIVE_DIRECT_X64_STRINGS: &str = module_text!("native-direct-x64-strings.fx");

/// The loop over the instructions, what is placed after them, and the
/// entry Rust calls.
pub const NATIVE_DIRECT_X64: &str = include_str!("native-direct-x64.fx");

/// The native convention's procedures compiled to arm64, in FX-26:
/// `fixpt-native/src/direct.rs`'s `procedure`, in the files below, as
/// [`NATIVE_DIRECT_X64`] and the files beside it are for x86_64, whose
/// types they share. The signatures of their modules as each other use
/// them.
pub const NATIVE_DIRECT_ARM64_TYPES: &str = module_text!("native-direct-arm64-types.fx");

/// What they know of the native convention on arm64, generated from it,
/// and its signature, generated beside it.
pub const NATIVE_DIRECT_ARM64_LAYOUT: &str = module_text!("native-direct-arm64-layout.fx");
pub const NATIVE_DIRECT_ARM64_LAYOUT_TYPES: &str = module_text!("native-direct-arm64-layout-types.fx");

/// Their assembler, and the machine sequences they share.
pub const NATIVE_DIRECT_ARM64_ASM: &str = module_text!("native-direct-arm64-asm.fx");

/// Raw values, and the operations on them native code does in line.
pub const NATIVE_DIRECT_ARM64_RAW: &str = module_text!("native-direct-arm64-raw.fx");

/// Flat arrays, suffix refs, bytevectors and shapes, in line.
pub const NATIVE_DIRECT_ARM64_FLAT: &str = module_text!("native-direct-arm64-flat.fx");

/// The procedure being compiled: what Rust gave of it, its analysis, its
/// fields and the version being made.
pub const NATIVE_DIRECT_ARM64_PROC: &str = module_text!("native-direct-arm64-proc.fx");

/// Its instructions: moves, frames, globals, `int` operations, calls and
/// branches; and primitives, control and call-outs.
pub const NATIVE_DIRECT_ARM64_OPS: &str = module_text!("native-direct-arm64-ops.fx");
pub const NATIVE_DIRECT_ARM64_PRIMS: &str = include_str!("native-direct-arm64-prims.fx");

/// `native-direct-arm64-strings.fx`: the primitives of strings and
/// characters, made by [`NATIVE_DIRECT_ARM64_PRIMS`] of the modules it is
/// given.
pub const NATIVE_DIRECT_ARM64_STRINGS: &str = module_text!("native-direct-arm64-strings.fx");

/// The loop over the instructions, what is placed after them, and the
/// entry Rust calls.
pub const NATIVE_DIRECT_ARM64: &str = module_text!("native-direct-arm64.fx");

/// What the compiler to machine code written in FX-26 knows of the
/// hand-encoded machine, generated from it: a module file, which the
/// conductor loads.
pub const NATIVE_LAYOUT: &str = include_str!("native-layout.fx");

/// Words compiled to machine code, in FX-26: the hand-encoded machine's
/// `assemble_word`, over [`ARM64`]. A `load-input` file, applied by the
/// conductor.
pub const NATIVE: &str = include_str!("native.fx");

/// Register code compiled to arm64 machine code, in FX-26: the arm64
/// machine's `assemble_register_word`, over [`NATIVE`]'s assembler, as
/// [`NATIVE_X64_REGS`] is for x86_64.
pub const NATIVE_ARM64_REGS: &str = include_str!("native-arm64-regs.fx");

/// Its fast paths and what it does inline, and the helpers they share.
pub const NATIVE_ARM64_REGS_OPS: &str = module_text!("native-arm64-regs-ops.fx");

/// What [`NATIVE_ARM64_REGS`] knows of the arm64 machine's register code
/// beyond [`NATIVE_LAYOUT`], generated from it.
pub const NATIVE_ARM64_REGS_LAYOUT: &str = module_text!("native-arm64-regs-layout.fx");

/// Their types, and the signatures of what they are given: a module file
/// of no state (`TODO.md` §68).
pub const NATIVE_ARM64_REGS_TYPES: &str = module_text!("native-arm64-regs-types.fx");

/// The checker written in FX-26, over the parser's trees, in files of its
/// parts, in order: types, effects, the environment, printing, unions, reading
/// descriptions, resolving them, errors, modules' descriptions, subtyping,
/// instantiation, termination and what tests say of sizes, the rules,
/// modules' rules, and programs.
pub const CHECKER_FILES: [(&str, &str); 0] = [
];

/// The reader, the parser, the tables, the checker, the evaluator and the
/// compiler written in FX-26, with the layout they share, as one program:
/// each needs the types of the ones before.
pub fn front_end() -> String {
    FRONT_END_FILES.iter().map(|(n, t)| if *n == "conductor.fx" { conductor() } else { t.to_string() }).collect::<Vec<_>>().join("\n")
}

/// Where `conductor.fx`'s `let*` of the front end's modules is, and where
/// the conductor ends it, by a line that begins so.
const CONDUCTOR_LET: &str = "(define front-end-entries\n";
const CONDUCTOR_LET_END: &str = ";;; The end of `front-end-entries`";

/// The conductor as the front end has it: after `front-end-entries`,
/// `make-front-end`, a procedure that makes the front end's modules again
/// (for `stage`, `stage.rs`), of the same `let*`, so that it is written
/// once. Not `front-end-entries` a call of it: modules bound at top level
/// are known to the compiler, and their procedures' calls direct; made in
/// a procedure, checking took 8% longer (`TODO.md` §187).
pub fn conductor() -> String {
    let (_, b, body) = conductor_let();
    format!("{}(define make-front-end (lambda ()\n{body}))\n{}", &CONDUCTOR[..b], &CONDUCTOR[b..])
}

/// Where the `let*` starts and where the conductor ends it, and it.
fn conductor_let() -> (usize, usize, &'static str) {
    let a = CONDUCTOR.find(CONDUCTOR_LET).expect("the conductor defines `front-end-entries`") + CONDUCTOR_LET.len();
    let b = CONDUCTOR.find(CONDUCTOR_LET_END).expect("the conductor ends `front-end-entries`");
    let body = CONDUCTOR[a..b].trim_end().strip_suffix(')').expect("the `define`'s parenthesis");
    (a, b, body)
}

/// Where byte `at` of [`conductor`] is in `conductor.fx`: in what was put
/// in, where it was taken from.
fn conductor_offset(at: usize) -> usize {
    let (a, b, body) = conductor_let();
    let head = "(define make-front-end (lambda ()\n".len();
    let put = head + body.len() + "))\n".len();
    if at < b {
        at
    } else if at < b + put {
        a + at.saturating_sub(b + head).min(body.len())
    } else {
        at - put
    }
}

/// The reader and the parser made at the front end's regions, and what
/// the rest of the front end uses of them, re-exported. The first of
/// [`FRONT_END_FILES`].
pub const READER: &str = include_str!("reader.fx");

/// What [`READER`] is followed by where it is loaded alone, not the whole
/// front end (`session.rs`'s `reader_text`): its parser, which the
/// conductor makes for each front end otherwise, and its entry points.
pub const READER_ALONE: &str = include_str!("reader-alone.fx");

/// The module files built in, each loaded by the one after
/// (`(load-module "fx26:name")`, [`built_in_module`]), the last by
/// [`READER`]: the reader and the parser, of the reader's regions.
pub const FRONT_END_MODULES: [(&str, &str); 250] = [
    ("eager-reader-types.fx", EAGER_READER_TYPES),
    ("eager-reader-states.fx", EAGER_READER_STATES),
    ("eager-reader-chars.fx", EAGER_READER_CHARS),
    ("syn.fx", SYN),
    ("table-types.fx", TABLE_TYPES),
    ("table.fx", TABLE),
    ("readings.fx", READINGS),
    ("check-module-rules-types.fx", CHECK_MODULE_RULES_TYPES),
    ("check-processes-types.fx", CHECK_PROCESSES_TYPES),
    ("check-allof-types.fx", CHECK_ALLOF_TYPES),
    ("check-modorder-types.fx", CHECK_MODORDER_TYPES),
    ("check-synth-types.fx", CHECK_SYNTH_TYPES),
    ("check-letrec-types.fx", CHECK_LETREC_TYPES),
    ("check-test-facts-types.fx", CHECK_TEST_FACTS_TYPES),
    ("check-terminate-types.fx", CHECK_TERMINATE_TYPES),
    ("check-infer-types.fx", CHECK_INFER_TYPES),
    ("check-bounds-types.fx", CHECK_BOUNDS_TYPES),
    ("check-dependent-types.fx", CHECK_DEPENDENT_TYPES),
    ("check-calls-types.fx", CHECK_CALLS_TYPES),
    ("check-subtype-types.fx", CHECK_SUBTYPE_TYPES),
    ("check-modules-types.fx", CHECK_MODULES_TYPES),
    ("compile-programs-types.fx", COMPILE_PROGRAMS_TYPES),
    ("regcode-entry-types.fx", REGCODE_ENTRY_TYPES),
    ("regcode-modules-types.fx", REGCODE_MODULES_TYPES),
    ("regcode-helpers-types.fx", REGCODE_HELPERS_TYPES),
    ("regcode-exps-types.fx", REGCODE_EXPS_TYPES),
    ("regcode-types.fx", REGCODE_TYPES),
    ("compile-plan-types.fx", COMPILE_PLAN_TYPES),
    ("compile-exps-types.fx", COMPILE_EXPS_TYPES),
    ("compile-lift-types.fx", COMPILE_LIFT_TYPES),
    ("compile-types.fx", COMPILE_TYPES),
    ("native-types.fx", NATIVE_TYPES),
    ("arm64-types.fx", ARM64_TYPES),
    ("native-arm64-regs-types.fx", NATIVE_ARM64_REGS_TYPES),
    ("convention-types.fx", CONVENTION_TYPES),
    ("convention-standard.fx", CONVENTION_STANDARD),
    ("x86_64-types.fx", X86_64_TYPES),
    ("native-x64-types.fx", NATIVE_X64_TYPES),
    ("layout-types.fx", LAYOUT_TYPES),
    ("native-layout-types.fx", NATIVE_LAYOUT_TYPES),
    ("check-resolve-types.fx", CHECK_RESOLVE_TYPES),
    ("check-generative-types.fx", CHECK_GENERATIVE_TYPES),
    ("check-subst-types.fx", CHECK_SUBST_TYPES),
    ("check-syntax-types.fx", CHECK_SYNTAX_TYPES),
    ("check-read-types.fx", CHECK_READ_TYPES),
    ("check-holds-types.fx", CHECK_HOLDS_TYPES),
    ("check-unions-types.fx", CHECK_UNIONS_TYPES),
    ("check-print-types.fx", CHECK_PRINT_TYPES),
    ("check-env-types.fx", CHECK_ENV_TYPES),
    ("check-types-types.fx", CHECK_TYPES_TYPES),
    ("eager-reader.fx", EAGER_READER),
    ("parser-types.fx", PARSER_TYPES),
    ("parser.fx", PARSER),
    ("parser-loads.fx", PARSER_LOADS),
    ("parser-forms.fx", PARSER_FORMS),
    ("parser-exps.fx", PARSER_EXPS),
    ("parser-ids.fx", PARSER_IDS),
    ("parser-top.fx", PARSER_TOP),
    ("macros-kernel.fx", MACROS_KERNEL),
    ("macros-syntax.fx", MACROS_SYNTAX),
    ("macros-written.fx", MACROS_WRITTEN),
    ("macros-types.fx", MACROS_TYPES),
    ("macros-env-types.fx", MACROS_ENV_TYPES),
    ("macros-env-list.fx", MACROS_ENV_LIST),
    ("macros-env-indexed.fx", MACROS_ENV_INDEXED),
    ("macros-params.fx", MACROS_PARAMS),
    ("macros-words.fx", MACROS_WORDS),
    ("macros-nodes.fx", MACROS_NODES),
    ("macros-graph.fx", MACROS_GRAPH),
    ("macros-worlds.fx", MACROS_WORLDS),
    ("macros-align.fx", MACROS_ALIGN),
    ("macros-scopes.fx", MACROS_SCOPES),
    ("macros-groups.fx", MACROS_GROUPS),
    ("macros-walk.fx", MACROS_WALK),
    ("macros-tree.fx", MACROS_TREE),
    ("macros-shaper.fx", MACROS_SHAPER),
    ("macros-shapes.fx", MACROS_SHAPES),
    ("macros-hygiene.fx", MACROS_HYGIENE),
    ("macros-match.fx", MACROS_MATCH),
    ("macros-exports.fx", MACROS_EXPORTS),
    ("macros-facts.fx", MACROS_FACTS),
    ("macros-files.fx", MACROS_FILES),
    ("macros-infer.fx", MACROS_INFER),
    ("macros-show.fx", MACROS_SHOW),
    ("macros-shown.fx", MACROS_SHOWN),
    ("macros-solve.fx", MACROS_SOLVE),
    ("macros-procedural.fx", MACROS_PROCEDURAL),
    ("macros-contracts.fx", MACROS_CONTRACTS),
    ("macros-defines.fx", MACROS_DEFINES),
    ("macros.fx", MACROS),
    ("macros-templates.fx", MACROS_TEMPLATES),
    ("macros-elaborate-terms.fx", MACROS_ELABORATE_TERMS),
    ("macros-inner.fx", MACROS_INNER),
    ("macros-elaborate-lib.fx", MACROS_ELABORATE_LIB),
    ("macros-library-own.fx", MACROS_LIBRARY_OWN),
    ("macros-elaborate.fx", MACROS_ELABORATE),
    ("macros-fresh.fx", MACROS_FRESH),
    ("macros-modules.fx", MACROS_MODULES),
    ("macros-imports.fx", MACROS_IMPORTS),
    ("eval-types.fx", EVAL_TYPES),
    ("eval-values.fx", EVAL_VALUES),
    ("eval-prims.fx", EVAL_PRIMS),
    ("eval-bloblets.fx", EVAL_BLOBLETS),
    ("eval-data.fx", EVAL_DATA),
    ("eval-core.fx", EVAL_CORE),
    ("eval-sessions.fx", EVAL_SESSIONS),
    ("native-layout.fx", NATIVE_LAYOUT),
    ("native-arm64-regs-layout.fx", NATIVE_ARM64_REGS_LAYOUT),
    ("arm64.fx", ARM64),
    ("convention.fx", CONVENTION),
    ("x86_64.fx", X86_64),
    ("convention-x86_64.fx", CONVENTION_X86_64),
    ("convention-arm64.fx", CONVENTION_ARM64),
    ("native-x64-layout.fx", NATIVE_X64_LAYOUT),
    ("native-x64.fx", NATIVE_X64),
    ("native-x64-regs-layout.fx", NATIVE_X64_REGS_LAYOUT),
    ("native-direct-x64-types.fx", NATIVE_DIRECT_X64_TYPES),
    ("native-direct-x64-layout.fx", NATIVE_DIRECT_X64_LAYOUT),
    ("native-direct-x64-layout-types.fx", NATIVE_DIRECT_X64_LAYOUT_TYPES),
    ("native-direct-x64-asm.fx", NATIVE_DIRECT_X64_ASM),
    ("native-reps-webs.fx", NATIVE_REPS_WEBS),
    ("native-reps.fx", NATIVE_REPS),
    ("native-direct-x64-raw.fx", NATIVE_DIRECT_X64_RAW),
    ("native-direct-x64-flat.fx", NATIVE_DIRECT_X64_FLAT),
    ("native-direct-x64-proc.fx", NATIVE_DIRECT_X64_PROC),
    ("native-direct-x64-ops.fx", NATIVE_DIRECT_X64_OPS),
    ("native-direct-x64-prims.fx", NATIVE_DIRECT_X64_PRIMS),
    ("native-direct-x64-strings.fx", NATIVE_DIRECT_X64_STRINGS),
    ("native-direct-x64.fx", NATIVE_DIRECT_X64),
    ("native-direct-arm64-types.fx", NATIVE_DIRECT_ARM64_TYPES),
    ("native-direct-arm64-layout.fx", NATIVE_DIRECT_ARM64_LAYOUT),
    ("native-direct-arm64-layout-types.fx", NATIVE_DIRECT_ARM64_LAYOUT_TYPES),
    ("native-direct-arm64-asm.fx", NATIVE_DIRECT_ARM64_ASM),
    ("native-direct-arm64-raw.fx", NATIVE_DIRECT_ARM64_RAW),
    ("native-direct-arm64-flat.fx", NATIVE_DIRECT_ARM64_FLAT),
    ("native-direct-arm64-proc.fx", NATIVE_DIRECT_ARM64_PROC),
    ("native-direct-arm64-ops.fx", NATIVE_DIRECT_ARM64_OPS),
    ("native-direct-arm64-prims.fx", NATIVE_DIRECT_ARM64_PRIMS),
    ("native-direct-arm64-strings.fx", NATIVE_DIRECT_ARM64_STRINGS),
    ("native-direct-arm64.fx", NATIVE_DIRECT_ARM64),
    ("native-x64-regs-ops.fx", NATIVE_X64_REGS_OPS),
    ("native-x64-regs.fx", NATIVE_X64_REGS),
    ("native.fx", NATIVE),
    ("native-arm64-regs-ops.fx", NATIVE_ARM64_REGS_OPS),
    ("native-arm64-regs.fx", NATIVE_ARM64_REGS),
    ("compile-twins-types.fx", COMPILE_TWINS_TYPES),
    ("compile-inline-types.fx", COMPILE_INLINE_TYPES),
    ("compile-programs.fx", COMPILE_PROGRAMS),
    ("compile-inline.fx", COMPILE_INLINE),
    ("compile-twins.fx", COMPILE_TWINS),
    ("regcode-core-types.fx", REGCODE_CORE_TYPES),
    ("regcode-entry.fx", REGCODE_ENTRY),
    ("regcode-core.fx", REGCODE_CORE),
    ("regcode-modules.fx", REGCODE_MODULES),
    ("regcode-helpers.fx", REGCODE_HELPERS),
    ("regcode-places-types.fx", REGCODE_PLACES_TYPES),
    ("regcode-places.fx", REGCODE_PLACES),
    ("regcode-exps.fx", REGCODE_EXPS),
    ("standard-types.fx", STANDARD_TYPES),
    ("regcode.fx", REGCODE),
    ("check-program-types.fx", CHECK_PROGRAM_TYPES),
    ("compile-plan.fx", COMPILE_PLAN),
    ("compile-state-types.fx", COMPILE_STATE_TYPES),
    ("compile-exps.fx", COMPILE_EXPS),
    ("compile-state.fx", COMPILE_STATE),
    ("compile-lift.fx", COMPILE_LIFT),
    ("compile.fx", COMPILER),
    ("compile-facts.fx", COMPILE_FACTS),
    ("standard.fx", STANDARD_OPS),
    ("layout.fx", LAYOUT),
    ("check-proofs-types.fx", CHECK_PROOFS_TYPES),
    ("reader-types.fx", READER_TYPES),
    ("check-rules-types.fx", CHECK_RULES_TYPES),
    ("check-read-descs-types.fx", CHECK_READ_DESCS_TYPES),
    ("check-expect-types.fx", CHECK_EXPECT_TYPES),
    ("check-errors-types.fx", CHECK_ERRORS_TYPES),
    ("check-effects-types.fx", CHECK_EFFECTS_TYPES),
    ("check-program.fx", CHECK_PROGRAM),
    ("check-program-defs.fx", CHECK_PROGRAM_DEFS),
    ("check-reps.fx", CHECK_REPS),
    ("check-reps-types.fx", CHECK_REPS_TYPES),
    ("check-proofs.fx", CHECK_PROOFS),
    ("check-proving-types.fx", CHECK_PROVING_TYPES),
    ("check-logic-types.fx", CHECK_LOGIC_TYPES),
    ("check-specs-types.fx", CHECK_SPECS_TYPES),
    ("check-read-made-types.fx", CHECK_READ_MADE_TYPES),
    ("check-mask-types.fx", CHECK_MASK_TYPES),
    ("check-data-types.fx", CHECK_DATA_TYPES),
    ("check-close-types.fx", CHECK_CLOSE_TYPES),
    ("check-rules.fx", CHECK_RULES),
    ("check-module-rules.fx", CHECK_MODULE_RULES),
    ("check-processes.fx", CHECK_PROCESSES),
    ("check-allof.fx", CHECK_ALLOF),
    ("check-modorder.fx", CHECK_MODORDER),
    ("check-facts-types.fx", CHECK_FACTS_TYPES),
    ("check-blobrefs-types.fx", CHECK_BLOBREFS_TYPES),
    ("check-synth.fx", CHECK_SYNTH),
    ("check-synth-parts.fx", CHECK_SYNTH_PARTS),
    ("check-facts.fx", CHECK_FACTS),
    ("check-blobrefs.fx", CHECK_BLOBREFS),
    ("check-letrec.fx", CHECK_LETREC),
    ("check-test-facts.fx", CHECK_TEST_FACTS),
    ("check-sc-graphs-types.fx", CHECK_SC_GRAPHS_TYPES),
    ("check-terminate.fx", CHECK_TERMINATE),
    ("check-sc-graphs.fx", CHECK_SC_GRAPHS),
    ("check-close.fx", CHECK_CLOSE),
    ("check-binders-types.fx", CHECK_BINDERS_TYPES),
    ("check-kinds-types.fx", CHECK_KINDS_TYPES),
    ("check-infer.fx", CHECK_INFER),
    ("check-binders.fx", CHECK_BINDERS),
    ("check-bounds.fx", CHECK_BOUNDS),
    ("check-data.fx", CHECK_DATA),
    ("check-dependent.fx", CHECK_DEPENDENT),
    ("check-calls.fx", CHECK_CALLS),
    ("check-expect.fx", CHECK_EXPECT),
    ("check-sub-env-types.fx", CHECK_SUB_ENV_TYPES),
    ("check-subtype.fx", CHECK_SUBTYPE),
    ("check-sub-env.fx", CHECK_SUB_ENV),
    ("check-modules-read-types.fx", CHECK_MODULES_READ_TYPES),
    ("check-modules.fx", CHECK_MODULES),
    ("check-modules-read.fx", CHECK_MODULES_READ),
    ("check-errors.fx", CHECK_ERRORS),
    ("check-kinds.fx", CHECK_KINDS),
    ("check-mask.fx", CHECK_MASK),
    ("check-resolve.fx", CHECK_RESOLVE),
    ("check-generative.fx", CHECK_GENERATIVE),
    ("check-read-helpers-types.fx", CHECK_READ_HELPERS_TYPES),
    ("check-flat-types.fx", CHECK_FLAT_TYPES),
    ("check-flat.fx", CHECK_FLAT),
    ("check-read-descs.fx", CHECK_READ_DESCS),
    ("check-read-ahead.fx", CHECK_READ_AHEAD),
    ("check-read-allof.fx", CHECK_READ_ALLOF),
    ("check-read-helpers.fx", CHECK_READ_HELPERS),
    ("check-proving.fx", CHECK_PROVING),
    ("check-logic.fx", CHECK_LOGIC),
    ("check-specs.fx", CHECK_SPECS),
    ("check-read-made.fx", CHECK_READ_MADE),
    ("check-subst.fx", CHECK_SUBST),
    ("check-syntax.fx", CHECK_SYNTAX),
    ("check-read.fx", CHECK_READ),
    ("check-holds.fx", CHECK_HOLDS),
    ("check-unions.fx", CHECK_UNIONS),
    ("check-print-parts-types.fx", CHECK_PRINT_PARTS_TYPES),
    ("check-print.fx", CHECK_PRINT),
    ("check-print-parts.fx", CHECK_PRINT_PARTS),
    ("check-sizes.fx", CHECK_SIZES),
    ("check-env.fx", CHECK_ENV),
    ("check-effects.fx", CHECK_EFFECTS),
    ("check-types.fx", CHECK_TYPES),
    ("check-types-arena.fx", CHECK_TYPES_ARENA),
];

/// A `load-module` path naming a module file built in, in
/// [`FRONT_END_MODULES`]: this, then its name.
pub const BUILT_IN_PREFIX: &str = "fx26:";

/// The text of the module file built in that `path` names
/// (`fx26:parser.fx`), if it names one: the front end's, or a standard
/// library's ([`STANDARD_MODULES`]).
pub fn built_in_module(path: &str) -> Option<&'static str> {
    let name = path.strip_prefix(BUILT_IN_PREFIX)?;
    let text = FRONT_END_MODULES.iter().chain(STANDARD_MODULES.iter()).find(|(n, _)| *n == name).map(|(_, t)| *t)?;
    #[cfg(feature = "sources-outside")]
    if text.is_empty() {
        return module_outside(name);
    }
    Some(text)
}

/// A module file's text not in the program (`module_text!`), read from
/// the directory `FIXPT_FX26_SOURCES` names (`/fixpt/sources` by default),
/// once: kept for the rest of the run.
#[cfg(feature = "sources-outside")]
fn module_outside(name: &str) -> Option<&'static str> {
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};
    static READ: OnceLock<Mutex<HashMap<String, &'static str>>> = OnceLock::new();
    let mut read = READ.get_or_init(Default::default).lock().ok()?;
    if let Some(t) = read.get(name) {
        return Some(t);
    }
    let dir = std::env::var("FIXPT_FX26_SOURCES").unwrap_or_else(|_| "/fixpt/sources".into());
    let text: &'static str = std::fs::read_to_string(std::path::Path::new(&dir).join(name)).ok()?.leak();
    read.insert(name.to_string(), text);
    Some(text)
}

/// Libraries written in FX-26 that a program loads by name, `(load-module
/// "fx26:conditions.fx")`: raising and handling conditions (`TODO.md` §89,
/// `docs/research/conditions.md`); the scheduler; sessions in the
/// condition-raising style (`docs/research/eval.md`, "Sessions"); walks of
/// a mapping's entries (`TODO.md` §324).
pub const STANDARD_MODULES: [(&str, &str); 5] = [
    ("conditions.fx", include_str!("conditions.fx")),
    ("mappings.fx", include_str!("mappings.fx")),
    ("processes.fx", include_str!("processes.fx")),
    // Standard procedures written in FX-26, a free reference to each its
    // member (`check::MODULE_BINDINGS`, `TODO.md` §341, 3).
    ("prelude.fx", include_str!("prelude.fx")),
    ("session-conditions.fx", include_str!("session-conditions.fx")),
];

/// The front end's files, by name, in the order [`front_end`] joins them;
/// [`bootstrap_program`] puts `bootstrap.fx` after them. The module files
/// built in, [`FRONT_END_MODULES`], are loaded by the first.
pub const FRONT_END_FILES: [(&str, &str); 3] = [
    ("reader.fx", READER),
    ("conductor.fx", CONDUCTOR),
    ("conductor-entries.fx", CONDUCTOR_ENTRIES),
];

/// Where character `at` of [`front_end`] (or of [`bootstrap_program`]) is, as
/// `file.fx:line:col`: for an error in the front end itself, which is
/// read as one text.
pub fn front_end_location(at: usize) -> String {
    let mut start = 0;
    let conductor = conductor();
    let texts = || FRONT_END_FILES.iter().map(|(n, t)| (*n, if *n == "conductor.fx" { conductor.as_str() } else { *t }));
    // A span's character, in the texts as one (`crate::chars`), by its byte.
    let joined = texts().map(|(_, t)| t).chain([BOOTSTRAP]).collect::<Vec<_>>().join("\n");
    let at = crate::chars::byte_at(&joined, at);
    let texts = texts();
    for (name, text) in texts.chain([("bootstrap.fx", BOOTSTRAP)]) {
        if at <= start + text.len() {
            let (text, at, start) = if name == "conductor.fx" { (CONDUCTOR, start + conductor_offset(at - start), start) } else { (text, at, start) };
            let before = &text[..at - start];
            let line = before.matches('\n').count() + 1;
            let col = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
            return format!("{name}:{line}:{col}");
        }
        start += text.len() + 1;
    }
    format!("byte {at}, past the front end")
}

/// The file an error in the front end itself is in: no file of the
/// user's, so that a driver shows its message, which says where in the
/// front end (`front_end_location`), and not a place in the program it was
/// given (`TODO.md` §67).
pub const FRONT_END_FILE: fixpt_read::FileId = fixpt_read::FileId(u32::MAX);

/// `e`, found checking the front end, its span in [`front_end`]'s text: in
/// [`FRONT_END_FILE`], its message placed in the front end's own files.
pub fn front_end_error(e: FxError) -> FxError {
    let at = front_end_location(e.span.start as usize);
    front_end_failure(format!("the front end, {at}: {}", e.message))
}

/// A failure of the front end's with no place in it (loading it, its
/// licence), in [`FRONT_END_FILE`].
pub fn front_end_failure(message: String) -> FxError {
    FxError::at(fixpt_read::Span::new(FRONT_END_FILE, 0, 0), message)
}

/// A driver for the front end, in FX-26: a text read, parsed, checked and
/// compiled by the front end. See [`bootstrap_program`].
pub const BOOTSTRAP: &str = include_str!("bootstrap.fx");

/// Where the front end's files are in the source tree this was built from.
pub const SOURCE_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/src");

/// The front end with its driver after it, as the last expression: compiled
/// to a word and run, it gives the driver.
pub fn bootstrap_program() -> String {
    format!("{}\n{BOOTSTRAP}", front_end())
}

/// The object layout, generated from `fixpt_heap::layout`: tags, header
/// fields and kinds, as FX-26 definitions.
pub const LAYOUT: &str = include_str!("layout.fx");

/// Hash tables, written in FX-26: prepend to a program that uses them.
pub const TABLE: &str = include_str!("table.fx");
pub const READINGS: &str = module_text!("readings.fx");

pub mod check;
pub mod compare;
mod convention;
pub(crate) mod syscall;
pub mod ids;
pub mod infer;
pub mod keys;
mod materialize;
pub mod shown;
mod kinds;
pub mod macros;
pub mod licence;
pub mod lemma;
pub mod lower;
mod sizes;
mod specs;
mod modules;
mod modorder;
mod processes;
pub mod parse;
pub mod session;
pub mod spec_tests;
pub mod sexp;
pub mod syn;
pub mod eager;
pub mod entries;
pub mod front;
pub mod bootstrap_cache;
mod facts_cache;
pub mod heap_syn;
pub mod reads;
mod terminate;
pub mod cellular;
pub mod debts;
pub mod fasl;
mod fasl_inline;
pub mod rust_facts;
pub mod phase1;
pub mod sessions;
pub(crate) mod sessions26;
pub mod stage;
pub mod labels;
pub mod sx;
pub mod typeat;
pub mod typing;
pub mod query;
pub mod reps;
pub mod standard;
pub mod top;
pub mod unparse;
pub mod verifying;
pub mod smt;
pub mod smt_theory;
pub mod sources;

pub use check::{Checker, Checked};
pub use top::Top;
pub use error::{FxError, R};

pub mod error {
    use std::sync::Arc;

    use fixpt_read::Span;

    #[derive(Clone, Debug)]
    pub struct FxError {
        pub span: Span,
        pub message: Message,
        /// The expression whose check found it: the innermost the checker
        /// was synthesizing or checking (`Checker::synth`, `Checker::check`).
        /// Its identity, where the span is only its provenance, which a
        /// macro's expansion may give many expressions.
        pub origin: Option<crate::ast::ExpId>,
    }

    impl FxError {
        pub fn at(span: impl Into<Span>, message: impl Into<Message>) -> FxError {
            let span = span.into();
            FxError { span, message: message.into(), origin: None }
        }

        /// The same error said otherwise, or elsewhere: found where it was.
        pub fn reworded(&self, span: Span, message: impl Into<Message>) -> FxError {
            FxError { span, message: message.into(), origin: self.origin }
        }

        /// Found in `e`'s check, unless in one inside it. Out of line, so
        /// that the checker's recursion keeps its frames as they were.
        #[cold]
        #[inline(never)]
        pub fn found_in(mut self, e: crate::ast::ExpId) -> FxError {
            self.origin.get_or_insert(e);
            self
        }
    }

    impl std::fmt::Display for FxError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&self.message)
        }
    }

    /// What an error says: shared, so that an error is cheap to copy, and
    /// two words, so that an error is five (`FxError`'s size, tested): every
    /// `R` in the checker's recursion is sized by it, and the front end's own
    /// sources, checked, need those frames small. Its representation is its
    /// own business; it reads as a `str`.
    #[derive(Clone, PartialEq, Eq, Hash, Default)]
    pub struct Message(Arc<str>);

    impl std::ops::Deref for Message {
        type Target = str;
        fn deref(&self) -> &str {
            &self.0
        }
    }

    impl std::fmt::Display for Message {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&self.0)
        }
    }

    impl std::fmt::Debug for Message {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Debug::fmt(&*self.0, f)
        }
    }

    impl From<String> for Message {
        fn from(s: String) -> Message {
            Message(s.into())
        }
    }

    impl From<&str> for Message {
        fn from(s: &str) -> Message {
            Message(s.into())
        }
    }

    impl From<&String> for Message {
        fn from(s: &String) -> Message {
            Message(s.as_str().into())
        }
    }

    impl From<Message> for String {
        fn from(m: Message) -> String {
            m.0.to_string()
        }
    }

    impl PartialEq<str> for Message {
        fn eq(&self, other: &str) -> bool {
            &*self.0 == other
        }
    }

    impl PartialEq<&str> for Message {
        fn eq(&self, other: &&str) -> bool {
            &*self.0 == *other
        }
    }

    impl PartialEq<String> for Message {
        fn eq(&self, other: &String) -> bool {
            &*self.0 == other.as_str()
        }
    }

    #[test]
    fn an_error_is_five_words() {
        assert_eq!(std::mem::size_of::<FxError>(), 40);
    }

    pub type R<T> = Result<T, FxError>;
}
