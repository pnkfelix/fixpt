//! Register code (PLAN.md 13h′): the Rust compiler, asked to, gives each
//! lambda it can a twin of MacScheme-machine instructions, each checked by
//! the heap as it is made.

use fixpt_engine::Backend;
use fixpt_fx26::session::Fx26Session;

mod common;
use fixpt_fx26::Checker;
use fixpt_read::FileId;

/// The program compiled with register code, shown.
fn shown(text: &str) -> String {
    let mut c = Checker::new();
    let forms = c.read_in(FileId(0), text).expect("reads");
    let done = c.declare_ahead(&forms).expect("declares");
    let tops: Vec<_> = forms.iter().zip(done).filter(|(_, d)| !d).flat_map(|(f, _)| c.top_all(f).expect("checks")).collect();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let mut out = String::new();
    s.scheme.scope(|sc| {
        sc.make(|m| {
            let mut comp = fixpt_fx26::cellular::Compiler::new(m.heap(), &c, text);
            comp.registers = true;
            let w = comp.program(&tops).expect("compiles");
            out = fixpt_runtime::disasm::disassemble(m.heap(), w);
            w
        });
    });
    out
}

#[test]
fn the_benchmarks_procedures_have_register_code() {
    for p in ["fib", "tak", "loop"] {
        let text = std::fs::read_to_string(format!("{}/tests/programs/bench/{p}.fx", env!("CARGO_MANIFEST_DIR"))).unwrap();
        let out = shown(&text);
        assert!(out.contains("its register code"), "{p}:\n{out}");
    }
}

/// `fib`'s: one frame slot for `n` and one for the first call's value;
/// arguments and the rest in registers; its calls of itself by its own
/// entry, while its global holds it, else through the global, as any use
/// of the global is (`docs/fx26.md`, "Redefinition").
#[test]
fn fib_in_registers() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/bench/fib.fx")).unwrap();
    let out = shown(&text);
    for want in ["save 2", "op2imm int-less 2", "global fib", "global-guard fib", "invokeself 1", "invoke 1", "setstk 1", "op2 int-add 1", "pop 2"] {
        assert!(out.contains(want), "{want}:\n{out}");
    }
}

/// Bound locally, with `letrec`, a procedure's calls of itself are by its
/// own entry: the binding cannot change.
#[test]
fn a_letrec_procedure_calls_itself_directly() {
    let out = shown(include_str!("programs/redefine/local-fib.fx"));
    assert!(out.contains("invokeself 1"), "{out}");
}

/// Every test program compiles with register code, which the heap checks
/// as it makes each register word.
#[test]
fn every_test_program_has_well_formed_register_code() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs");
    for sub in ["bidirectional", "bloblet", "control", "run", "pldi89", "bench", "datum", "modules"] {
        for p in std::fs::read_dir(format!("{dir}/{sub}")).unwrap() {
            let path = p.unwrap().path();
            let text = std::fs::read_to_string(&path).unwrap();
            let mut c = Checker::new();
            let Ok(forms) = c.read_in(FileId(0), &text) else { continue };
            let Ok(done) = c.declare_ahead(&forms) else { continue };
            let tops: Result<Vec<Vec<_>>, _> = forms.iter().zip(done).filter(|(_, d)| !d).map(|(f, _)| c.top_all(f)).collect();
            let tops = tops.map(|t| t.concat());
            let Ok(tops) = tops else { continue };
            let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
            s.scheme.scope(|sc| {
                sc.make(|m| {
                    let mut comp = fixpt_fx26::cellular::Compiler::new(m.heap(), &c, &text);
                    comp.registers = true;
                    comp.program(&tops).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
                });
            });
        }
    }
}

/// Every test program that checks and runs, compiled with register code
/// and run on the native machine as register code, gives what the
/// lowering gives.
#[test]
fn register_code_runs_as_lowered() {
    let ran = runs_as_lowered(&SUBS, None, None);
    assert!(ran >= 15, "only {ran}");
}

/// The directories of `tests/programs` whose programs
/// [`runs_as_lowered`] runs.
const SUBS: [&str; 8] = ["bidirectional", "bloblet", "control", "run", "pldi89", "bench", "datum", "modules"];

/// The same, collecting at every allocation, so that every object moves
/// under every call-out: what register code keeps in registers across one
/// would be stale. A test for each directory, so that they run at once
/// (`TODO.md` §167): together, the suite's longest but one.
macro_rules! runs_as_lowered_while_collecting {
    ($($test:ident: $sub:expr;)*) => {$(
        #[test]
        fn $test() {
            let ran = runs_as_lowered(&[$sub], Some(1), None);
            assert!(ran >= 1, "none ran");
        }
    )*};
}

runs_as_lowered_while_collecting! {
    register_code_runs_as_lowered_while_collecting_bidirectional: "bidirectional";
    register_code_runs_as_lowered_while_collecting_bloblet: "bloblet";
    register_code_runs_as_lowered_while_collecting_control: "control";
    register_code_runs_as_lowered_while_collecting_pldi89: "pldi89";
    register_code_runs_as_lowered_while_collecting_bench: "bench";
    register_code_runs_as_lowered_while_collecting_datum: "datum";
}

// `run` and `modules`, the longest by far, a test for each shard of their
// programs.
common::sharded!(register_code_runs_as_lowered_while_collecting_run, while_collecting_run);
common::sharded!(register_code_runs_as_lowered_while_collecting_modules, while_collecting_modules);

fn while_collecting_run(k: usize) {
    runs_as_lowered(&["run"], Some(1), Some(k));
}

fn while_collecting_modules(k: usize) {
    runs_as_lowered(&["modules"], Some(1), Some(k));
}

/// Programs run shorter when collecting at every allocation: each one's
/// path in `tests/programs`, and the text replaced in it. What collecting
/// so checks (that what register code holds survives being moved) a short
/// run checks as well, and a long one is minutes of collections; what the
/// long run is for, the other tests check (`run/tail-marks.fx`'s 300,000
/// rounds, that a mark in tail position keeps the loop in constant space:
/// natively in `direct.rs`, on every machine in `compiler.rs`).
const SHORTER_WHILE_COLLECTING: [(&str, &str, &str); 1] = [("run/tail-marks.fx", "(loop 300000)", "(loop 3000)")];

/// Each program of `subs` that checks and runs, as above, or of shard
/// `shard` of them (`common::shard`): how many ran.
fn runs_as_lowered(subs: &[&str], gc_every: Option<u64>, shard: Option<usize>) -> usize {
    use fixpt_heap::Value;
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs");
    let (mut report, mut ran) = (Vec::new(), 0);
    for &sub in subs {
        let mut paths: Vec<_> = std::fs::read_dir(format!("{dir}/{sub}")).unwrap().map(|p| p.unwrap().path()).collect();
        paths.sort();
        if let Some(k) = shard {
            paths = common::shard(paths, k);
        }
        for path in paths {
            if sub == "bench" && !path.to_string_lossy().contains("tak") {
                continue; // the others are long; the benchmark runs them
            }
            let mut text = std::fs::read_to_string(&path).unwrap();
            if gc_every.is_some() {
                for (program, from, to) in SHORTER_WHILE_COLLECTING {
                    if path.ends_with(program) {
                        assert!(text.contains(from), "{program} has no `{from}` to shorten");
                        text = text.replace(from, to);
                    }
                }
            }
            let mut c = Checker::new();
            let Ok(forms) = c.read_in(FileId(0), &text) else { continue };
            let Ok(done) = c.declare_ahead(&forms) else { continue };
            let tops: Result<Vec<Vec<_>>, _> = forms.iter().zip(done).filter(|(_, d)| !d).map(|(f, _)| c.top_all(f)).collect();
            let tops = tops.map(|t| t.concat());
            let Ok(tops) = tops else { continue };
            let mut s = Fx26Session::lowering(Backend::Bytecode).expect("starts");
            let Ok(Ok(lowered)) = s.run_program(&text).map(|v| v.map_err(|e| e.to_string())) else { continue };
            let got = s.scheme.scope(|sc| {
                let w = sc.make(|m| {
                    let mut comp = fixpt_fx26::cellular::Compiler::new(m.heap(), &c, &text);
                    comp.registers = true;
                    comp.program(&tops).expect("compiles")
                });
                sc.runtime_unrooted().run_word = Some(registers());
                if let Some(n) = gc_every {
                    sc.set_gc_every(n);
                }
                let none = sc.make(|_| Value::NULL);
                match sc.run_word_on(w, none) {
                    Ok(v) => sc.write(v),
                    Err(e) => format!("!! {e}"),
                }
            });
            ran += 1;
            let norm = |v: &str| if v.is_empty() || v == "#u" { "#u".to_string() } else { v.to_string() };
            if norm(&got) != norm(&lowered) {
                report.push(format!("{}: register code {got:?}, lowered {lowered:?}", path.display()));
            }
        }
    }
    assert!(report.is_empty(), "{}", report.join("\n"));
    ran
}

/// `program` in `tests/programs/run`, compiled with register code and run
/// as that, collecting at every `gc_every`th safepoint if asked: what it
/// gives, the words allocated in regions, and how many are live after.
fn run_in_registers(program: &str, gc_every: Option<u64>) -> (String, u64, usize) {
    let (got, words, live, _) = run_in_registers_counting(program, gc_every);
    (got, words, live)
}

/// The same, and how many collections there were.
fn run_in_registers_counting(program: &str, gc_every: Option<u64>) -> (String, u64, usize, u64) {
    let text = std::fs::read_to_string(format!("{}/tests/programs/run/{program}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    run_text_in_registers_counting(&text, gc_every)
}

/// The same, of program `text`.
fn run_text_in_registers_counting(text: &str, gc_every: Option<u64>) -> (String, u64, usize, u64) {
    use fixpt_heap::Value;
    let mut c = Checker::new();
    let forms = c.read_in(FileId(0), text).expect("reads");
    let done = c.declare_ahead(&forms).expect("declares");
    let tops: Vec<_> = forms.iter().zip(done).filter(|(_, d)| !d).flat_map(|(f, _)| c.top_all(f).expect("checks")).collect();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    s.scheme.scope(|sc| {
        let w = sc.make(|m| {
            let mut comp = fixpt_fx26::cellular::Compiler::new(m.heap(), &c, text);
            comp.registers = true;
            comp.program(&tops).expect("compiles")
        });
        sc.runtime_unrooted().run_word = Some(registers());
        if let Some(n) = gc_every {
            sc.set_gc_every(n);
        }
        let none = sc.make(|_| Value::NULL);
        let got = sc.run_word_on(w, none).map(|v| sc.write(v)).unwrap_or_else(|e| format!("!! {e}"));
        let h = &sc.runtime_unrooted().heap;
        (got, h.region_words(), h.live_regions(), h.gc_count)
    })
}

/// A `letrena`'s `rcons`s, in the helpers its body makes, are made in the
/// heap's regions, which are all ended when the program is done; and the
/// same, collecting at every safepoint, when the regions are roots.
#[test]
fn a_letrena_allocates_in_its_region() {
    for gc_every in [None, Some(1)] {
        let (got, words, live) = run_in_registers("arena.fx", gc_every);
        assert_eq!(got, (1000 * 55).to_string());
        assert_eq!(words, 1000 * 20, "ten pairs each call, in a region");
        assert_eq!(live, 0);
    }
}

/// `placing-in`'s sums and products, a list of its own, are built in the
/// `letrena`'s region as `rcons`'s pairs are, and never in the heap: no copy
/// is made, so the heap's words do not grow with the calls, as each call's
/// region's do (`docs/fx26.md`, "Sums and products in a place"). Counted
/// with no collection, which gives back words the count has seen.
#[test]
fn placing_in_builds_sums_and_products_in_a_region() {
    for gc_every in [None, Some(1)] {
        let (got, words, live) = run_in_registers("arena-data.fx", gc_every);
        assert_eq!(got, (1000 * 55).to_string());
        assert_eq!(words, 1000 * 84, "eleven sums and ten products each call, four words each, in a region");
        assert_eq!(live, 0);
    }
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/run/arena-data.fx")).unwrap();
    let heap_of = |calls: u64| {
        let (got, words, heap) = run_text_in_heap(&text.replace("(total 1000 0)", &format!("(total {calls} 0)")));
        assert_eq!((got, words), ((calls * 55).to_string(), calls * 84));
        heap
    };
    assert_eq!(heap_of(1000), heap_of(2000), "nothing built in the heap each call");
}

/// Plain `cons`es `placing-in` gives, of the place's type, are built in the
/// `letrena`'s region as `rcons`'s are, and never in the heap
/// (`docs/fx26.md`, "Sums and products in a place").
#[test]
fn placing_in_builds_pairs_in_a_region() {
    for gc_every in [None, Some(1)] {
        let (got, words, live) = run_in_registers("placing-in-pairs.fx", gc_every);
        assert_eq!(got, (1000 * 55).to_string());
        assert_eq!(words, 1000 * 20, "ten pairs each call, two words each, in a region");
        assert_eq!(live, 0);
    }
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/run/placing-in-pairs.fx")).unwrap();
    let heap_of = |calls: u64| {
        let (got, words, heap) = run_text_in_heap(&text.replace("(total 1000 0)", &format!("(total {calls} 0)")));
        assert_eq!((got, words), ((calls * 55).to_string(), calls * 20));
        heap
    };
    assert_eq!(heap_of(1000), heap_of(2000), "nothing built in the heap each call");
}

/// Program `text`'s value in register code, the words allocated in regions,
/// and those allocated in the heap while it ran, with no collection.
fn run_text_in_heap(text: &str) -> (String, u64, u64) {
    use fixpt_heap::Value;
    let mut c = Checker::new();
    let forms = c.read_in(FileId(0), text).expect("reads");
    let done = c.declare_ahead(&forms).expect("declares");
    let tops: Vec<_> = forms.iter().zip(done).filter(|(_, d)| !d).flat_map(|(f, _)| c.top_all(f).expect("checks")).collect();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    s.scheme.scope(|sc| {
        let w = sc.make(|m| {
            let mut comp = fixpt_fx26::cellular::Compiler::new(m.heap(), &c, text);
            comp.registers = true;
            comp.program(&tops).expect("compiles")
        });
        sc.runtime_unrooted().run_word = Some(registers());
        let none = sc.make(|_| Value::NULL);
        let h = &sc.runtime_unrooted().heap;
        let before = h.allocated() - h.region_words();
        let got = sc.run_word_on(w, none).map(|v| sc.write(v)).unwrap_or_else(|e| format!("!! {e}"));
        let h = &sc.runtime_unrooted().heap;
        (got, h.region_words(), h.allocated() - h.region_words() - before)
    })
}

/// Closures made by `rlambda`, a `letrec`'s and a list of them, are made
/// in the region too.
#[test]
fn closures_are_made_in_a_region() {
    for gc_every in [None, Some(1)] {
        let (got, words, live) = run_in_registers("region-closures.fx", gc_every);
        assert_eq!(got, "(55 42)");
        assert!(words > 10 * 2 + 10 * 4, "ten pairs and ten closures, and the helpers: {words}");
        assert_eq!(live, 0);
    }
}

/// An abort out of the bodies of regions, to a prompt around them, ends
/// them: none is live when the program is done, though no form's end has
/// ended them.
#[test]
fn an_abort_ends_the_regions_it_leaves() {
    for gc_every in [None, Some(1)] {
        let (got, words, live) = run_in_registers("region-escapes.fx", gc_every);
        assert_eq!(got, (500 * 1001).to_string());
        assert_eq!(words, 1000 * 4, "two pairs each round");
        assert_eq!(live, 0);
    }
}

/// A throw to a whole continuation, out of the bodies of regions entered
/// since it was taken, ends them, as an abort does
/// (`docs/research/soundness-findings.md`, F7).
#[test]
fn a_throw_ends_the_regions_it_leaves() {
    for gc_every in [None, Some(1)] {
        let (got, words, live) = run_in_registers("region-throws.fx", gc_every);
        assert_eq!(got, (500 * 1001).to_string());
        assert_eq!(words, 1000 * 4, "two pairs each round");
        assert_eq!(live, 0);
    }
}

/// A `letreap` is collected while its body runs: 8,000,000 pairs go
/// through it, though it holds a thousand live at a time; and it ends.
/// `reap.fx` run longer than the 300 rounds it makes everywhere: what a
/// reap takes counts toward a major collection's budget (at least 4M
/// words), as what the heap takes does, and 300 rounds take 600K.
#[test]
fn a_letreap_is_collected_as_it_runs() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/run/reap.fx")).unwrap();
    let text = text.replace("(churn 300)", "(churn 8000)");
    for gc_every in [None, Some(1000)] {
        let (got, words, live, collections) = run_text_in_registers_counting(&text, gc_every);
        assert_eq!(got, "500500");
        assert!(words >= 8000 * 1000 * 2, "{words}");
        assert_eq!(live, 0);
        assert!(collections >= 3, "what the reap takes starts collections: {collections}");
    }
}

/// A map over a lambda: `map1` only calls `f`, or passes it on to itself,
/// so the call runs a copy of `map1` made for the lambda (named for both),
/// whose calls of `f` are the lambda's body, `k` read from the lambda's
/// closure, and whose calls of itself are by its own entry; each call
/// behind a guard that `map1` is still what the copy was made from.
#[test]
fn a_map_over_a_lambda_is_specialized() {
    let out = shown(include_str!("programs/run/map-specialized.fx"));
    let copy = out.split("\nword map1@lambda@").nth(1).expect("a copy of map1");
    let copy = copy.split("\nword ").next().unwrap_or(copy);
    for want in ["field 3", "op2 int-add", "global map1", "op2imm eq", "invokeself 2"] {
        assert!(copy.contains(want), "{want}:\n{copy}");
    }
    assert!(!copy.contains("invoke 1"), "the lambda is not called:\n{copy}");
}

/// Constants through inlining: `(sum2 i 2)` is `(+ (dbl i) (dbl 2))`, and
/// `(dbl 2)`, `(+ 2 2)`, is 4, folded; behind `dbl`'s guard, since `dbl`
/// may yet be redefined, so the sum is not folded further.
#[test]
fn constants_are_folded_through_inlined_calls() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/bench/helpers.fx")).unwrap();
    let out = shown(&text);
    assert!(out.contains("const 4"), "{out}");
}

/// A `letrec`-bound procedure entered and calling itself only in tail
/// position is a join point: `count`'s `loop` is no closure and no call,
/// but code in `count` itself, its parameters in registers (`count` a
/// leaf), each call a jump.
#[test]
fn a_loop_entered_in_tail_position_is_a_join_point() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/bench/loop.fx")).unwrap();
    let out = shown(&text);
    let count = out.split("its register code").nth(1).expect("register code");
    let count = count.split("\nword ").next().unwrap_or(count);
    assert!(!count.contains("lambda") && !count.contains("invoke") && !count.contains("save"), "{count}");
    assert!(count.contains("movereg") && count.contains("branch"), "{count}");
}

/// A body that inlines, where no global can change while it runs, has two
/// versions: after `args`, one `global-guard` for each global it assumes,
/// then the fast version, a leaf (no `save`) with no guard inside; the
/// plain one, as ever, after.
#[test]
fn a_body_that_inlines_has_two_versions() {
    let out = shown(include_str!("programs/run/versions.fx"));
    let step = out.split("its register code").find(|c| c.contains("global-guard sum2") && c.contains("0: args 2")).expect("step's register code");
    let lines: Vec<&str> = step.lines().skip(1).take_while(|l| !l.is_empty()).collect();
    assert!(lines[0].contains("args 2"), "{step}");
    let guards = lines.iter().skip(1).take_while(|l| l.contains("global-guard")).count();
    assert!(guards >= 2, "{step}");
    let fast: Vec<&&str> = lines.iter().skip(1 + guards).take_while(|l| !l.contains("save")).collect();
    assert!(fast.iter().any(|l| l.contains("return")) && !fast.iter().any(|l| l.contains("global-guard") || l.contains("invoke")), "{step}");
}

/// A lambda inside another has one word, made by the stack code of the body
/// it is in, which the register code of that body uses too: not one more
/// for each, and so twice as many at every depth. Both compilers.
#[test]
fn a_nested_lambda_is_compiled_once() {
    let text = "(lambda ((a int)) (lambda ((b int)) (lambda ((c int)) (lambda ((d int)) (+ a (+ b (+ c d)))))))";
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        let words = code.lines().filter(|l| l.starts_with("word ")).count();
        // The program's word and the four lambdas'.
        assert_eq!(words, 5, "{who}:\n{code}");
    }
}

/// A constructor called on constants, inlined in a fast version, is a
/// constant made once while compiling: no `%make-frozen` when it runs.
/// Both compilers.
#[test]
fn a_constructor_of_constants_is_made_once() {
    let text = "(define-datatype col (red) (rgb int int int))
                (define* f (subr pure () col) (lambda () (rgb 1 2 3)))
                (f)";
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        let f = &code[code.find("its register code").expect("register code")..];
        let fast = &f[..f.find("global rgb").expect("the plain version")];
        assert!(fast.contains("const #<sum rgb>") && !fast.contains("%make-frozen"), "{who}:\n{f}");
    }
}

/// A constant first goes second, an immediate, where the operation does not
/// care which; and a chain of `+` and `-` of constants adds their sum at
/// once (integers are exact). Both compilers.
#[test]
fn constants_are_combined_and_made_immediates() {
    let text = "(define* f (subr pure (int) int) (lambda (x) (- (+ 1 (+ 2 x)) 10))) (f 3)";
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        let ops: Vec<&str> = code.lines().filter(|l| l.contains("op2")).collect();
        assert_eq!(ops.len(), 1, "{who}:\n{code}");
        assert!(ops[0].ends_with("op2imm int-sub 7"), "{who}:\n{code}");
    }
}

/// A test made of `and`, `or` and `not` is jumps: each comparison branches
/// straight to where its outcome goes, and no boolean is made (Twobit's
/// `pass2if.sch` gets there by rewriting `if`s in tests). Both compilers.
#[test]
fn a_compound_test_is_jumps() {
    let text = "(define* f (subr pure (int int) int)
                  (lambda (x y) (if (and (< x 10) (not (= y 0))) 1 (if (or (= x 3) (< y x)) 2 3))))
                (f 3 4)";
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        let reg = &code[code.find("its register code").expect("register code")..];
        let n = |op: &str| reg.lines().filter(|l| l.contains(op)).count();
        assert_eq!((n("branchf"), n("brancht"), n("const #")), (2, 2, 0), "{who}:\n{reg}");
    }
}

/// `letrec` procedures only called are lambda-lifted: no closure made
/// for them when the `letrec` runs; each call passes what they would have
/// captured, to a closure over nothing made once; a tail call of itself
/// is still a loop. Both compilers.
#[test]
fn letrec_procedures_only_called_are_lifted() {
    let text = include_str!("programs/run/lifted-loop.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        // `f`'s body makes no closure; it calls `up` by a closure constant,
        // `base` and `n` first.
        let f = &code[code.find("\nword f (").expect("f's word, named for it") + 1..];
        let f = &f[..f[1..].find("\nword ").map_or(f.len(), |i| i + 1)];
        assert!(!f.contains("lambda word") && !f.contains("closure word") && f.contains("closure of"), "{who}:\n{f}");
        assert!(f.contains("invoke 4") || f.contains("tcall 4"), "{who}:\n{f}");
        // `up`'s loop is a jump.
        assert!(code.contains("branch →"), "{who}:\n{code}");
    }
}

/// A lambda applied at once is a `let`: no closure is made for it, and
/// nothing is called. Both compilers.
#[test]
fn a_lambda_applied_at_once_is_a_let() {
    let text = "(define* f (subr pure (int) int) (lambda (n) ((lambda ((y int)) (+ y n)) 3))) (f 4)";
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        let f = &code[code.find("\nword f (").expect("f's word, named for it") + 1..];
        let f = &f[..f[1..].find("\nword ").map_or(f.len(), |i| i + 1)];
        assert!(!f.contains("closure") && !f.contains("lambda word") && !f.contains("invoke") && !f.contains("call"), "{who}:\n{f}");
    }
}

/// A procedure whose value is a closure it makes, and that calls nothing,
/// is a leaf: no frame. Its free values are moved into REG1…REGn with none
/// overwritten before it is read. Both compilers.
#[test]
fn a_procedure_that_only_makes_a_closure_is_a_leaf() {
    let text = include_str!("programs/run/leaf-closures.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        let blocks: Vec<&str> = code.split("its register code").skip(1).map(|b| b.split("\n\n").next().unwrap_or(b)).collect();
        assert!(blocks.iter().any(|b| b.contains("lambda word") && !b.contains("save")), "{who}:\n{code}");
    }
    // Two free values swapped between registers: a cycle, through RESULT.
    let text = "(define* f (subr pure (int int) (subr pure () int)) (lambda (a b) (lambda () (- b a)))) ((f 1 5))";
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    assert_eq!(fx26, rust);
}

/// A module's member re-exported, `(define inc (with m inc))`, is inlined
/// where the re-export is called, behind the global's guard, as a global
/// defined as the lambda is: else each call is a full call (`TODO.md` §38).
/// Both compilers.
#[test]
fn a_reexported_module_member_is_inlined() {
    let text = include_str!("programs/run/reexport-inlined.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    for (who, code) in [("FX-26", fx26), ("Rust", rust)] {
        let code = code.unwrap_or_else(|e| panic!("{who}: {e}"));
        assert!(code.contains("global-guard inc"), "{who}:\n{code}");
    }
}

/// The gaps the survey's planted case showed (`TODO.md` §44), closed in a
/// fast version, where `k` is the constant 3: `(+ x 0)` is `x`, the inner
/// `(< x k)` is decided by the outer one, and `(* k 2)` is 6. Both
/// compilers, the same code.
#[test]
fn identities_decided_tests_and_products_fold() {
    let text = "(define k int 3)\n\
                (define* f (subr (read (globals k)) (int) int)\n\
                  (lambda (x) (if (< x k) (if (< x k) (+ x 0) 2) (* k 2))))\n";
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    let code = rust.split("\nword f ").nth(1).expect("f");
    let code = code.split("its register code").nth(1).expect("its register code");
    // The fast version: up to the guard's target, where the plain one is.
    let plain_at = code.split("else → ").nth(1).and_then(|r| r.split_whitespace().next()).expect("a guard");
    let fast = code.split(&format!("\n{:>8}: ", plain_at)).next().expect("the fast version");
    assert!(!fast.contains("int-add 0"), "x + 0 kept:\n{code}");
    assert!(fast.contains("const 6"), "3 * 2 not folded:\n{code}");
    assert_eq!(fast.matches("op2imm int-less 3").count(), 1, "the test made twice:\n{code}");
}

/// A search of a constant list, nothing writing it, unrolled where the list
/// is known (`programs/run/unrolled-lists.fx`, `TODO.md` §44): the list
/// made by `list`, by a small helper seen through, or by `cons` onto
/// another; each call's tests in line, behind guards on the procedure's
/// global and the list's. Both compilers, the same code.
#[test]
fn constant_lists_are_unrolled_through_helpers() {
    let text = include_str!("programs/run/unrolled-lists.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    // `nil` is a constant list too: its search is `#f` behind the guards.
    let none = rust.split("\nword in-none ").nth(1).expect("in-none");
    let none = none.split("its register code").nth(1).expect("its register code");
    assert!(none.contains("global-guard k-none written 1") && none.contains("const #f"), "in-none:\n{none}");
    for (word, list, elems) in [("in-k", "k", ["a", "b", "c"]), ("in-helper", "k-helper", ["p", "q", "r"])] {
        let code = rust.split(&format!("\nword {word} ")).nth(1).expect("the word");
        let code = code.split("its register code").nth(1).expect("its register code");
        let code = code.split("\nword ").next().unwrap_or(code);
        for want in [format!("global-guard one-of? written 1"), format!("global-guard {list} written 1")] {
            assert!(code.contains(&want), "{word}: {want}:\n{code}");
        }
        for e in elems {
            assert!(code.contains(&format!("op2imm eq {e}")), "{word}: {e} tested in line:\n{code}");
        }
    }
}

/// A module's literal members folded through a `with` in a fast version
/// (`TODO.md` §42), behind one `global-guard` of the module's global: the
/// test decided, the sum an immediate; and the plain version, a leaf, keeps
/// the values the `with` names in registers, as a `let`'s. Both compilers,
/// the same code.
#[test]
fn module_members_are_folded_through_with() {
    let text = "(define m (module (define k int 3) (define flag bool #t)))\n\
                (define* step (subr (read (globals m)) (int) int)\n\
                  (lambda (x) (with m (if flag (+ x k) (- x k)))))\n";
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    let step = rust.split("\nword step").nth(1).expect("step");
    let step = step.split("its register code").nth(1).expect("its register code");
    let (fast, plain) = step.split_once("return").expect("the fast version returns");
    for want in ["global-guard m written 1", "op2imm int-add 3"] {
        assert!(fast.contains(want), "{want}:\n{step}");
    }
    assert!(!fast.contains("branch"), "the test decided:\n{step}");
    assert!(plain.contains("field 3") && plain.contains("setreg"), "in registers:\n{step}");
}

/// Constants folded in a fast version (`TODO.md` §42): `step` names `k`
/// and `flag`, defined as literals, so its fast version assumes them, a
/// `global-guard` each at its start (each written once, by its definition),
/// its test decided (the `else` gone) and its sum an immediate; the plain
/// version reads the globals.
#[test]
fn constants_are_folded_behind_global_guards() {
    let out = shown(
        "(define k int 3)\n(define flag bool #t)\n\
         (define* step (subr pure (int) int) (lambda (x) (if flag (+ x k) (- x k))))\n",
    );
    let step = out.split("\nword step").nth(1).expect("step");
    let step = step.split("its register code").nth(1).expect("its register code");
    for want in ["global-guard flag written 1", "global-guard k written 1", "op2imm int-add 3", "global k"] {
        assert!(step.contains(want), "{want}:\n{step}");
    }
}

/// The machine that runs register code; where neither arm64 nor x86_64
/// code can run, the Rust machine, running the same words' cells.
fn registers() -> fixpt_runtime::RunWord {
    if fixpt_native::CELLULAR_AVAILABLE { fixpt_native::cellular::run_word_registers } else { fixpt_engine::cellular::run_word }
}

/// A module's member called by another, inlined unguarded (`TODO.md`
/// §326, `programs/run/module-members-inlined.fx`): `run`'s loop calls
/// `bump` and `twice` and is left with no call but its own, and no guard;
/// the members a name bound on the way hides are called. Both compilers,
/// the same code.
#[test]
fn a_modules_members_are_inlined_where_another_calls_them() {
    let text = include_str!("programs/run/module-members-inlined.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    // A word's register code, by the name it is defined as.
    let regs = |name: &str| {
        let word = rust.split(&format!("\nword {name}@")).nth(1).unwrap_or_else(|| panic!("no word {name}:\n{rust}"));
        let word = word.split("\nword ").next().unwrap_or(word);
        word.split("its register code").nth(1).unwrap_or_else(|| panic!("{name} has no register code:\n{word}")).to_string()
    };
    let run = regs("run");
    assert!(!run.contains("invoke") && !run.contains("global-guard"), "a call left in `run`:\n{run}");
    assert!(run.contains("%fx26-mul") && run.contains("int-add 1"), "`twice` and `bump` not in `run`:\n{run}");
    // Hidden by a parameter: called.
    assert!(regs("by-parameter").contains("invoke"), "{rust}");
}

/// A module's members re-exported through a chain (`TODO.md` §326, stage
/// 2): `(define m lib)` keeps `lib`'s members, as `(define m (load-module
/// …))` keeps the file's its hidden global has, and a re-export of `m`'s
/// is inlined where called, behind the guard of a global's. Both compilers
/// the same code.
#[test]
fn members_reexported_through_a_chain_are_inlined() {
    let text = include_str!("programs/run/members-reexported-chain.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    let word = rust.split("\nword run").nth(1).unwrap_or_else(|| panic!("no word run:\n{rust}"));
    let run = word.split("its register code").nth(1).unwrap_or_else(|| panic!("no register code:\n{word}"));
    let run = run.split("\nword ").next().unwrap_or(run);
    assert!(run.contains("global-guard neg") && run.contains("global-guard var"), "{run}");
    assert!(run.contains("%fx26-bitwise-xor") && run.contains("%fx26-arithmetic-shift"), "{run}");
}

/// `equal?` of a quoted symbol runs as `eq?` (`TODO.md` §326, 3): of the
/// word's three tests, only the one against a variable calls the
/// runtime's `equal?`, in cellular and register code; both compilers the
/// same code.
#[test]
fn equal_of_a_quoted_symbol_is_eq() {
    let text = include_str!("programs/run/equal-symbol.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    let word = rust.split("\nword kind").nth(1).unwrap_or_else(|| panic!("no word kind:\n{rust}"));
    let word = word.split("\nword ").next().unwrap_or(word);
    let (cells, regs) = word.split_once("its register code").unwrap_or_else(|| panic!("no register code:\n{word}"));
    for code in [cells, regs] {
        assert_eq!(code.matches("%fx26-equal?").count(), 1, "{word}");
    }
}

/// A module file's members called by another module file importing them
/// (`TODO.md` §326, stage 2 in a module file): inlined in `run`'s fast
/// version, the guard on the global holding the other's module at its
/// start, none in the loop; both compilers the same code.
#[test]
fn members_imported_by_a_module_file_are_inlined_behind_a_guard() {
    let dir = format!("{}/tests/programs/modules", env!("CARGO_MANIFEST_DIR"));
    let text = include_str!("programs/modules/import-members.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    s.checker.base_dir = Some(std::path::PathBuf::from(dir));
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    let word = rust.split("\nword run").nth(1).unwrap_or_else(|| panic!("no word run:\n{rust}"));
    let run = word.split("its register code").nth(1).unwrap_or_else(|| panic!("no register code:\n{word}"));
    let run = run.split("\nword ").next().unwrap_or(run);
    let guard = run.find("global-guard %shared:").unwrap_or_else(|| panic!("no guard:\n{run}"));
    assert!(guard < run.find("save").unwrap_or(0), "the guard first:\n{run}");
    assert!(run.contains("%fx26-bitwise-xor") && run.contains("%fx26-arithmetic-shift"), "{run}");
}

/// `equal?` as its operands' types say it runs (`TODO.md` §326, 3): each
/// word of `equal-kinds.fx` compares as its types say, in cellular and
/// register code, and only those whose operands' types say nothing (an
/// `int` and a datum; an `allof` whose members find two) call the
/// runtime's `equal?`; both compilers the same code.
#[test]
fn equal_runs_as_its_operands_types_say() {
    let text = include_str!("programs/run/equal-kinds.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    let ops = [
        ("syms", "eq"), ("ints", "int-eq"), ("strs", "string=?"), ("texts", "%fx26-utf8=?"), ("bvs", "%fx26-bytevector=?"),
        ("opt", "eq"), ("small", "eq"), ("lit", "eq"), ("wide", "%fx26-equal?"), ("both", "%fx26-equal?"),
    ];
    for (name, op) in ops {
        let word = rust.split(&format!("\nword {name}")).nth(1).unwrap_or_else(|| panic!("no word {name}:\n{rust}"));
        let word = word.split("\nword ").next().unwrap_or(word);
        let (cells, regs) = word.split_once("its register code").unwrap_or_else(|| panic!("no register code:\n{word}"));
        for code in [cells, regs] {
            let has = |o: &str| code.lines().any(|l| l.split_whitespace().any(|w| w == o));
            assert!(has(op), "{name} has no {op}:\n{word}");
            assert_eq!(has("%fx26-equal?"), op == "%fx26-equal?", "{name}:\n{word}");
        }
    }
}

/// `eqv?` runs as its witness's description says (`TODO.md` §326, 3):
/// `eq?`, `=`, `string=?`, `utf8=?`, `bytevector=?`, its witness left out;
/// of floats, frozen lists and an `allof` whose members find two, the
/// runtime's `eqv-by?`; both compilers the same code.
#[test]
fn eqv_runs_as_its_witness_says() {
    let text = include_str!("programs/run/eqv-kinds.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    let by = "%fx26-eqv-by?";
    let ops = [
        ("syms", "eq"), ("ints", "int-eq"), ("strs", "string=?"), ("texts", "%fx26-utf8=?"), ("bvs", "%fx26-bytevector=?"),
        ("opt", "eq"), ("refs", "eq"), ("flos", by), ("lists", by), ("both", by),
    ];
    for (name, op) in ops {
        let word = rust.split(&format!("\nword {name}")).nth(1).unwrap_or_else(|| panic!("no word {name}:\n{rust}"));
        let word = word.split("\nword ").next().unwrap_or(word);
        let (cells, regs) = word.split_once("its register code").unwrap_or_else(|| panic!("no register code:\n{word}"));
        for code in [cells, regs] {
            let has = |o: &str| code.lines().any(|l| l.split_whitespace().any(|w| w == o));
            assert!(has(op), "{name} has no {op}:\n{word}");
            assert_eq!(has(by), op == by, "{name}:\n{word}");
        }
    }
}

/// `(string->symbol "name")` of a literal is the quote `'name` (`TODO.md`
/// §326, 2): `op-of` calls no `string->symbol`, in cellular and register
/// code; `made`, of a string made at run time, does; both compilers the
/// same code.
#[test]
fn a_literal_strings_symbol_is_its_quote() {
    let text = include_str!("programs/run/string-symbol.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (fx26, rust) = fixpt_fx26::compare::both_compilers(&mut s, text).expect("checks");
    let (fx26, rust) = (fx26.expect("FX-26 compiles"), rust.expect("Rust compiles"));
    assert_eq!(fx26, rust);
    for (name, calls) in [("op-of", false), ("made", true)] {
        let word = rust.split(&format!("\nword {name}")).nth(1).unwrap_or_else(|| panic!("no word {name}:\n{rust}"));
        let word = word.split("\nword ").next().unwrap_or(word);
        let (cells, regs) = word.split_once("its register code").unwrap_or_else(|| panic!("no register code:\n{word}"));
        for code in [cells, regs] {
            assert_eq!(code.contains("prim %fx26-string->symbol"), calls, "{name}:\n{word}");
        }
    }
}
