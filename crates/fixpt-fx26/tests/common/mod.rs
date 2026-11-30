//! What more than one test of compiled code needs.
#![allow(dead_code)]

use fixpt_heap::{Heap, Value};
use fixpt_hash::HashMap;

/// Whether words `a` and `b` are the same code: cell for cell, the words
/// they call compared the same way, and each global's cell in one standing
/// for one in the other, consistently. `pairs` is what is assumed so far.
pub fn same_code(h: &Heap, a: Value, b: Value, pairs: &mut HashMap<u64, u64>, why: &mut String) -> bool {
    if let Some(&x) = pairs.get(&a.raw()) {
        return x == b.raw() || { *why = format!("{} is matched twice", fixpt_runtime::write_value(h, a)); false };
    }
    // Code, and globals' cells, are compared by structure; anything else,
    // a literal, by how it is written.
    let code = |v: Value| {
        v.is_bloblet()
            && ["cellular-code", "cellular-closure", "bloblet", "register-code"].iter().any(|k| h.bloblet_kind(v) == fixpt_heap::layout::kind(k))
    };
    let (ka, kb) = (code(a).then(|| h.bloblet_kind(a)), code(b).then(|| h.bloblet_kind(b)));
    if ka.is_none() || kb.is_none() {
        let (wa, wb) = (fixpt_runtime::write_value(h, a), fixpt_runtime::write_value(h, b));
        if wa != wb {
            *why = format!("{wa} and {wb}");
        }
        return wa == wb;
    }
    if ka != kb {
        *why = format!("kinds {ka:?} and {kb:?}");
        return false;
    }
    pairs.insert(a.raw(), b.raw());
    // A global's cell stands for the global; what is in it depends on
    // whether the program has run.
    if ka == Some(fixpt_heap::layout::kind("bloblet")) {
        return true;
    }
    let (na, nb) = (h.bloblet_head(a).fields, h.bloblet_head(b).fields);
    if na != nb {
        *why = format!("{}: {} fields and {}", fixpt_runtime::write_value(h, h.bloblet_slot(a, fixpt_heap::layout::cellular::WORD_NAME)), na, nb);
        return false;
    }
    // A register word's places: where each expression's code starts.
    if ka == Some(fixpt_heap::layout::kind("register-code")) && h.register_places(a) != h.register_places(b) {
        *why = format!("{}'s places {:?} and {:?}", fixpt_runtime::write_value(h, h.bloblet_slot(a, fixpt_heap::layout::cellular::WORD_NAME)), h.register_places(a), h.register_places(b));
        return false;
    }
    // Field 1 is the trailer; the rest are values. A word's entry is
    // `docol`, or its compiled code: the same cells either way; a register
    // word's, 0 or its compiled code. A word's twin, its register code, is
    // compared as code, as the word is.
    let entry = |w: Value, i: usize| {
        let v = h.bloblet_slot(w, i); // fields: compared field by field, by its layout
        let word = ka == Some(fixpt_heap::layout::kind("cellular-code"));
        let register = ka == Some(fixpt_heap::layout::kind("register-code"));
        let native = i == fixpt_heap::layout::cellular::WORD_ENTRY && (word || register) && v.is_bloblet();
        if native { Value::fixnum(0) } else { v }
    };
    (2..=na).all(|i| same_code(h, entry(a, i), entry(b, i), pairs, why))
}

/// How many register words (twins) the code reachable from word `w` has: to
/// see that a comparison of register code compared some.
pub fn register_words(h: &Heap, w: Value, seen: &mut fixpt_hash::HashSet<u64>) -> usize {
    if !w.is_bloblet() || !seen.insert(w.raw()) {
        return 0;
    }
    let k = h.bloblet_kind(w);
    let own = (k == fixpt_heap::layout::kind("register-code")) as usize;
    if k != fixpt_heap::layout::kind("cellular-code") && k != fixpt_heap::layout::kind("register-code") {
        return 0;
    }
    own + h.bloblet_values(w).into_iter().map(|v| register_words(h, v, seen)).sum::<usize>()
}

/// How far a long sweep has got, said on the terminal as it goes: at most
/// every 30 s, so a sweep that is quick says nothing. Written to `stderr`
/// itself, not by `eprintln!`, which the test harness holds until the test
/// ends.
pub struct Progress {
    what: String,
    total: usize,
    start: std::time::Instant,
    last: std::time::Instant,
}

impl Progress {
    pub fn new(what: impl Into<String>, total: usize) -> Progress {
        let now = std::time::Instant::now();
        Progress { what: what.into(), total, start: now, last: now }
    }

    /// `done` of the total are done.
    pub fn at(&mut self, done: usize) {
        if self.last.elapsed() >= std::time::Duration::from_secs(30) {
            self.last = std::time::Instant::now();
            use std::io::Write;
            let line = format!("    {}: {done} of {} ({:.0?})\n", self.what, self.total, self.start.elapsed());
            let _ = std::io::stderr().write_all(line.as_bytes());
        }
    }
}

thread_local! {
    /// This thread's session for the pieces written in FX-26: loading them
    /// is most of a check's or a compile's cost (1.3 s, against a few ms for
    /// a small program), and each program they are given begins afresh
    /// (`check-program` resets the checker; the compiler's globals only
    /// shadow), so one session serves every program a test gives them.
    static OWN: std::cell::RefCell<Option<fixpt_fx26::session::Fx26Session>> = const { std::cell::RefCell::new(None) };
    /// A second, for the evaluator written in FX-26 alone (Heist's,
    /// `FIXPT-CHANGES.md` F1): the scheduler's prompt tag is the runtime's,
    /// made once (`%sched` 12, 13), and a tag compiled code made is not one
    /// the evaluator can use, nor the other way round, so a program with
    /// processes evaluated after one compiled in the same session fails.
    static OWN_EVAL: std::cell::RefCell<Option<fixpt_fx26::session::Fx26Session>> = const { std::cell::RefCell::new(None) };
}

/// A session whose pieces written in FX-26 (checker, compilers, and what
/// else the front end has) run as register code on the hand register
/// machine, as the REPL's do, read back from their cache once made. The
/// reader stays lowered. Lowered, on the bytecode VM, they are some 30
/// times as slow: the tests that run them on every program, or every word
/// of the front end, took most of the suite's time.
/// (`the_front_end_compiled_checks_alike` compares the two.)
pub fn session() -> fixpt_fx26::session::Fx26Session {
    let mut s = fixpt_fx26::session::Fx26Session::with_backend(fixpt_engine::Backend::Bytecode).expect("starts");
    // Where no machine code runs, on the cellular machine written in Rust.
    s.scheme.runtime_unrooted().front_end_run_word =
        Some(if fixpt_native::CELLULAR_AVAILABLE { fixpt_native::cellular::run_word_registers } else { fixpt_engine::cellular::run_word });
    s.front_end_compiled = true;
    s
}

/// [`session`], its front end loaded, and no step limit: for a test that
/// calls the front end's compilers itself.
pub fn front_end_session() -> fixpt_fx26::session::Fx26Session {
    let mut s = session();
    s.load_own_pieces().expect("loads");
    s.scheme.set_step_limit(None);
    s
}

/// `f` with this thread's session for the pieces written in FX-26
/// (`session`), made on first use.
pub fn with_own<R>(f: impl FnOnce(&mut fixpt_fx26::session::Fx26Session) -> R) -> R {
    OWN.with(|s| {
        let mut s = s.borrow_mut();
        let s = s.get_or_insert_with(session);
        f(s)
    })
}

/// `f` with this thread's session for the evaluator written in FX-26 alone
/// (`OWN_EVAL`), made on first use.
pub fn with_own_eval<R>(f: impl FnOnce(&mut fixpt_fx26::session::Fx26Session) -> R) -> R {
    OWN_EVAL.with(|s| {
        let mut s = s.borrow_mut();
        let s = s.get_or_insert_with(session);
        f(s)
    })
}

/// How many shards a long test's programs are dealt into, a test for each
/// ([`sharded`]), so that nextest runs them at once (`TODO.md` §167).
pub const SHARDS: usize = 8;

/// The items of shard `k` of [`SHARDS`]: every `SHARDS`th from the `k`th,
/// so that the long and the short are spread, and a program added needs no
/// test added.
pub fn shard<T>(items: impl IntoIterator<Item = T>, k: usize) -> Vec<T> {
    items.into_iter().enumerate().filter(|(i, _)| i % SHARDS == k).map(|(_, x)| x).collect()
}

/// A module `$module` of a test for each shard of [`SHARDS`], each calling
/// `$f(k)` of the module this is used in.
#[allow(unused_macros)]
macro_rules! sharded {
    ($module:ident, $f:ident) => {
        mod $module {
            #[test]
            fn shard_0() {
                super::$f(0);
            }
            #[test]
            fn shard_1() {
                super::$f(1);
            }
            #[test]
            fn shard_2() {
                super::$f(2);
            }
            #[test]
            fn shard_3() {
                super::$f(3);
            }
            #[test]
            fn shard_4() {
                super::$f(4);
            }
            #[test]
            fn shard_5() {
                super::$f(5);
            }
            #[test]
            fn shard_6() {
                super::$f(6);
            }
            #[test]
            fn shard_7() {
                super::$f(7);
            }
            const _: () = assert!(crate::common::SHARDS == 8, "a test for each shard");
        }
    };
}
#[allow(unused_imports)]
pub(crate) use sharded;

/// The bootstrap program compiled by the compiler written in FX-26, kept
/// for all these tests and made by `fixpt prewarm`
/// (`fixpt_fx26::bootstrap_cache`).
pub fn bootstrap_compiled(sc: &mut fixpt_fx26::front::Front, registers: bool) -> fixpt_scheme::Handle {
    fixpt_fx26::bootstrap_cache::bootstrap_compiled(sc, registers)
}

/// Each program in `tests/programs/{sub}`, at least `least` of them, does
/// what its first line says: gives a value, `;; => value`, or is refused by
/// both checkers alike, the refusal saying `;; ! words`.
pub fn programs_do_as_they_say(sub: &str, least: usize) {
    let dir = format!("{}/tests/programs/{sub}", env!("CARGO_MANIFEST_DIR"));
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    let mut wrong = Vec::new();
    for path in &names {
        let text = std::fs::read_to_string(path).unwrap();
        let first = text.lines().next().unwrap_or("");
        let mut s = fixpt_fx26::session::Fx26Session::with_backend(fixpt_engine::Backend::Bytecode).expect("starts");
        // A load's path from the program's directory, as `fixpt eval`'s.
        s.checker.base_dir = path.parent().map(|d| d.to_path_buf());
        let got = match s.run_program(&text) {
            Ok(Ok(v)) => Ok(v),
            Ok(Err(e)) => Err(e.to_string()),
            Err(e) => Err(String::from(e.message)),
        };
        let ok = match (first.strip_prefix(";; => "), first.strip_prefix(";; ! "), &got) {
            (Some(want), _, Ok(v)) => v == want,
            // Refused by both alike, not by one of them.
            (_, Some(want), Err(e)) => e.contains(want) && !e.contains("checkers disagree"),
            _ => false,
        };
        if !ok {
            wrong.push(format!("{}: says `{first}`, gives {got:?}", path.display()));
        }
    }
    assert!(names.len() >= least, "only {} programs", names.len());
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
