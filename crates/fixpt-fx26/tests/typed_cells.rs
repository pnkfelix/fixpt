//! Typed cellular code (`docs/research/typed-cellular-code.md`): the Rust
//! compiler's words, each with its certificate, verified against it, over
//! every test program.

use fixpt_engine::Backend;
use fixpt_fx26::session::Fx26Session;
use fixpt_fx26::typed_cells::verify;
use fixpt_fx26::verifying::certified;
use fixpt_fx26::{Checker, Top};
use fixpt_heap::Value;
use std::collections::BTreeMap;

mod common;

fn modules_dir() -> std::path::PathBuf {
    std::path::PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/modules"))
}

/// The directory a test program named `sub/file.fx` loads files from: its
/// own.
fn base_of(name: &str) -> std::path::PathBuf {
    let sub = name.split('/').next().unwrap_or("modules");
    std::path::PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs")).join(sub)
}

/// The Rust checker's forms for `text`, its types kept, or why not.
fn checked(text: &str) -> Result<(Checker, Vec<Top>), String> {
    checked_in(text, modules_dir())
}

/// The same, `text` loading files from `base`.
fn checked_in(text: &str, base: std::path::PathBuf) -> Result<(Checker, Vec<Top>), String> {
    fixpt_fx26::verifying::checked_in(text, Some(base))
}

/// What verifying a program's words found.
#[derive(Default)]
struct Tally {
    words: usize,
    verified: usize,
    discharged: usize,
    stopped: BTreeMap<String, usize>,
    open: usize,
    assumed: usize,
    failed: Vec<String>,
    open_examples: Vec<String>,
    /// Programs the checker refused, and those the compiler did not
    /// compile, whose words were not verified.
    refused: usize,
    uncompiled: usize,
    /// The words not verified, `program `word``; what of the open VCs and
    /// stops is theirs, of `KNOWN_GAPS` or `ONLY_TESTED`.
    unverified: Vec<String>,
    open_gaps: usize,
    stopped_gaps: Vec<String>,
    /// Time spent checking, compiling (with certificates), and verifying.
    check_time: std::time::Duration,
    compile_time: std::time::Duration,
    verify_time: std::time::Duration,
}

fn verify_program(s: &mut Fx26Session, name: &str, text: &str, t: &mut Tally) {
    use std::time::Instant;
    let start = Instant::now();
    let checked = checked_in(text, base_of(name));
    t.check_time += start.elapsed();
    let Ok((mut c, tops)) = checked else {
        t.refused += 1;
        return;
    };
    let Ok(v) = fixpt_fx26::verifying::verify_program(&mut s.scheme, &mut c, text, &tops, Some(base_of(name))) else {
        t.uncompiled += 1;
        return;
    };
    t.compile_time += v.compile_time;
    t.verify_time += v.verify_time;
    if let Some(why) = &v.unsettled {
        t.failed.push(format!("{name}: {why}"));
    }
    for (word, o, _) in &v.words {
        // The word, by its name, in what is said of it.
        let name = &format!("{name} `{}`", word.as_deref().unwrap_or("?"));
        if !o.verified() {
            t.unverified.push(name.clone());
            if KNOWN_GAPS.contains(&name.as_str()) || ONLY_TESTED.contains(&name.as_str()) {
                t.open_gaps += o.open.len();
                t.stopped_gaps.extend(o.stopped.clone());
            }
        }
        t.words += 1;
        t.discharged += o.discharged;
        t.verified += o.verified() as usize;
        if let Some(why) = &o.stopped {
            *t.stopped.entry(why.clone()).or_default() += 1;
            if std::env::var("WHY").is_ok_and(|w| why.contains(&w)) {
                eprintln!("  STOP {name}: {why}");
            }
        }
        t.open += o.open.len();
        t.assumed += o.assumed.len();
        if t.open_examples.len() < 12 {
            t.open_examples.extend(o.open.iter().take(1).map(|x| format!("{name}: {x}")));
        }
        t.failed.extend(o.failed.iter().map(|f| format!("{name}: {f}")));
    }
}

/// Each word of `text` that verifies, mutated one way at a time where it
/// can be, each routine `swaps` names made the other it names (an
/// `int-add` made a `pair-car`, an int taken for a pair). Each mutant must
/// be refused: a VC failed or, with `open` refusing (of a word with a
/// specification), left open.
/// Returns how many mutants were made, and those not refused.
fn mutants(s: &mut Fx26Session, name: &str, text: &str, swaps: &[(&str, &str)], open: bool) -> (usize, Vec<String>) {
    use fixpt_heap::layout::cellular::{operands, routine, ROUTINES, PRIMITIVES, WORD_CELL0};
    let Ok((mut c, tops)) = checked_in(text, base_of(name)) else { return (0, Vec::new()) };
    fixpt_fx26::syn::set_load_base(Some(base_of(name)));
    let (mut made, mut kept) = (0, Vec::new());
    s.scheme.scope(|sc| {
        sc.make(|m| {
            let Ok((certs, unsettled)) = certified(m.heap(), &mut c, text, &tops) else { return Value::NULL };
            assert!(unsettled.is_none(), "not settled: {unsettled:?}");
            for raw in certs.words.keys() {
                let w = Value::from_raw(*raw);
                // (With `open`, only a specified word: another promises
                // nothing its arithmetic could break.)
                if !verify(&mut c, m.heap(), &certs, w).verified() || open && certs.words[raw].spec.is_none() {
                    continue;
                }
                // Each instruction's cell, operands skipped.
                let n = m.heap().bloblet_head(w).fields;
                let mut k = WORD_CELL0;
                while k <= n {
                    let cell = m.heap().bloblet_slot(w, k); // fields: the word's cells, walked by their operands
                    let r = cell.is_fixnum().then(|| cell.as_fixnum() as usize).filter(|r| *r < PRIMITIVES).map(|r| ROUTINES[r].0);
                    let swap = swaps.iter().find(|(from, _)| r == Some(*from)).map(|(_, to)| *to);
                    if let Some(to) = swap {
                        m.heap().set_bloblet_slot(w, k, Value::fixnum(routine(to) as i64)); // fields: that cell, swapped
                        made += 1;
                        let o = verify(&mut c, m.heap(), &certs, w);
                        if o.verified() || o.failed.is_empty() && o.stopped.is_none() && !(open && !o.open.is_empty()) {
                            kept.push(format!("{name}: {} at cell {} made {to}", r.unwrap_or("?"), k - WORD_CELL0));
                        }
                        m.heap().set_bloblet_slot(w, k, cell); // fields: and swapped back
                    }
                    k += 1 + r.map_or(0, operands);
                }
            }
            Value::NULL
        });
    });
    (made, kept)
}

// A verified word changed, in every program, a test for each shard of
// them (`common::shard`), which nextest runs at once.
common::sharded!(a_verified_word_changed_is_refused, mutants_shard);

/// A verified word changed is refused: the verifier is not merely
/// agreeing with the compiler (directions §4, C5's mutation tests). Of
/// shard `k` of the programs.
fn mutants_shard(k: usize) {
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (mut made, mut kept) = (0, Vec::new());
    for (name, text) in common::shard(programs(), k) {
        let (m, k) = mutants(&mut s, &name, &text, &[("int-add", "pair-car"), ("pair-car", "int-add")], false);
        made += m;
        kept.extend(k);
    }
    eprintln!("{made} mutants, {} not refused", kept.len());
    assert!(made > 20 / common::SHARDS, "too few mutants: {made}");
    assert!(kept.is_empty(), "mutants verified:\n{}", kept.join("\n"));
}

/// Each verified word's latent effect made smaller by one atom, in turn:
/// how many were, those that still verified, and those that verified only
/// for the masked expressions' cells (`Cert::masks`) the certificate
/// marks, which would be the verifier masking more than the checker did;
/// and of those still verified, the reads of globals the word's cells do
/// read, which the verifier then let go unseen.
fn weakened(s: &mut Fx26Session, name: &str, text: &str) -> (usize, Vec<String>, Vec<String>, Vec<String>) {
    let Ok((mut c, tops)) = checked_in(text, base_of(name)) else { return (0, Vec::new(), Vec::new(), Vec::new()) };
    fixpt_fx26::syn::set_load_base(Some(base_of(name)));
    let (mut made, mut kept, mut by_masks, mut unseen) = (0, Vec::new(), Vec::new(), Vec::new());
    s.scheme.scope(|sc| {
        sc.make(|m| {
            let Ok((mut certs, unsettled)) = certified(m.heap(), &mut c, text, &tops) else { return Value::NULL };
            assert!(unsettled.is_none(), "not settled: {unsettled:?}");
            let words: Vec<u64> = certs.words.keys().copied().collect();
            for raw in words {
                let w = Value::from_raw(raw);
                let Some(latent) = certs.words[&raw].effect.clone() else { continue };
                let first = verify(&mut c, m.heap(), &certs, w);
                if !first.verified() {
                    continue;
                }
                // A global's read the cells do: one they name, or one the
                // verifier found. A read the latent effect claims beyond them
                // is the language's to allow (`(with m …)` may read `m`, and
                // the compilers do not where the body uses none of its
                // values), not the verifier's to see.
                let done = first.effect.clone().unwrap_or_else(fixpt_fx26::ast::Effect::pure);
                let named = first.named.clone();
                let effects: Vec<_> = certs.words[&raw].variants.iter().map(|v| v.effect.clone()).collect();
                for a in latent.0.iter() {
                    let mut less = latent.clone();
                    less.0.remove(a);
                    // Still said by the rest (`(read @globals)` says every
                    // global's read): no weaker.
                    if fixpt_fx26::ast::Effect(std::iter::once(*a).collect()).within(&less) {
                        continue;
                    }
                    // Of an `allof`'s word, each member's too, which is what
                    // is verified (`Cert::variants`).
                    let cert = certs.words.get_mut(&raw).expect("there");
                    cert.effect = Some(less);
                    for var in &mut cert.variants {
                        var.effect.as_mut().map(|e| e.0.remove(a));
                    }
                    made += 1;
                    if verify(&mut c, m.heap(), &certs, w).verified() {
                        let what = format!("{name}: {a:?} of {}", c.show_effect(&latent));
                        let masks = std::mem::take(&mut certs.words.get_mut(&raw).expect("there").masks);
                        if !verify(&mut c, m.heap(), &certs, w).verified() {
                            by_masks.push(what.clone());
                        }
                        certs.words.get_mut(&raw).expect("there").masks = masks;
                        let read = match a {
                            fixpt_fx26::ast::Atom::Read(fixpt_fx26::ast::Region::Global(g)) => Some(*g),
                            _ => None,
                        };
                        let atom = fixpt_fx26::ast::Effect(std::iter::once(*a).collect());
                        if read.is_some_and(|g| named.contains(&g)) || read.is_some() && atom.within(&done) {
                            unseen.push(what.clone());
                        }
                        kept.push(what);
                    }
                    for (var, e) in certs.words.get_mut(&raw).expect("there").variants.iter_mut().zip(&effects) {
                        var.effect = e.clone();
                    }
                }
                certs.words.get_mut(&raw).expect("there").effect = Some(latent);
            }
            Value::NULL
        });
    });
    (made, kept, by_masks, unseen)
}

// A latent effect weakened, in every program, a test for each shard of
// them (`common::shard`), which nextest runs at once.
common::sharded!(a_latent_effect_weakened_is_not_masked_away, latent_effects_shard);

/// A latent effect made smaller is not verified for what the verifier
/// masks of expressions inside a word: it masks no more than the checker,
/// whose latent effect keeps only what its masking did not drop; and a
/// global's read its cells do is never left out unseen. (Some still verify, for what
/// the verifier does not yet compute: `spin`, and what the scheduler's
/// procedures, trusted at their forms' types, do to its private regions;
/// `TODO.md` §117. `ALL` lists them.) Of shard `k` of the programs.
fn latent_effects_shard(k: usize) {
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (mut made, mut kept, mut by_masks, mut reads) = (0, Vec::new(), Vec::new(), Vec::new());
    for (name, text) in common::shard(programs(), k) {
        let (m, k, b, r) = weakened(&mut s, &name, &text);
        made += m;
        kept.extend(k);
        by_masks.extend(b);
        reads.extend(r);
    }
    eprintln!("{made} latent effects weakened, {} verified still, {} for the masks alone", kept.len(), by_masks.len());
    if std::env::var_os("ALL").is_some() {
        for k in &kept {
            eprintln!("  {k}");
        }
    }
    // A shard's part of the corpus, which programs added shift (shards are
    // by place in the sorted list): half an even share, so that a shard that
    // lost its programs is caught, not one a few short of the mean.
    assert!(made > 10000 / common::SHARDS / 2, "too few weakened: {made}");
    assert!(by_masks.is_empty(), "weakened, and verified for the masks alone:\n{}", by_masks.join("\n"));
    assert!(reads.is_empty(), "a global's read left out, and verified:\n{reads:?}");
}

/// Every test program, by directory, but `specs`, whose programs say
/// whether they verify (`specifications_as_they_say`).
fn programs() -> Vec<(String, String)> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs");
    let mut subs: Vec<String> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap()).filter(|e| e.path().is_dir()).map(|e| e.file_name().to_string_lossy().into_owned()).collect();
    subs.sort();
    let mut out = Vec::new();
    for sub in subs.iter().filter(|d| *d != "specs") {
        let mut names: Vec<_> = std::fs::read_dir(format!("{dir}/{sub}")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "fx")).collect();
        names.sort();
        for p in names {
            out.push((format!("{sub}/{}", p.file_name().unwrap().to_string_lossy()), std::fs::read_to_string(&p).unwrap()));
        }
    }
    out
}

/// Every directory of test programs, verified, a survey: per directory,
/// what verified, stopped, failed or was left open, and the time each
/// phase took; then the programs slowest to verify. Ignored by default;
/// `DIRS=a,b` limits it to some, and `FILES=p,q` verifies those files
/// instead, each word's failures in full.
#[test]
#[ignore]
fn every_directory_surveyed() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs");
    let only: Option<Vec<String>> = std::env::var("DIRS").ok().map(|d| d.split(',').map(String::from).collect());
    let mut subs: Vec<String> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap()).filter(|e| e.path().is_dir()).map(|e| e.file_name().to_string_lossy().into_owned()).collect();
    subs.sort();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    if let Ok(files) = std::env::var("FILES") {
        for f in files.split(',') {
            let mut t = Tally::default();
            verify_program(&mut s, &format!("modules/{f}"), &std::fs::read_to_string(f).unwrap(), &mut t);
            eprintln!("{f}: {} of {} words verified, {} open, refused {}", t.verified, t.words, t.open, t.refused);
            for x in t.failed.iter().chain(&t.open_examples).chain(t.stopped.keys()) {
                eprintln!("  {x}");
            }
        }
        return;
    }
    let mut slow: Vec<(std::time::Duration, std::time::Duration, std::time::Duration, String, usize)> = Vec::new();
    let mut all = Tally::default();
    for sub in subs.iter().filter(|d| only.as_ref().is_none_or(|o| o.contains(d))) {
        let mut names: Vec<_> = std::fs::read_dir(format!("{dir}/{sub}")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "fx")).collect();
        names.sort();
        let mut t = Tally::default();
        for p in &names {
            let name = format!("{sub}/{}", p.file_name().unwrap().to_string_lossy());
            let text = std::fs::read_to_string(p).unwrap();
            let mut one = Tally::default();
            verify_program(&mut s, &name, &text, &mut one);
            // A refusal the program does not say it expects: the harness's,
            // or the checker's own.
            if one.refused > 0 && !text.starts_with("; Rejected") && !text.starts_with("; Refused") {
                eprintln!("  refused, unexpectedly: {name}: {}", checked_in(&text, base_of(&name)).err().unwrap_or_default().lines().next().unwrap_or(""));
            }
            slow.push((one.verify_time, one.compile_time, one.check_time, name, one.words));
            t.words += one.words;
            t.verified += one.verified;
            t.discharged += one.discharged;
            t.open += one.open;
            t.assumed += one.assumed;
            t.refused += one.refused;
            t.uncompiled += one.uncompiled;
            t.check_time += one.check_time;
            t.compile_time += one.compile_time;
            t.verify_time += one.verify_time;
            for (why, n) in one.stopped {
                *t.stopped.entry(why).or_default() += n;
            }
            t.failed.extend(one.failed);
            t.open_examples.extend(one.open_examples.into_iter().take(1));
        }
        eprintln!(
            "{sub}: {} programs ({} refused, {} not compiled); {} words, {} verified, {} open, {} failed, {} stopped; check {:.2}s, compile {:.2}s, verify {:.2}s",
            names.len(),
            t.refused,
            t.uncompiled,
            t.words,
            t.verified,
            t.open,
            t.failed.len(),
            t.stopped.values().sum::<usize>(),
            t.check_time.as_secs_f64(),
            t.compile_time.as_secs_f64(),
            t.verify_time.as_secs_f64()
        );
        for (why, n) in &t.stopped {
            eprintln!("  stopped {n:5}: {why}");
        }
        for o in t.open_examples.iter().take(3) {
            eprintln!("  open: {o}");
        }
        for f in t.failed.iter().take(5) {
            eprintln!("  FAILED {f}");
        }
        all.words += t.words;
        all.verified += t.verified;
        all.check_time += t.check_time;
        all.compile_time += t.compile_time;
        all.verify_time += t.verify_time;
    }
    eprintln!("all: {} words, {} verified; check {:.2}s, compile {:.2}s, verify {:.2}s", all.words, all.verified, all.check_time.as_secs_f64(), all.compile_time.as_secs_f64(), all.verify_time.as_secs_f64());
    slow.sort_by(|a, b| b.0.cmp(&a.0));
    for (v, c, k, name, words) in slow.iter().take(15) {
        eprintln!("  slowest: {name}: verify {:.3}s ({words} words), compile {:.3}s, check {:.3}s", v.as_secs_f64(), c.as_secs_f64(), k.as_secs_f64());
    }
}

/// The words not yet verified, each a rule the certificate does not yet
/// carry what it needs for (`TODO.md` §117): none now (§345's verified,
/// 2026-12-13).
const KNOWN_GAPS: &[&str] = &[];

/// The words not to be verified, as what an `assert` in a `tempest` says
/// does not follow from what the program says elsewhere: `rd` has no
/// `ensures`, and `deposit!` no `requires` that the stash was its history's
/// sum before. A test finds them to hold (`specs/ghost-history.fx` is the
/// second, proved).
const ONLY_TESTED: &[&str] = &[
    // Of a type with no value, a frozen bloblet that holds one of itself
    // (`Verifier::no_value`).
    "recursive/frozenblob.fx `f`",
    "recursive/frozenblob.fx `g`",
    "tempest/helper.fx `program`",
    "tempest/history.fx `deposit!`",
];

// Every word verified, a test for each shard of the programs
// (`common::shard`), which nextest runs at once.
common::sharded!(every_test_programs_words_verified, words_verified_shard);

/// Every word of every test program, verified: each must verify. The
/// checker accepted these programs, so a VC that fails is the verifier's
/// mistake or the compiler's; one left open, or a word the verifier stops
/// in, a rule it lacks. What is assumed (the scheduler's procedures at
/// their forms' types) is said, not refused. The words of `KNOWN_GAPS`, and
/// only those, do not verify yet. Of shard `k` of the programs, and those
/// of `KNOWN_GAPS` that are of its programs.
fn words_verified_shard(k: usize) {
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let mut t = Tally::default();
    let programs = common::shard(programs(), k);
    for (name, text) in &programs {
        verify_program(&mut s, name, text, &mut t);
    }
    // A gap is its program's name, then its word's.
    let gaps: Vec<&str> = KNOWN_GAPS.iter().chain(ONLY_TESTED).copied().filter(|g| programs.iter().any(|(n, _)| g.split_once(" `").is_some_and(|(p, _)| p == n))).collect();
    t.unverified.sort();
    assert_eq!(t.unverified, gaps, "the words not verified are not the known gaps");
    let gap = |x: &String| gaps.iter().any(|g| x.starts_with(g));
    t.failed.retain(|f| !gap(f));
    t.open_examples.retain(|f| !gap(f));
    t.open -= t.open_gaps;
    t.stopped.retain(|why, _| !t.stopped_gaps.contains(why));
    eprintln!("{} words: {} verified, {} VCs discharged, {} open, {} assumed", t.words, t.verified, t.discharged, t.open, t.assumed);
    for (why, n) in &t.stopped {
        eprintln!("  stopped {n:5}: {why}");
    }
    for o in &t.open_examples {
        eprintln!("  open: {o}");
    }
    for f in t.failed.iter().take(if std::env::var_os("ALL").is_some() { usize::MAX } else { 30 }) {
        eprintln!("  FAILED {f}");
    }
    // Every word, every VC discharged: none failing, none left open, and
    // no word the verifier stops in for want of a rule.
    assert!(t.failed.is_empty(), "type VCs failed: {}", t.failed.len());
    assert!(t.open == 0, "VCs left open: {}", t.open);
    assert!(t.stopped.is_empty(), "words stopped in: {:?}", t.stopped);
    assert!(t.verified + gaps.len() == t.words && t.words > 5000 / common::SHARDS / 2, "{} of {} words verified", t.verified, t.words);
}

/// Programs that state propositions (`requires`, `ensures`; the note's
/// §8): each says on its first line whether its words verify. One marked
/// `; Verified` must, every VC discharged; one marked `; Unverified` must
/// leave a VC open (a proposition the prover cannot show, which is what a
/// false one is to it), and fail none of its types; one marked `; Refused`
/// the checker refuses (a specification not within another, or not well
/// formed).
#[test]
fn specifications_as_they_say() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/specs");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    let mut wrong = Vec::new();
    for p in names {
        let text = std::fs::read_to_string(&p).unwrap();
        let name = format!("specs/{}", p.file_name().unwrap().to_string_lossy());
        let mut t = Tally::default();
        t.open_examples.clear();
        verify_program(&mut s, &name, &text, &mut t);
        let said = text.lines().next().unwrap_or("");
        let ok = match said {
            "; Refused" => checked(&text).is_err(),
            "; Verified" => t.verified == t.words && t.words > 0,
            "; Unverified" => t.failed.is_empty() && t.stopped.is_empty() && t.open > 0,
            _ => false,
        };
        eprintln!("{name}: {} of {} words verified, {} VCs discharged, {} open", t.verified, t.words, t.discharged, t.open);
        for o in &t.open_examples {
            eprintln!("  open: {o}");
        }
        for f in &t.failed {
            eprintln!("  FAILED {f}");
        }
        for (why, n) in &t.stopped {
            eprintln!("  stopped {n}: {why}");
        }
        if !ok {
            wrong.push(name);
        }
    }
    assert!(wrong.is_empty(), "not as their first line says: {wrong:?}");
}

/// A path's types are its root's (`TODO.md` §307): in a program of two
/// modules made by one maker, each a global's, `m1` and `m2`, every read
/// of `m1`'s cell made a read of `m2`'s, one at a time, in a word that
/// verifies, is refused: `one`'s value then of `m2.a..t`, not `m1.a..t`,
/// and `q`, which keeps `m1.a`'s types, written with `m2.a`.
#[test]
fn a_path_read_from_another_root_is_refused() {
    use fixpt_heap::layout::cellular::{operands, routine, GLOBAL_NAME, PRIMITIVES, ROUTINES, WORD_CELL0};
    use fixpt_heap::ObjType;
    let name = "modules/path-two-roots.fx";
    let text = std::fs::read_to_string(modules_dir().join("path-two-roots.fx")).unwrap();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (mut c, tops) = checked_in(&text, base_of(name)).expect("checks");
    fixpt_fx26::syn::set_load_base(Some(base_of(name)));
    let (mut made, mut kept) = (0, Vec::new());
    s.scheme.scope(|sc| {
        sc.make(|m| {
            let (certs, unsettled) = certified(m.heap(), &mut c, &text, &tops).expect("compiles");
            assert!(unsettled.is_none(), "not settled: {unsettled:?}");
            // Each `global` cell: its word, its place, and the global's name.
            let mut reads = Vec::new();
            for raw in certs.words.keys() {
                let w = Value::from_raw(*raw);
                let heap = m.heap();
                let n = heap.bloblet_head(w).fields;
                let mut k = WORD_CELL0;
                while k <= n {
                    let cell = heap.bloblet_slot(w, k); // fields: the word's cells, walked by their operands
                    let r = cell.is_fixnum().then(|| cell.as_fixnum() as usize).filter(|r| *r < PRIMITIVES).map(|r| ROUTINES[r].0);
                    if r == Some("global") {
                        let g = heap.bloblet_slot(w, k + 1); // fields: its operand, the global
                        let named = heap.bloblet_slot(g, GLOBAL_NAME);
                        if heap.is_a(named, ObjType::Symbol) {
                            reads.push((w, k + 1, g, heap.symbol_name(named).to_string()));
                        }
                    }
                    k += 1 + r.map_or(0, operands);
                }
            }
            let _ = routine;
            let m2 = reads.iter().find(|(.., n)| n == "m2").map(|(_, _, g, _)| *g).expect("m2 read");
            for (w, at, g, n) in reads.iter().filter(|(.., n)| n == "m1") {
                assert!(verify(&mut c, m.heap(), &certs, *w).verified(), "{n}'s reader verifies");
                m.heap().set_bloblet_slot(*w, *at, m2); // fields: the read made of `m2`
                made += 1;
                if verify(&mut c, m.heap(), &certs, *w).verified() {
                    kept.push(format!("a read of `m1` at field {at} made `m2`'s"));
                }
                m.heap().set_bloblet_slot(*w, *at, *g); // fields: and back
            }
            Value::NULL
        });
    });
    assert!(made >= 2, "too few mutants: {made}");
    assert!(kept.is_empty(), "mutants verified:\n{}", kept.join("\n"));
}

/// Two modules of one type, made by one maker and included as a module's
/// members, `p` and `q` (the program's slots 1 and 2), bind one variable
/// for their abstract types: each read of either made the other's is
/// refused, a value of one given to the other's procedure. Neither the
/// module a global's type names nor a parameter's, each is opened apart
/// (`Verifier::unpack`, `TODO.md` §307); before, these were verified.
#[test]
fn a_module_read_for_another_of_its_type_is_refused() {
    let (made, kept) = slot_swaps("include-two-of-one-type.fx", "program", 1, 2);
    assert!(made >= 4, "too few mutants: {made}");
    assert!(kept.is_empty(), "mutants verified:\n{}", kept.join("\n"));
}

/// A closure over two modules of one type, `p` and `q` (the definition's
/// slots 0 and 1), whose word takes each for the module of the type a
/// value it is also given is of, `x` and `y` (`Verifier::free_claims`):
/// each read of either made the other's, the closure made over `q` for `p`
/// among them, is refused, `q` not shown to be `p`'s type's module. Before
/// (TAL's unpack points, `TODO.md` §308), a closure's free value was taken
/// for the module of a type its word's type binds alone, unshown.
#[test]
fn a_prompt_delimits_only_where_nothing_else_reaches_its_region() {
    // `own`'s prompt drops its transfers to @p, which the verifier must
    // see to verify `own` at all; `other`'s inner prompt reaches `v`, so
    // a latent effect without its `goto` must be refused, at `other` and
    // at the program that calls it (`Verifier::prompt_delimits`).
    let name = "run/prompt-delimits.fx";
    let text = include_str!("programs/run/prompt-delimits.fx");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let mut t = Tally::default();
    verify_program(&mut s, name, text, &mut t);
    assert!(t.unverified.is_empty() && t.failed.is_empty(), "{:?} {:?}", t.unverified, t.failed);
    let (made, kept, _, _) = weakened(&mut s, name, text);
    let gotos: Vec<&String> = kept.iter().filter(|k| k.contains("Goto(")).collect();
    assert!(made >= 3 && gotos.is_empty(), "{made} weakened; a `goto` left out and verified: {gotos:?}");
}

#[test]
fn a_closure_over_another_module_of_its_type_is_refused() {
    let (made, kept) = slot_swaps("closure-two-of-one-type.fx", "program", 0, 1);
    assert!(made >= 4, "too few mutants: {made}");
    assert!(kept.is_empty(), "mutants verified:\n{}", kept.join("\n"));
}

/// The mutants of `modules/FILE`'s word `word` each with one `slot` read
/// of slot `a` made of `b`, or the reverse, verified each: how many were
/// made, and those that verified.
fn slot_swaps(file: &str, word: &str, a: i64, b: i64) -> (usize, Vec<String>) {
    use fixpt_heap::layout::cellular::{operands, routine, PRIMITIVES, ROUTINES, WORD_CELL0, WORD_NAME};
    use fixpt_heap::ObjType;
    let name = format!("modules/{file}");
    let text = std::fs::read_to_string(modules_dir().join(file)).unwrap();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (mut c, tops) = checked_in(&text, base_of(&name)).expect("checks");
    fixpt_fx26::syn::set_load_base(Some(base_of(&name)));
    let (mut made, mut kept) = (0, Vec::new());
    s.scheme.scope(|sc| {
        sc.make(|m| {
            let (certs, unsettled) = certified(m.heap(), &mut c, &text, &tops).expect("compiles");
            assert!(unsettled.is_none(), "not settled: {unsettled:?}");
            let slot = Value::fixnum(routine("slot") as i64);
            for raw in certs.words.keys() {
                let w = Value::from_raw(*raw);
                let named = m.heap().bloblet_slot(w, WORD_NAME);
                if !m.heap().is_a(named, ObjType::Symbol) || m.heap().symbol_name(named) != word {
                    continue;
                }
                assert!(verify(&mut c, m.heap(), &certs, w).verified(), "the word verifies");
                let n = m.heap().bloblet_head(w).fields;
                let mut k = WORD_CELL0;
                while k <= n {
                    let cell = m.heap().bloblet_slot(w, k); // fields: the word's cells, walked by their operands
                    let r = cell.is_fixnum().then(|| cell.as_fixnum() as usize).filter(|r| *r < PRIMITIVES).map(|r| ROUTINES[r].0);
                    let at = if cell == slot { m.heap().bloblet_slot(w, k + 1) } else { Value::NULL }; // fields: a `slot`'s operand, its index
                    if at == Value::fixnum(a) || at == Value::fixnum(b) {
                        let other = Value::fixnum(a + b - at.as_fixnum());
                        m.heap().set_bloblet_slot(w, k + 1, other); // fields: that read made of the other slot
                        made += 1;
                        if verify(&mut c, m.heap(), &certs, w).verified() {
                            kept.push(format!("slot {} at cell {} made {}", at.as_fixnum(), k - WORD_CELL0, other.as_fixnum()));
                        }
                        m.heap().set_bloblet_slot(w, k + 1, at); // fields: and back
                    }
                    k += 1 + r.map_or(0, operands);
                }
            }
            Value::NULL
        });
    });
    (made, kept)
}

/// A word that verifies against its specification, its arithmetic
/// changed (an `int-add` made an `int-sub`, and the reverse), is refused:
/// what it ensures is not shown of what it now computes. (Correctness is
/// partial: a loop made endless still ensures what it would if it ended,
/// so the specifications here say exactly what is computed.)
#[test]
fn a_specified_word_changed_is_refused() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/specs");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (mut made, mut kept) = (0, Vec::new());
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    for p in names {
        let text = std::fs::read_to_string(&p).unwrap();
        let name = format!("specs/{}", p.file_name().unwrap().to_string_lossy());
        let (m, k) = mutants(&mut s, &name, &text, &[("int-add", "int-sub"), ("int-sub", "int-add")], true);
        made += m;
        kept.extend(k);
    }
    eprintln!("{made} mutants, {} not refused", kept.len());
    assert!(made >= 5, "too few mutants: {made}");
    assert!(kept.is_empty(), "mutants verified:\n{}", kept.join("\n"));
}
