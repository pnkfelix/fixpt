//! Both front ends' expanders (`macros.rs`, `macros.fx`) on each program in
//! `programs/macros`, and those importing a file's macros: what each checker finds of the program expanded, or
//! where and why each refuses it, the same. An expander's refusal is its
//! front end's (the FX-26 one's, its parse's), and an error is the same
//! with each use of a macro that made the text it is in (`same_error`).

use fixpt_engine::Backend;
use fixpt_fx26::compare;
use fixpt_fx26::session::Fx26Session;

#[test]
fn both_expanders_agree_on_macro_programs() {
    agree(&format!("{}/tests/programs/macros", env!("CARGO_MANIFEST_DIR")), "");
}

/// Procedural macros (`TODO.md` §228): both expanders run the transformers
/// alike, and decide their aliases alike, spelled alike: `%~K.N:x`, of the
/// form and its count of expansions, not of the session's (whose count the
/// two front ends, each in a session of its own here, did not share).
#[test]
fn both_expanders_agree_on_procedural_macros() {
    agree_seen(&format!("{}/tests/programs/procedural", env!("CARGO_MANIFEST_DIR")), "", |t| t.to_string(), |s| s.to_string());
}

/// The programs of `fixpt-cli`'s `import-with-syntax` tests, `main*.fx`
/// (the rest are the files they import).
#[test]
fn both_expanders_agree_on_a_files_macros() {
    agree(&format!("{}/../fixpt-cli/tests/programs/import-with-syntax", env!("CARGO_MANIFEST_DIR")), "main");
}

/// Each program in `programs/macros` with its macros' signatures left out,
/// to be inferred: both front ends infer the same, as each finds of the
/// program, or each refuses it, the same.
#[test]
fn both_expanders_infer_alike() {
    agree_as(&format!("{}/tests/programs/macros", env!("CARGO_MANIFEST_DIR")), "", unsigned);
}

/// Program `text` with each `(define-syntax name σ (syntax-rules …))`'s `σ`
/// left out.
fn unsigned(text: &str) -> String {
    let mut interner = fixpt_read::Interner::default();
    let Ok(forms) = fixpt_read::Reader::new(text, fixpt_read::FileId(1), fixpt_read::SyntaxProfile::FX26, &mut interner).read_all() else { return text.to_string() };
    let mut out = String::new();
    for f in forms {
        let f = match f.as_proper_list() {
            Some([h, n, _, rules]) if h.as_symbol().is_some_and(|h| interner.name(h) == "define-syntax") => fixpt_read::Syntax::list(f.span, vec![h.clone(), n.clone(), rules.clone()]),
            _ => f,
        };
        out.push_str(&fixpt_read::write_syntax(&f, &interner));
        out.push('\n');
    }
    out
}

/// Both front ends on each program in `dir` whose name starts with `prefix`.
fn agree(dir: &str, prefix: &str) {
    agree_as(dir, prefix, |t| t.to_string());
}

/// Both front ends on each program in `dir` whose name starts with
/// `prefix`, as `made` makes it.
fn agree_as(dir: &str, prefix: &str, made: fn(&str) -> String) {
    agree_seen(dir, prefix, made, |s| s.to_string());
}

/// [`agree_as`], what each found compared as `seen` shows it.
fn agree_seen(dir: &str, prefix: &str, made: fn(&str) -> String, seen: fn(&str) -> String) {
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.file_name().unwrap().to_string_lossy().starts_with(prefix)).collect();
    names.sort();
    let mut wrong = Vec::new();
    // One session for all: each program is read from the standard
    // environment's state, which says no macros are defined (`macros-at!`).
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    for path in names {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let text = made(&std::fs::read_to_string(&path).unwrap());
        s.checker.base_dir = path.parent().map(|d| d.to_path_buf());
        fixpt_fx26::syn::set_load_base(path.parent().map(|d| d.to_path_buf()));
        let rust = s.fresh(|mut c| compare::canonical_checked(compare::check_with_rust_checker(&mut c, &text)));
        let fx26 = match compare::both_checkers(&mut s, &text) {
            Ok((fx26, _)) => fx26,
            Err(e) => Err(e),
        };
        let shown = |xs: &Vec<String>| xs.iter().map(|x| seen(x)).collect::<Vec<_>>();
        let same = match (&fx26, &rust) {
            (Ok(a), Ok(b)) => shown(a) == shown(b),
            (Err(a), Err(b)) => compare::same_error(a, b),
            _ => false,
        };
        if !same {
            wrong.push(format!("{name}: FX-26 {fx26:?}, Rust {rust:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// One checker for macros, step 2a (`docs/research/macros-one-checker.md`):
/// both front ends say each `syntax-rules` clause's pattern variables as
/// FX-26 types over worlds alike, character for character (`macros/worlds.rs`,
/// `macros-worlds.fx`), on every program the tests above read: the same
/// reports, or, where a program is refused, the same of each macro both
/// reported (each front end may have checked more or fewer macros first).
#[test]
fn both_expanders_say_worlds_alike() {
    let dir = env!("CARGO_MANIFEST_DIR");
    let mut wrong = Vec::new();
    let mut said = 0;
    for (d, prefix) in [("tests/programs/macros", ""), ("tests/programs/procedural", ""), ("../fixpt-cli/tests/programs/import-with-syntax", "main")] {
        said += worlds_alike(&format!("{dir}/{d}"), prefix, &mut wrong);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(said > 100, "only {said} clauses reported");
}

/// [`both_expanders_say_worlds_alike`] in `dir`, programs whose names start
/// with `prefix`: where they differ, onto `wrong`. How many reports there were.
fn worlds_alike(dir: &str, prefix: &str, wrong: &mut Vec<String>) -> usize {
    use fixpt_runtime::syscall::worlds_collect;
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.file_name().unwrap().to_string_lossy().starts_with(prefix)).collect();
    names.sort();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let mut said = 0;
    for path in names {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let text = std::fs::read_to_string(&path).unwrap();
        s.checker.base_dir = path.parent().map(|d| d.to_path_buf());
        fixpt_fx26::syn::set_load_base(path.parent().map(|d| d.to_path_buf()));
        // Each front end's reports, each clause's once (the Rust expander
        // checks a clause twice).
        // The elaborated templates (step 2b, `elaborated: …`) are compared
        // once both front ends elaborate; the FX-26 one does not yet.
        let seen = |mut v: Vec<String>| {
            v.retain(|l| l.starts_with("worlds: "));
            v.sort();
            v.dedup();
            v
        };
        worlds_collect(true);
        let refused = s.fresh(|mut c| {
            let r = compare::check_with_rust_checker(&mut c, &text).is_err();
            compare::tell_front_end(&mut c, &text);
            r
        });
        let rust = seen(worlds_collect(true));
        let refused = refused | !matches!(s.check_with_own_checker(&text), Ok(Ok(_)));
        let fx26 = seen(worlds_collect(false));
        said += rust.len();
        // A report's macro, `worlds: `m`: …`.
        let macro_of = |x: &String| x.split('`').nth(1).unwrap_or("").to_string();
        let (rust, fx26) = if refused {
            let both = |a: &Vec<String>, b: &Vec<String>| a.iter().filter(|x| b.iter().any(|y| macro_of(x) == macro_of(y))).cloned().collect::<Vec<_>>();
            (both(&rust, &fx26), both(&fx26, &rust))
        } else {
            (rust, fx26)
        };
        if rust != fx26 {
            let only = |a: &Vec<String>, b: &Vec<String>| a.iter().filter(|x| !b.contains(x)).cloned().collect::<Vec<_>>();
            wrong.push(format!("{name}:\n  Rust only: {:?}\n  FX-26 only: {:?}", only(&rust, &fx26), only(&fx26, &rust)));
        }
    }
    said
}

/// One checker for macros, step 2b: both front ends say each kernel form's
/// signature, and each definition's, as its constructor's FX-26 type over
/// worlds alike (`Macros::kernel_worlds`, `macros-templates.fx`'s
/// `kernel-worlds`), and each member of each family their parts are of;
/// and every one translates.
#[test]
fn both_expanders_say_kernel_worlds_alike() {
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let rust = s.fresh(|mut c| compare::rust_kernel_worlds(&mut c));
    let fx26 = s.own_kernel_worlds().expect("runs");
    assert_eq!(rust, fx26);
    assert!(rust.iter().filter(|l| l.starts_with("kernel family")).count() > 25, "{rust:?}");
    assert!(rust.len() > 60, "{rust:?}");
    let not: Vec<_> = rust.iter().filter(|l| l.contains("not translated")).collect();
    assert!(not.is_empty(), "{not:?}");
}

/// One checker for macros, step 2b: both front ends write the library of
/// syntax's types and constructors alike (`worlds::library`,
/// `macros-templates.fx`'s `kernel-library`), every constructor; and it
/// checks, with both checkers.
#[test]
fn both_expanders_write_the_library_alike() {
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let rust = s.fresh(|mut c| compare::rust_kernel_library(&mut c));
    let fx26 = s.own_kernel_library().expect("runs");
    assert_eq!(rust, fx26);
    assert!(rust.1.is_empty(), "{:?}", rust.1);
    assert!(rust.0.matches("(define* ").count() > 60, "{}", rust.0);
    match compare::both_checkers(&mut s, &format!("{}{}", rust.0, fixpt_fx26::MACROS_LIBRARY_PRELUDE)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("the library does not check: {other:?}"),
    }
}
