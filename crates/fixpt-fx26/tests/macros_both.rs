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
/// alike, and decide their aliases alike, spelled alike: `§~K.N:x`, of the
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
/// `macros-worlds.fx`), and each clause's template elaborated alike
/// (`macros/elaborate.rs`, `macros-elaborate.fx`), on every program the
/// tests above read: the same reports, or, where a program is refused, the
/// same of each macro both reported (each front end may have checked more
/// or fewer macros first).
#[test]
fn both_expanders_say_worlds_alike() {
    let dir = env!("CARGO_MANIFEST_DIR");
    let mut wrong = Vec::new();
    let mut said = 0;
    let mut elaborations = 0;
    for (d, prefix) in [("tests/programs/macros", ""), ("tests/programs/procedural", ""), ("../fixpt-cli/tests/programs/import-with-syntax", "main")] {
        said += worlds_alike(&format!("{dir}/{d}"), prefix, &mut wrong, &mut elaborations);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(said > 100, "only {said} clauses reported");
    assert!(elaborations > 150, "only {elaborations} clauses elaborated");
}

/// [`both_expanders_say_worlds_alike`] in `dir`, programs whose names start
/// with `prefix`: where they differ, onto `wrong`. How many reports there were.
fn worlds_alike(dir: &str, prefix: &str, wrong: &mut Vec<String>, elaborations: &mut usize) -> usize {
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
        let seen = |mut v: Vec<String>| {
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
        said += rust.iter().filter(|x| x.starts_with("worlds: ")).count();
        // A report's kind and macro, `worlds: `m`: …`, `elaborated: `m`: …`:
        // the FX-26 front end elaborates a macro's clauses once it is
        // defined, the Rust one as it checks each.
        let macro_of = |x: &String| format!("{}{}", x.split(':').next().unwrap_or(""), x.split('`').nth(1).unwrap_or(""));
        // Each elaboration the FX-26 front end says, the Rust one says too:
        // the FX-26 one says those of the macros whose templates' checks the
        // parser runs (top-level, defined), the Rust one each it checks (in
        // a `module`, made by an expansion, refused, each instance of a
        // file's).
        let elaborated = |x: &String| x.starts_with("elaborated: ");
        *elaborations += fx26.iter().filter(|x| elaborated(x)).count();
        // Of a program refused, of the macros both checked.
        let unsaid: Vec<&String> = fx26.iter().filter(|x| elaborated(x) && !rust.contains(x) && (!refused || rust.iter().any(|y| macro_of(x) == macro_of(y)))).collect();
        if !unsaid.is_empty() {
            wrong.push(format!("{name}: elaborated by the FX-26 front end alone: {unsaid:?}"));
        }
        let rust: Vec<String> = rust.into_iter().filter(|x| !elaborated(x)).collect();
        let fx26: Vec<String> = fx26.into_iter().filter(|x| !elaborated(x)).collect();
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
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{}{}", rust.0, fixpt_fx26::MACROS_LIBRARY_PRELUDE))) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("the library does not check: {other:?}"),
    }
}

/// Ellipses, step 2b (the user's "Okay", 2026-12-18): a pattern's list by
/// ellipsis one group, a value of the signature's family there, and a
/// template's `T ...` a loop over it, rank 2 in where along the group's
/// binders it is. Elaborated, it checks with both checkers beside the
/// library, and runs to what the transcriber makes. A template that places
/// each init after the binders before it (`let*` for a `let`) is refused,
/// as Herman's checker refuses it.
#[test]
fn an_ellipsis_elaborated_checks_and_runs() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, template: &str| -> String {
        let text = format!(
            "(define-syntax apply-let (macro (_ ((x @ bvar e @ expr) ...) body @ expr) expr (bind (x ...) in body))\n  (syntax-rules ((_ ((x e) ...) body) {template})))"
        );
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        said.into_iter().find_map(|x| x.strip_prefix("elaborated: `apply-let`: ").map(str::to_string)).expect("said")
    };
    let good = elaborated(&mut s, "((lambda (x ...) body) e ...)");
    assert!(good.contains("letrec"), "{good}");
    // The group's family, as the library names it.
    let at = good.find("(m-fam").expect("a family");
    let fam: String = good[at + 1..].chars().take_while(|c| *c != ' ').collect();
    let program = format!("{lib}{good}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{good}"),
    }
    let used = format!("{program}((proj down-m-code unit) ((proj m-clause unit bool) ((proj up-m-code bool) '(+ a b)) ((proj up-{fam} unit unit bool) '((a 1) (b 2)))))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&used)).expect("runs"), Ok("(§app (lambda (a b) (+ a b)) 1 2)".to_string()));
    let bad = elaborated(&mut s, "(let* ((x e) ...) body)");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{lib}{bad}"))) {
        Ok((Err(_), Err(_))) => {}
        other => panic!("not refused: {other:?}\n{bad}"),
    }
}

/// A template's own binder under an ellipsis, made new in each repetition
/// (`Elab::own_loop`): the loop rank 2 in the world where its repetition
/// is, each repetition's binder the world of the next, told what to make of
/// the list and where it ends; the references to the binders made, each
/// weakened past those after it, the body's `t ...`. Elaborated, `let`'s and
/// `let*`'s check with both checkers beside the library, and run to what the
/// transcriber makes, each binder its own name (a `gensym`'s, which prints
/// as `tt`, two not `eq?`); a reference to the binder
/// outside its repetitions is refused, as Herman refuses it.
#[test]
fn own_binders_under_an_ellipsis_elaborated_check_and_run() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, template: &str| -> String {
        let text = format!("(define-syntax listed (macro (_ expr ...) expr)\n  (syntax-rules ((_ e ...) {template})))");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        said.into_iter().find_map(|x| x.strip_prefix("elaborated: `listed`: ").map(str::to_string)).expect("said")
    };
    for form in ["let", "let*"] {
        let good = elaborated(&mut s, &format!("({form} ((t e) ...) (list t ...))"));
        assert!(good.contains("(proj m-fresh i0 "), "{good}");
        let program = format!("{lib}{good}");
        match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
            Ok((Ok(_), Ok(_))) => {}
            other => panic!("does not check: {other:?}\n{good}"),
        }
        // Its value, its binders apart; each run in a session of its own,
        // which defines the library's types once.
        let fam = first_family(&good);
        let made = format!("(define made datum ((proj down-m-code unit) ((proj m-clause unit) ((proj up-{fam} unit) '(1 2)))))");
        let used = format!("{program}{made}\n(if (eq? (car (car (car (cdr made)))) (car (car (cdr (car (cdr made)))))) 'same made)\n");
        let mut run = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(fixpt_fx26::heap_syn::own_texts(|| run.run_program(&used)).expect("runs"), Ok(format!("({form} ((tt 1) (tt 2)) (§app list tt tt))")), "{good}");
    }
    let bad = elaborated(&mut s, "(let ((t e) ...) t)");
    assert!(bad.starts_with("refused: `t` is bound in each repetition"), "{bad}");
}

/// `TODO.md` §364's step 2 (the user's "Do step 2", 2026-12-22): a part
/// under the template's own binder that is not code. A list by ellipsis
/// passed whole, or a family's part, is weakened by its family's map
/// (`m-famK-weaken`, written beside the clause and checked as it is); a
/// loop over a list of one world placed there is the list's parts
/// weakened; a use's binder whose start no signature says starts before
/// the own binders; a use's binders by ellipsis placed under one are a
/// loop told where the list ends, which, with no element, is where it
/// starts (`m-code-cast`). Each checks with both checkers beside the
/// library, and runs to what the transcriber makes.
#[test]
fn parts_under_an_own_binder_elaborated_check_and_run() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let cases = [
        ("whole", "(macro (_ expr expr ...) expr)", "((_ e r ...) (let ((t e)) (begin r ...)))", "-weaken", "((proj up-m-code unit) '1) ((proj up-m-fam4 unit) '(2 3))", "(let ((tt 1)) (begin 2 3))"),
        ("rest", "(macro (_ expr . (mu es (union () (expr . es)))) expr)", "((_ e . r) (let ((t e)) (begin . r)))", "-weaken", "((proj up-m-code unit) '1) ((proj up-m-fam4 unit) '(2 3))", "(let ((tt 1)) (begin 2 3))"),
        ("looped", "(macro (_ expr expr ...) expr)", "((_ e r ...) (let ((t e)) (list t r ...)))", "m-weaken", "((proj up-m-code unit) '1) ((proj up-m-fam4 unit) '(2 3))", "(let ((tt 1)) (§app list tt 2 3))"),
        ("defined", "(macro (_ bvar) defn)", "((_ n) (begin (define c 1) (define n c)))", "m-weaken-binder", "((proj up-m-binder unit unit) 'x)", "(begin (define tt 1) (define x tt))"),
    ];
    for (name, sig, clause, has, args, out) in cases {
        let text = format!("(define-syntax {name} {sig}\n  (syntax-rules {clause}))");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let good = said.into_iter().find_map(|x| x.strip_prefix(&format!("elaborated: `{name}`: ")).map(str::to_string)).expect("said");
        assert!(good.contains(has), "{name}: {good}");
        let program = format!("{lib}{good}");
        match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
            Ok((Ok(_), Ok(_))) => {}
            other => panic!("{name}: does not check: {other:?}\n{good}"),
        }
        let result = if name == "defined" { "m-form unit unit" } else { "m-code unit" };
        let ws = if name == "defined" { "unit unit" } else { "unit" };
        let args = if args.contains("m-fam4") { args.replace("m-fam4", &first_family(&good)) } else { args.to_string() };
        let used = format!("{program}(define made datum ((proj down-{result}) ((proj m-clause {ws}) {args})))\nmade\n");
        let mut run = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(fixpt_fx26::heap_syn::own_texts(|| run.run_program(&used)).expect("runs"), Ok(out.to_string()), "{name}: {good}");
    }
    // A use's binders by ellipsis under the template's own binder, with
    // elements and without.
    let text = "(define-syntax let-fields (macro (_ e @ expr ((x @ bvar k @ label) ...) body @ expr) expr (bind (x ...) in body))\n  (syntax-rules ((_ e ((x k) ...) body) (let ((p e)) (let ((x (extract p k)) ...) body)))))";
    worlds_collect(true);
    s.fresh(|mut c| {
        let _ = compare::check_with_rust_checker(&mut c, text);
    });
    let said = worlds_collect(true);
    let good = said.into_iter().find_map(|x| x.strip_prefix("elaborated: `let-fields`: ").map(str::to_string)).expect("said");
    assert!(good.contains("(proj m-code-cast ") && good.contains("(proj m-weaken-binder "), "{good}");
    let program = format!("{lib}{good}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("let-fields: does not check: {other:?}\n{good}"),
    }
    for (fields, out) in [("((u #:a) (v #:b))", "(let ((tt s)) (let ((u (extract tt #:a)) (v (extract tt #:b))) (+ u v)))"), ("()", "(let ((tt s)) (let () (+ u v)))")] {
        let used = format!("{program}(define made datum ((proj down-m-code unit) ((proj m-clause unit unit) ((proj up-m-code unit) 's) ((proj up-m-code unit) '(+ u v)) ((proj up-m-own0 unit unit unit) '{fields}))))\nmade\n");
        let mut run = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(fixpt_fx26::heap_syn::own_texts(|| run.run_program(&used)).expect("runs"), Ok(out.to_string()), "{good}");
    }
}

/// A template's own description and place binders (step 3): made fresh,
/// as a value's are, by `m-fresh`, bound by `m-own-dbinder` or
/// `m-own-pbinder`, named in a description by `m-own-dref` and a place in
/// an expression as a value is; a use's code placed under one weakened.
/// Each checks with both checkers and runs to what the transcriber makes;
/// one named past its scope is refused by both.
#[test]
fn own_description_binders_elaborated_check_and_run() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let cases = [
        ("ident", "(macro (_) expr)", "((_) (plambda ((a type)) (lambda ((x a)) x)))", "m-own-dbinder", "", "(plambda ((tt type)) (lambda ((tt tt)) tt))"),
        ("arena", "(macro (_ expr) expr)", "((_ e) (letrena r (car (the (listof int r) (rcons r e nil)))))", "m-own-pbinder", "((proj up-m-code unit) '7)", "(letrena tt (§app car (the (listof int tt) (§app rcons tt 7 nil))))"),
        ("cell", "(macro (_ bvar) defn)", "((_ n) (begin (define-type cell (ref int @heap)) (define n cell (new 3))))", "m-own-dref", "((proj up-m-binder unit unit) 'c)", "(begin (define-type tt (ref int @heap)) (define c tt (§app new 3)))"),
        ("escape", "(macro (_ expr) expr)", "((_ e) (begin (letregion r e) (the (listof int r) nil)))", "m-own-dref", "", ""),
    ];
    for (name, sig, clause, has, args, out) in cases {
        let text = format!("(define-syntax {name} {sig}\n  (syntax-rules {clause}))");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let good = said.into_iter().find_map(|x| x.strip_prefix(&format!("elaborated: `{name}`: ")).map(str::to_string)).expect("said");
        assert!(good.contains(has), "{name}: {good}");
        let program = format!("{lib}{good}");
        match (name, fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program))) {
            ("escape", Ok((Err(_), Err(_)))) => continue,
            ("escape", other) => panic!("escape: not refused by both: {other:?}\n{good}"),
            (_, Ok((Ok(_), Ok(_)))) => {}
            (_, other) => panic!("{name}: does not check: {other:?}\n{good}"),
        }
        let (result, ws) = if name == "cell" { ("m-form unit unit", "unit unit") } else { ("m-code unit", "unit") };
        let used = format!("{program}(define made datum ((proj down-{result}) ((proj m-clause {ws}) {args})))\nmade\n");
        let mut run = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(fixpt_fx26::heap_syn::own_texts(|| run.run_program(&used)).expect("runs"), Ok(out.to_string()), "{name}: {good}");
    }
}

/// Kernel parts the library lacked (step 4): a literal part a datum,
/// placed under `quote`; a family of data alone there, made its datum by
/// its map (`m-own0-datum`); a description binding the template's own
/// name around a part, by the form's constructor, the name made fresh; an alias of a kernel's form, the form's. Each checks
/// with both checkers and runs to what the transcriber makes; a literal
/// part placed as an expression is refused by both.
#[test]
fn kernel_parts_elaborated_check_and_run() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let cases = [
        ("lits", "", "(macro (_ symbol integer) expr)", "((_ s i) (list 's 'i))", "(subr pure (datum datum)", "'a '3", "m-code unit", "unit", "(§app list (quote a) (quote 3))"),
        ("pairs", "", "(macro (_ (oneof symbol (symbol . symbol))) expr)", "((_ p) 'p)", "(define* m-own0-datum", "((proj up-m-own0 unit) '(a . b))", "m-code unit", "unit", "(quote (a . b))"),
        ("ident", "", "(macro (_ desc) desc)", "((_ t) (poly ((a type)) (subr pure (a t) t)))", "(proj k-poly w0 f0)", "((proj up-m-desc unit) 'int)", "m-desc unit", "unit", "(poly ((tt type)) (subr pure (tt int) int))"),
        ("pick", "(define-syntax also-if if)\n", "(macro (_ expr expr) expr)", "((_ a b) (also-if a b 0))", "(proj k-if ", "((proj up-m-code unit) '#t) ((proj up-m-code unit) '1)", "m-code unit", "unit", "(if #t 1 0)"),
        ("one", "", "(macro (_ symbol) expr)", "((_ s) s)", "(subr pure (datum) (m-code w0))", "", "", "", ""),
    ];
    for (name, before, sig, clause, has, args, result, ws, out) in cases {
        let text = format!("{before}(define-syntax {name} {sig}\n  (syntax-rules {clause}))");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let good = said.into_iter().find_map(|x| x.strip_prefix(&format!("elaborated: `{name}`: ")).map(str::to_string)).expect("said");
        assert!(good.contains(has), "{name}: {good}");
        let program = format!("{lib}{good}");
        match (name, fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program))) {
            ("one", Ok((Err(_), Err(_)))) => continue,
            ("one", other) => panic!("one: not refused by both: {other:?}\n{good}"),
            (_, Ok((Ok(_), Ok(_)))) => {}
            (_, other) => panic!("{name}: does not check: {other:?}\n{good}"),
        }
        let used = format!("{program}(define made datum ((proj down-{result}) ((proj m-clause {ws}) {args})))\nmade\n");
        let mut run = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(fixpt_fx26::heap_syn::own_texts(|| run.run_program(&used)).expect("runs"), Ok(out.to_string()), "{name}: {good}");
    }
}

/// The first of the library's families clause `good`'s type names, by its
/// name (`m-famN`): the list a clause's ellipsis passes whole, whose
/// number is its place among the library's families.
fn first_family(good: &str) -> String {
    let at = good.find("(m-fam").expect("a family") + 1;
    good[at..].split([' ', ')']).next().expect("a name").to_string()
}

/// A description the template writes that binds a use's binder or names a
/// part a value (step 4): its parts placed by the scopes of the kernel's
/// `description-forms` (a `moduleof`'s `abs` over the items after it, a
/// `poly`'s binders over its body, a procedure type's named parameter over
/// the result and the clauses, a clause's proposition read as an
/// expression is, a `select`'s module a path, a `restrict`'s names as they
/// are). Elaborated, it checks with both checkers beside the
/// library, and runs to what the transcriber makes.
#[test]
fn description_forms_elaborated_check_and_run() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let dbinder = "((proj up-m-dbinder unit unit) 'b)";
    let binder = "((proj up-m-binder unit unit) 'b)";
    let module = "((proj up-m-ident unit) 'outer)";
    let desc = "((proj up-m-desc unit) 'sig)";
    let cases = [
        ("box", "(macro (_ dvar desc) desc)", "((_ n e) (moduleof (abs n type) (val #:get (subr pure (n) e))))", "(proj k-moduleof ", dbinder, "((proj up-m-desc unit) 'int)", "(moduleof (abs b type) (val #:get (subr pure (b) int)))"),
        ("ident", "(macro (_ dvar) desc)", "((_ d) (poly ((d type)) (subr pure (d) d)))", "(proj k-poly ", dbinder, "", "(poly ((b type)) (subr pure (b) b))"),
        ("pos", "(macro (_ bvar) desc)", "((_ x) (-> ((x : int)) int (requires (< 0 x))))", "(proj k--> ", binder, "", "(-> ((b : int)) int (requires (§app < 0 b)))"),
        ("path", "(macro (_ id) desc)", "((_ m) (select (with (with m mid) a) t))", "(proj k-select ", module, "", "(select (with (with outer mid) a) t)"),
        ("named", "(macro (_ id) desc)", "((_ m) (subr (read (globals m top)) () int))", "(proj m-free-ident ", module, "", "(subr (read (globals outer top)) () int)"),
        ("cut", "(macro (_ desc) desc)", "((_ s) (restrict s t inc))", "(proj k-restrict ", desc, "", "(restrict sig t inc)"),
    ];
    for (name, sig, clause, has, first, more, out) in cases {
        let text = format!("(define-syntax {name} {sig}\n  (syntax-rules {clause}))");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let good = said.into_iter().find_map(|x| x.strip_prefix(&format!("elaborated: `{name}`: ")).map(str::to_string)).expect("said");
        assert!(good.contains(has), "{name}: {good}");
        let program = format!("{lib}{good}");
        match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
            Ok((Ok(_), Ok(_))) => {}
            other => panic!("{name}: does not check: {other:?}\n{good}"),
        }
        let ws = if matches!(name, "path" | "named" | "cut") { "unit" } else { "unit unit" };
        let used = format!("{program}(define made datum ((proj down-m-desc unit) ((proj m-clause {ws}) {first} {more})))\nmade\n");
        let mut run = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
        assert_eq!(fixpt_fx26::heap_syn::own_texts(|| run.run_program(&used)).expect("runs"), Ok(out.to_string()), "{name}: {good}");
    }
}

/// A macro's own families (step 2b): a family the kernel has not, keyed by
/// its graph, is written after the library, its constructors, cast and
/// eliminator, and a coercion to each family that includes it. `fun`'s
/// formals, typed ones only, are fewer shapes than the kernel's `lambda`
/// takes: passed to it through `m-own0-as-…`. Elaborated, it checks with
/// both checkers beside the library, and runs to what the transcriber makes.
#[test]
fn a_macros_own_family_elaborated_checks_and_runs() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let text = std::fs::read_to_string(format!("{}/tests/programs/macros/fun.fx", env!("CARGO_MANIFEST_DIR"))).expect("reads");
    worlds_collect(true);
    s.fresh(|mut c| {
        let _ = compare::check_with_rust_checker(&mut c, &text);
    });
    let said = worlds_collect(true);
    let good = said.into_iter().find_map(|x| x.strip_prefix("elaborated: `fun`: ").map(str::to_string)).expect("said");
    assert!(good.contains("(define-generative (m-own0 ") && good.contains("((proj m-own0-as-m-fam"), "{good}");
    let program = format!("{lib}{good}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{good}"),
    }
    let used = format!("{program}((proj down-m-code unit) ((proj m-clause unit bool) ((proj up-m-own0 unit unit bool) '((a int) (b int))) ((proj up-m-code bool) '(* a b))))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&used)).expect("runs"), Ok("(lambda ((a int) (b int)) (* a b))".to_string()));
}

/// A template's use of a macro, here its own recursive use (step 2b): the
/// used macro's signature translated as a kernel form's is, its constructor
/// `u-my-let*`; its family of clauses the kernel's `let*`'s, keyed by its
/// graph. Elaborated, it checks with both checkers beside the library, and
/// runs to what the transcriber makes. A template that places the clause's
/// expression under the clauses after it is refused, as Herman refuses it.
#[test]
fn a_macro_use_elaborated_checks_and_runs() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, template: &str| -> String {
        let clauses = "(union (end ()) (clause ((x @ bvar e @ expr) rest @ . clauses) (bind x in rest) (export* x rest)))";
        let sig = format!("(letrec-shape ((clauses {clauses})) (_ cs @ clauses body @ expr))");
        let text = format!(
            "(define-syntax my-let*\n  (macro {sig} expr (bind cs in body))\n  (syntax-rules ((_ ((x e) . rest) body) {template})))"
        );
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        said.into_iter().find_map(|x| x.strip_prefix("elaborated: `my-let*`: ").map(str::to_string)).expect("said")
    };
    let good = elaborated(&mut s, "(let ((x e)) (my-let* rest body))");
    assert!(good.contains("(define* u-my-let* "), "{good}");
    // The clauses' family, as the library names it: the clause's third part's.
    let clause = &good[good.find("(define* m-clause").expect("a clause")..];
    let at = clause.find("(m-fam").expect("a family");
    let fam: String = clause[at + 1..].chars().take_while(|c| *c != ' ').collect();
    let program = format!("{lib}{good}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{good}"),
    }
    let used = format!("{program}((proj down-m-code unit) ((proj m-clause unit bool int) ((proj up-m-binder unit bool) 'a) ((proj up-m-code unit) '1) ((proj up-{fam} bool bool int) '((b (+ a 1)))) ((proj up-m-code int) '(+ a b))))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&used)).expect("runs"), Ok("(let ((a 1)) (my-let* ((b (+ a 1))) (+ a b)))".to_string()));
    let bad = elaborated(&mut s, "(let ((x e)) (my-let* rest e))");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{lib}{bad}"))) {
        Ok((Err(_), Err(_))) => {}
        other => panic!("not refused: {other:?}\n{bad}"),
    }
}


/// A template's `(with module name)` (step 3, `template-forms`): the name a
/// label, in no scope of the template's, the module code. `less-of`'s
/// checks with both checkers and runs to what the transcriber makes (its
/// application `§app`); an expression part where the name is, refused.
#[test]
fn a_template_with_elaborated_checks_and_runs() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, template: &str| -> String {
        let text = format!("(define-syntax less-of\n  (macro (_ id expr expr) expr)\n  (syntax-rules ((_ m x y) {template})))");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        said.into_iter().find_map(|x| x.strip_prefix("elaborated: `less-of`: ").map(str::to_string)).expect("said")
    };
    let good = elaborated(&mut s, "((with m less) x y)");
    assert!(good.contains("(proj k-with w0)"), "{good}");
    let program = format!("{lib}{good}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{good}"),
    }
    let used = format!("{program}((proj down-m-code unit) ((proj m-clause unit) ((proj up-m-ident unit) 'o) ((proj up-m-code unit) '1) ((proj up-m-code unit) '2)))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&used)).expect("runs"), Ok("(§app (with o less) 1 2)".to_string()));
    let bad = elaborated(&mut s, "((with m y) x)");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{lib}{bad}"))) {
        Ok((Err(_), Err(_))) => {}
        other => panic!("not refused: {other:?}\n{bad}"),
    }
}

/// A macro a template defines with no signature written (item 4's list,
/// 6): its signature inferred from its clauses, as a top-level macro's is,
/// a use's part in them an opaque part (`Macros::inner_inferred`). Its
/// clause, a witness beside the template's, checks with both checkers; a
/// use's part placed in its transformer is placed where it may be placed
/// more than once, refused unless its signature says `many`, as Herman
/// refuses it.
#[test]
fn an_inner_macros_inferred_signature_elaborated_checks() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, file: &str, m: &str| -> String {
        let text = std::fs::read_to_string(format!("{}/tests/programs/macros/{file}", env!("CARGO_MANIFEST_DIR"))).expect("reads");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let at = format!("elaborated: `{m}`: ");
        said.into_iter().find_map(|x| x.strip_prefix(at.as_str()).map(str::to_string)).expect("said")
    };
    let good = elaborated(&mut s, "defn-defines-macro.fx", "def-adder");
    assert!(good.contains("(define* m-clause-0-0 (poly ((o0 type) (w0 type)) (subr pure ((m-code o0) (m-code w0)) (m-code w0)))"), "{good}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{lib}{good}"))) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{good}"),
    }
    let once = elaborated(&mut s, "defn-defines-macro-once.fx", "def-adder");
    assert!(once.starts_with("refused: `k` is placed where it may be placed more than once"), "{once}");
}

/// A name with `/`s and digits of its own (`pick/1`) is a macro's, not a
/// choice's member's: the library keeps a member's place apart from its
/// name (`worlds::Place`), its constructors `u0-pick` and `u1-pick` beside
/// `u-pick/1`; and an own binder bound again is renamed to a parameter no
/// other has (`x/f2/f2`, where `x/f2` is a binder's own name). A name the
/// user writes is the user's alone in the witness, `§:` before it, as the
/// writer writes it (`§|:a b|`): a part named `m-ref`, an own binder named
/// `%g`, a part named `%g0` beside a group (`§g0`, no longer kept apart by
/// a `_`: the group's is the front end's own). Each witness
/// checks with both checkers.
#[test]
fn names_with_slashes_are_names() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, file: &str, m: &str| -> String {
        let text = std::fs::read_to_string(format!("{}/tests/programs/macros/{file}", env!("CARGO_MANIFEST_DIR"))).expect("reads");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let at = format!("elaborated: `{m}`: ");
        said.into_iter().find_map(|x| x.strip_prefix(at.as_str()).map(str::to_string)).expect("said")
    };
    for (file, m, wanted) in [("names-with-slashes.fx", "all-three", &["(proj u0-pick ", "(proj u1-pick ", "(proj u-pick/1 "][..]), ("own-binder-renamed.fx", "nest", &["(lambda ((§:x/f2/f2 ", "§:x/f2/f2 ((proj m-ref f0 f1) ((proj m-own-binder f0 f1) §:x/f2))"][..]), ("names-user-apart.fx", "twice", &["(lambda (§:m-ref) "][..]), ("names-user-apart.fx", "twice-own", &["§:q0", "(§:%g ", "(§:m-ref "][..]), ("names-user-apart.fx", "plus-all", &["§:%g0 §g0)"][..]), ("names-user-apart.fx", "spaced", &["§|:a b|"][..])] {
        let w = elaborated(&mut s, file, m);
        for x in wanted {
            assert!(w.contains(x), "{file}: no `{x}`:\n{w}");
        }
        match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{lib}{w}"))) {
            Ok((Ok(_), Ok(_))) => {}
            other => panic!("{file}: does not check: {other:?}\n{w}"),
        }
    }
}

/// A description written with parts (step 2e): a list of descriptions,
/// the library's family of them made one (`m-famK-desc`), a `t ...` a loop
/// over the group. `as-tuple`'s `(tupleof t ...)` checks with both
/// checkers and runs to what the transcriber makes. `define-data` places
/// its fields' descriptions under the use's own binder of a type, as
/// Herman places a description part whatever its scope: its `sumof` by
/// that form's constructor, of a world of its own, moved (`m-desc-moved`).
#[test]
fn a_description_with_parts_elaborated_checks_and_runs() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, file: &str, m: &str| -> String {
        let text = std::fs::read_to_string(format!("{}/tests/programs/macros/{file}", env!("CARGO_MANIFEST_DIR"))).expect("reads");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let at = format!("elaborated: `{m}`: ");
        said.into_iter().find_map(|x| x.strip_prefix(at.as_str()).map(str::to_string)).expect("said")
    };
    let tuple = elaborated(&mut s, "ellipsis-type.fx", "as-tuple");
    let clause = &tuple[tuple.find("(define* m-clause").expect("a clause")..];
    let at = clause.find("(m-fam").expect("a family");
    let fam: String = clause[at + 1..].chars().take_while(|c| *c != ' ').collect();
    assert!(tuple.contains(&format!("(proj {fam}-desc w0)")), "{tuple}");
    let program = format!("{lib}{tuple}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{tuple}"),
    }
    let used = format!("{program}((proj down-m-code unit) ((proj m-clause unit) ((proj up-m-code unit) '(tuple 1 #t)) ((proj up-{fam} unit) '(int bool))))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&used)).expect("runs"), Ok("(the (tupleof int bool) (tuple 1 #t))".to_string()));
    let data = elaborated(&mut s, "define-data.fx", "define-data");
    assert!(data.contains("(proj m-desc-moved w0 w1)") && data.contains("((proj k-sumof w0)"), "{data}");
    let program = format!("{lib}{data}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{data}"),
    }
    // A session of its own: the library's generatives are defined anew.
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let used = format!("{program}((proj down-m-form unit bool) ((proj m-clause unit bool) ((proj up-m-dbinder unit bool) 'shape) ((proj up-m-own0 unit) '((#:circle int) (#:none)))))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&used)).expect("runs"), Ok("(define-type shape (sumof (#:circle (payload int)) (#:none (payload))))".to_string()));
}

/// A macro a template defines (step 2f): the `define-syntax` the expansion
/// writes (`m-mac0-define`, its name a binder of a macro of the signature
/// said, step 2g; its transformer `m-rules`, the use's part in
/// it code of the world where it is defined), and beside it each clause of
/// the defined macro a witness of the type its signature gives that clause,
/// the names from outside it its parameters (`m-from-def`): checked once,
/// for every use. Both check with both checkers beside the library, and run
/// to what the transcribers make.
#[test]
fn a_macro_a_template_defines_elaborated_checks_and_runs() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let text = std::fs::read_to_string(format!("{}/tests/programs/macros/defn-defines-macro-said.fx", env!("CARGO_MANIFEST_DIR"))).expect("reads");
    worlds_collect(true);
    s.fresh(|mut c| {
        let _ = compare::check_with_rust_checker(&mut c, &text);
    });
    let said = worlds_collect(true);
    let good = said.into_iter().find_map(|x| x.strip_prefix("elaborated: `def-adder`: ").map(str::to_string)).expect("said");
    assert!(good.contains("(define* m-clause-0-0 ") && good.contains("((proj m-from-def o0 w0) §:k)") && good.contains("(proj m-mac0-define w0 w1)"), "{good}");
    let program = format!("{lib}{good}");
    match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &program)) {
        Ok((Ok(_), Ok(_))) => {}
        other => panic!("does not check: {other:?}\n{good}"),
    }
    let defined = format!("{program}((proj down-m-form unit bool) ((proj m-clause unit bool) ((proj up-m-mac0 unit bool) 'add5) ((proj up-m-code unit) '5)))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&defined)).expect("runs"), Ok("(define-syntax add5 (syntax-rules ((_ e) (+ e 5))))".to_string()));
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let used = format!("{program}((proj down-m-code unit) ((proj m-clause-0-0 unit unit) ((proj up-m-code unit) '5) ((proj up-m-code unit) '10)))\n");
    assert_eq!(fixpt_fx26::heap_syn::own_texts(|| s.run_program(&used)).expect("runs"), Ok("(§app + 10 5)".to_string()));
}

/// Uses of macros a use defines (step 2g): a binder of a macro of a
/// signature its sort (`m-macI`), a use of it its constructor, its head a
/// reference (`m-mrefI`); a use's binder placed past the template's own
/// binders (`m-weaken-binder`); an own binder bound again, shadowing, a
/// parameter of its own (`inc/f1`), and one referred to past a use's binder
/// by evidence of its scope (`m-in`, `m-own-ref`, `m-own-mac0-ref`). Each
/// checks with both checkers beside the library.
#[test]
fn uses_of_macros_a_use_defines_elaborated_check() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let elaborated = |s: &mut Fx26Session, file: &str, m: &str| -> String {
        let text = std::fs::read_to_string(format!("{}/tests/programs/macros/{file}", env!("CARGO_MANIFEST_DIR"))).expect("reads");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let at = format!("elaborated: `{m}`: ");
        said.into_iter().find_map(|x| x.strip_prefix(at.as_str()).map(str::to_string)).expect("said")
    };
    let cases = [
        ("defn-heads-definer.fx", "via", &["(proj m-mac0-use ", "(proj m-own-mac0-ref ", "(proj m-weaken-binder "][..]),
        ("defn-heads-rounds.fx", "twisted", &["(proj m-own-mac0-ref ", "(proj m-weaken-binder "][..]),
        ("defn-heads-shadowed.fx", "pair-of", &["inc/f1", "(proj m-own-mac0-ref ", "(proj m-in-binder ", "(proj m-weaken-binder "][..]),
        ("defn-own-past-use.fx", "four-and-seven", &["(proj m-own-ref ", "(proj m-in-binder ", "(proj m-weaken-binder "][..]),
    ];
    for (file, m, wanted) in cases {
        let text = elaborated(&mut s, file, m);
        for w in wanted {
            assert!(text.contains(w), "`{m}` has no `{w}`:\n{text}");
        }
        match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{lib}{text}"))) {
            Ok((Ok(_), Ok(_))) => {}
            other => panic!("`{m}` does not check: {other:?}\n{text}"),
        }
    }
}

/// A place's binder a sort of its own, `pbinder` (a review's finding,
/// 2026-12-20): a use's place referred to as a value and in a description,
/// and a use's description binder in a description, elaborated, and checked.
#[test]
fn references_to_places_and_description_binders_elaborated_check() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let lib = s.fresh(|mut c| compare::rust_kernel_library(&mut c)).0 + fixpt_fx26::MACROS_LIBRARY_PRELUDE;
    let text = std::fs::read_to_string(format!("{}/tests/programs/macros/desc-place-refs.fx", env!("CARGO_MANIFEST_DIR"))).expect("reads");
    worlds_collect(true);
    s.fresh(|mut c| {
        let _ = compare::check_with_rust_checker(&mut c, &text);
    });
    let said = worlds_collect(true);
    for (m, wanted) in [("with-list", &["(m-pbinder w0 w1)", "(proj m-pref ", "(proj m-pdref "][..]), ("with-region", &["(m-dbinder w0 w1)", "(proj m-dref "][..])] {
        let at = format!("elaborated: `{m}`: ");
        let text = said.iter().find_map(|x| x.strip_prefix(at.as_str()).map(str::to_string)).expect("said");
        for w in wanted {
            assert!(text.contains(w), "`{m}` has no `{w}`:\n{text}");
        }
        match fixpt_fx26::heap_syn::own_texts(|| compare::both_checkers(&mut s, &format!("{lib}{text}"))) {
            Ok((Ok(_), Ok(_))) => {}
            other => panic!("`{m}` does not check: {other:?}\n{text}"),
        }
    }
}

/// What Herman's checker alone refused, the elaborator refuses too, before
/// the flip (the review of the 17, 2026-12-20): a pattern variable placed
/// more often than its signature lets it be (`many`, problem 4), and a
/// template's label not written as a keyword. Each `refused: ` and why.
#[test]
fn the_elaborator_refuses_counts_and_bare_labels() {
    use fixpt_runtime::syscall::worlds_collect;
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let cases = [
        ("twice.fx", "double", "`e` is placed twice"),
        ("ellipsis-affine.fx", "bad", "`e` is placed under more ellipses than the pattern has it"),
        ("many-chain-refused.fx", "once-they-say", "`e` is placed where it may be placed more than once (a `many` part)"),
        ("bare-label.fx", "ok-of", "a tag or label in a template is a keyword: `#:ok`, not `ok`"),
        ("desc-moduleof.fx", "bad", "a template's `val` writes its label as a keyword"),
        ("desc-moduleof-bare-abs.fx", "bad", "a template's `abs` or `desc` writes its label as a keyword"),
    ];
    for (file, m, why) in cases {
        let text = std::fs::read_to_string(format!("{}/tests/programs/macros/{file}", env!("CARGO_MANIFEST_DIR"))).expect("reads");
        worlds_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
        });
        let said = worlds_collect(true);
        let at = format!("elaborated: `{m}`: ");
        let got = said.iter().find_map(|x| x.strip_prefix(at.as_str()).map(str::to_string)).expect("said");
        assert!(got.starts_with("refused: ") && got.contains(why), "`{m}` in {file}: {got}");
    }
}

/// One checker for macros, step 3: shadow mode (`macros/shadow.rs`; the
/// user's "Turn on shadow mode", 2026-12-20). Over every program in
/// `programs/macros`, both front ends judge each macro alike, the one
/// checker beside Herman's, and the only macros the two checkers judge
/// differently are those decided: `with2`, the relaxation of 2026-12-18.
/// In two halves, the programs in turn, so that neither is the suite's
/// longest test.
#[test]
fn shadow_mode_says_only_what_is_decided() {
    shadow_alike(0);
}

/// What shadow mode says, decided: each program's verdicts.
const SHADOW_DECIDED: &[(&str, &str)] = &[
    ("bind-rib-not-nested.fx", "shadow: `with2`: Herman's checker refuses it, and the one checker accepts it"),
    // The module a top level's: Herman's walk, the expander's resolver,
    // cannot resolve it yet, and refuses it so at the flip too.
    ("with-value-free.fx", "shadow: `less?`: Herman's checker refuses it, and the one checker accepts it"),
];

/// [`shadow_mode_says_only_what_is_decided`], its other half.
#[test]
fn shadow_mode_says_only_what_is_decided_too() {
    shadow_alike(1);
}

/// Shadow mode over the programs in `programs/macros` whose place in order
/// is `half` modulo 2: both front ends alike, and what they say decided
/// (`SHADOW_DECIDED`).
fn shadow_alike(half: usize) {
    use fixpt_runtime::syscall::shadow_collect;
    let dir = format!("{}/tests/programs/macros", env!("CARGO_MANIFEST_DIR"));
    let mut names: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    let (mut wrong, mut said) = (Vec::new(), Vec::new());
    // Each verdict once: the Rust checker checks a definition twice here.
    let once = |mut v: Vec<String>| {
        v.dedup();
        v
    };
    for path in names.into_iter().skip(half).step_by(2) {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let text = std::fs::read_to_string(&path).unwrap();
        s.checker.base_dir = path.parent().map(|d| d.to_path_buf());
        fixpt_fx26::syn::set_load_base(path.parent().map(|d| d.to_path_buf()));
        shadow_collect(true);
        s.fresh(|mut c| {
            let _ = compare::check_with_rust_checker(&mut c, &text);
            compare::tell_front_end(&mut c, &text);
        });
        let rust = once(shadow_collect(true));
        let _ = s.check_with_own_checker(&text);
        let fx26 = once(shadow_collect(false));
        if rust != fx26 {
            wrong.push(format!("{name}: Rust {rust:?}, FX-26 {fx26:?}"));
        }
        let wanted: Vec<String> = SHADOW_DECIDED.iter().filter(|(p, _)| *p == name).map(|(_, l)| l.to_string()).collect();
        if rust != wanted {
            said.push(format!("{name}: {rust:?}, decided {wanted:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(said.is_empty(), "{}", said.join("\n"));
}
