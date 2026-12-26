//! `fixpt run`'s loads: a path in a program file is from that file's
//! directory, as `fixpt eval`'s and `,load`'s are, whatever directory it
//! is run from (Heist's problem E).

use std::process::Command;

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");

#[test]
fn a_load_is_from_the_program_files_directory() {
    let dir = std::env::temp_dir().join(format!("fixpt-run-loads-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(dir.join("sub/answer.fx"), "(define answer int 42)\n").unwrap();
    std::fs::write(dir.join("sub/main.fx"), "(define m (load-module \"answer.fx\"))\n(define main (lambda () (with m answer)))\n").unwrap();
    // Run from the directory above, so that the current directory has no
    // `answer.fx`.
    let out = Command::new(FIXPT).current_dir(&dir).args(["run", "sub/main.fx"]).output().expect("fixpt runs");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(42), "{}", String::from_utf8_lossy(&out.stderr));
}

/// `fixpt check` of `main`, beside `files`, in a directory of its own named
/// for `name`: its output and errors, and whether it succeeded.
fn checked(name: &str, files: &[(&str, &str)], main: &str) -> (bool, String) {
    let dir = std::env::temp_dir().join(format!("fixpt-run-loads-{name}-{}", std::process::id()));
    for (path, text) in files {
        let at = dir.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    }
    std::fs::write(dir.join("main.fx"), main).unwrap();
    let out = Command::new(FIXPT).current_dir(&dir).args(["check", "main.fx"]).stdin(std::process::Stdio::null()).output().expect("fixpt runs");
    let _ = std::fs::remove_dir_all(&dir);
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

const ABSTRACTS: &str = "(define-generative t {} #:seal up #:unseal down)\n(define make (subr pure ({}) t) (lambda (n) (up n)))\n";

/// A load's abstract type written as it is shown, `x.fx..t`, names the
/// type of the load of the one file of that name; where loads of two
/// files of the name (`a/x.fx`, `b/x.fx`) both have a `t`, it is refused
/// alike by both checkers (`TODO.md` §366). Before, the Rust checker took
/// one load's (the first its `HashSet` gave) and the FX-26 one the last's,
/// and each refused what the other accepted.
#[test]
fn a_load_type_named_by_two_files_basename_is_refused_alike() {
    let (a, b) = (ABSTRACTS.replace("{}", "int"), ABSTRACTS.replace("{}", "string"));
    let files = [("a/abstracts.fx", a.as_str()), ("b/abstracts.fx", b.as_str())];
    let main = "(define a (load-module \"a/abstracts.fx\"))\n(define b (load-module \"b/abstracts.fx\"))\n(define v abstracts.fx..t ((with b make) \"s\"))\n";
    let (_, out) = checked("twice", &files, main);
    assert!(out.contains("`abstracts.fx..t` is a type of loads of more than one file of that name") && out.contains("both checkers agree"), "{out}");
}

/// A load of a file of a name shorter than `§shared:` in a directory, and
/// then a type name with `..`: the FX-26 checker took the file's shown name
/// apart past its end (`TODO.md` §366), and its front end failed.
#[test]
fn a_load_type_of_a_short_name_in_a_directory_is_read() {
    let a = ABSTRACTS.replace("{}", "int");
    let load = "(define a (load-module \"a/x.fx\"))\n";
    let (ok, out) = checked("short", &[("a/x.fx", a.as_str())], &format!("{load}(define v x.fx..t ((with a make) 1))\n"));
    assert!(ok && out.contains("define v : x.fx..t") && out.contains("both checkers agree"), "{out}");
    let (ok, out) = checked("short-none", &[("a/x.fx", a.as_str())], &format!("{load}(define w no..such 1)\n"));
    assert!(!ok && out.contains("`no..such` is not a type") && out.contains("both checkers agree"), "{out}");
}
