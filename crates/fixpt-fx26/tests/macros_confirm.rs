//! `FIXPT_MACRO_CONFIRM` (`docs/research/macros-one-checker.md`, step 2f):
//! the one checker's assumption about a macro a template defines, that a
//! name an expansion wrote into the macro it defines is read where the
//! macro that wrote it is defined (`m-from-def`), confirmed by both
//! expanders as they resolve an expansion's aliases. Shown to fire on an
//! expander broken on purpose (`FIXPT_MACRO_TEST_REALIAS=1`, an alias in a
//! template aliased again), which reads a file's macro's `limit` as the
//! importer's: refused where it confirms, taken where it does not.
//! Each case is this test binary run again, its environment set, since a
//! process's environment is read where the expanders read their limits.

use fixpt_engine::Backend;
use fixpt_fx26::compare;
use fixpt_fx26::session::Fx26Session;
use std::process::Command;

const CHILD: &str = "FIXPT_TEST_CONFIRM_CHILD";

/// Where this binary is run again by [`each_expander_confirms`]: both
/// checkers on `main-defines-macro.fx`, what each said printed.
#[test]
fn confirm_child() {
    if std::env::var_os(CHILD).is_none() {
        return;
    }
    let path = std::path::PathBuf::from(format!("{}/../fixpt-cli/tests/programs/import-with-syntax/main-defines-macro.fx", env!("CARGO_MANIFEST_DIR")));
    let text = std::fs::read_to_string(&path).expect("reads");
    let mut s = Fx26Session::with_backend(Backend::Bytecode).expect("starts");
    s.checker.base_dir = path.parent().map(|d| d.to_path_buf());
    fixpt_fx26::syn::set_load_base(path.parent().map(|d| d.to_path_buf()));
    let said = |r: Result<(), String>| match r {
        Ok(()) => "ok".to_string(),
        Err(e) => format!("refused: {}", e.replace('\n', " ")),
    };
    let rust = s.fresh(|mut c| {
        let r = compare::check_with_rust_checker(&mut c, &text).map(|_| ()).map_err(|e| e.message.to_string());
        compare::tell_front_end(&mut c, &text);
        r
    });
    let fx26 = match s.check_with_own_checker(&text) {
        Ok(Ok(_)) => Ok(()),
        Ok(Err(e)) => Err(e.message.to_string()),
        Err(e) => Err(format!("{e:?}")),
    };
    println!("%RUST {}", said(rust));
    println!("%FX26 {}", said(fx26));
}

/// What each checker said of the program, this binary run again with
/// `env` set.
fn checked(env: &[(&str, &str)]) -> (String, String) {
    let mut c = Command::new(std::env::current_exe().expect("this test"));
    c.args(["confirm_child", "--exact", "--nocapture", "--test-threads", "1"]).env(CHILD, "1");
    for (k, v) in env {
        c.env(k, v);
    }
    let out = c.output().expect("runs");
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let line = |p: &str| text.lines().find_map(|l| l.split_once(p).map(|(_, x)| x)).unwrap_or("nothing said").to_string();
    (line("%RUST "), line("%FX26 "))
}

#[test]
fn each_expander_confirms() {
    let said = "would be read where that macro is defined, not where the macro that wrote it is: the definition-site assumption fails";
    let (rust, fx26) = checked(&[]);
    assert!(rust == "ok" && fx26 == "ok", "as it is: {rust} / {fx26}");
    let (rust, fx26) = checked(&[("FIXPT_MACRO_TEST_REALIAS", "1")]);
    assert!(rust.contains(said) && fx26.contains(said), "broken, confirmed: {rust} / {fx26}");
    let (rust, fx26) = checked(&[("FIXPT_MACRO_TEST_REALIAS", "1"), ("FIXPT_MACRO_CONFIRM", "0")]);
    assert!(rust == "ok" && fx26 == "ok", "broken, not confirmed: {rust} / {fx26}");
    let bad = "`FIXPT_MACRO_CONFIRM` is `yes`: it is 0 or 1";
    let (rust, fx26) = checked(&[("FIXPT_MACRO_CONFIRM", "yes")]);
    assert!(rust.contains(bad) && fx26.contains(bad), "a value that is none: {rust} / {fx26}");
}
