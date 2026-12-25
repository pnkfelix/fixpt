//! Heap dumps (`TODO.md` §189): a program loaded and its heap dumped,
//! by `fixpt dump IMAGE FILE…` or by the program itself (`dump-heap!`), and
//! resumed, by `fixpt resume IMAGE [FILE…] -- ARG…`, where the load is not
//! done again: what it left in the heap is there, and more of the program
//! may be checked and run after it. A dump outlives its sources, an
//! application; one made to check them (`--check-sources`) is refused once
//! one of its files has changed (one given, or one they load), as is a file
//! that is no dump. The REPL dumps its session (`,dump IMAGE [START]`).

mod scratch;

use scratch::Scratch;
use std::path::Path;
use std::process::Command;

const FIXPT: &str = env!("CARGO_BIN_EXE_fixpt");
const PROGRAMS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/dump");

/// A directory of this test's own, with `tests/programs/dump`'s files in
/// it; removed if the test passes.
fn scratch(name: &str) -> Scratch {
    let dir = Scratch::new(&format!("dumps-{name}"));
    for e in std::fs::read_dir(PROGRAMS).expect("the programs").flatten() {
        std::fs::copy(e.path(), dir.join(e.file_name())).expect("copied");
    }
    dir
}

/// `fixpt ARGS…` in `dir`: its exit status, its output and its errors.
fn fixpt(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(FIXPT).args(args).current_dir(dir).output().expect("fixpt runs");
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn a_dumped_program_resumes_as_its_load_left_it() {
    let dir = scratch("resume");
    let (code, _, err) = fixpt(&dir, &["dump", "counter.img", "counter.fx"]);
    assert_eq!(code, Some(0), "{err}");
    // Each run from the dump starts where the load ended: two bumps.
    for _ in 0..2 {
        let (code, out, err) = fixpt(&dir, &["resume", "counter.img", "--", "a", "b"]);
        assert_eq!((code, out.as_str()), (Some(7), "count 3, args 2\n"), "{err}");
    }
}

/// Where the compiler written in FX-26 makes each procedure's code too, its
/// front end native, read back from its cache (`TODO.md` §252).
#[test]
fn a_dump_resumes_where_fx26_compiles_natively() {
    let dir = scratch("fxjit");
    let m = ["--machine", "fx-regs-fxjit-nativecc"];
    let (code, _, err) = fixpt(&dir, &[&m[..], &["dump", "counter.img", "counter.fx"]].concat());
    assert_eq!(code, Some(0), "{err}");
    let (code, out, err) = fixpt(&dir, &[&m[..], &["resume", "counter.img", "--", "a", "b"]].concat());
    assert_eq!((code, out.as_str()), (Some(7), "count 3, args 2\n"), "{err}");
}

/// What the load left, written or looked up after a resume, as before the
/// dump (Heist's `fixpt-mapping-in-dump.md`): no write faults in the half
/// of the image mapped read-only, and a mapping by identity hashes again.
#[test]
fn what_a_dump_keeps_is_written_and_found_after_a_resume() {
    let dir = scratch("kept");
    for p in ["written-after", "found-after"] {
        let (code, _, err) = fixpt(&dir, &["run", &format!("{p}.fx")]);
        assert_eq!(code, Some(0), "{p}, run: {err}");
        let img = format!("{p}.img");
        let (code, _, err) = fixpt(&dir, &["dump", &img, &format!("{p}.fx")]);
        assert_eq!(code, Some(0), "{p}, dump: {err}");
        let (code, _, err) = fixpt(&dir, &["resume", &img]);
        assert_eq!(code, Some(0), "{p}, resume: {err}");
    }
}

/// The runtime's table of syscalls declared, kept: a syscall the load
/// declared is there after a resume, on the default machine and where the
/// compiler written in FX-26 makes the code.
#[test]
fn a_dump_keeps_the_syscalls_declared() {
    let dir = scratch("syscalls");
    for m in ["fx-regs-rsjit-nativecc", "fx-regs-fxjit-nativecc"] {
        let machine = ["--machine", m];
        let (code, _, err) = fixpt(&dir, &[&machine[..], &["--syscalls", "dump", "syscalls.img", "syscalls.fx"]].concat());
        assert_eq!(code, Some(0), "{m}: {err}");
        let (code, out, err) = fixpt(&dir, &[&machine[..], &["resume", "syscalls.img"]].concat());
        assert_eq!((code, out.as_str()), (Some(0), "#t"), "{m}: {err}");
    }
}

/// A program whose last value is written `!!done` is dumped (`TODO.md`
/// §366): a failure is `!! ` and why, which no value is written as; before,
/// any output beginning `!!` was taken for one, and no image was written.
#[test]
fn a_last_value_written_with_bangs_is_no_failure() {
    let dir = scratch("bangs");
    let (code, _, err) = fixpt(&dir, &["dump", "bang-value.img", "bang-value.fx"]);
    assert_eq!(code, Some(0), "{err}");
    let (code, _, err) = fixpt(&dir, &["resume", "bang-value.img"]);
    assert_eq!(code, Some(7), "{err}");
}

#[test]
fn a_resumed_program_is_extended_by_more_files() {
    let dir = scratch("more");
    assert_eq!(fixpt(&dir, &["dump", "counter.img", "counter.fx"]).0, Some(0));
    // `more.fx` bumps, defines `twice`, and defines `main` again, which is
    // the one that runs.
    let (code, out, err) = fixpt(&dir, &["resume", "counter.img", "more.fx"]);
    assert_eq!((code, out.as_str()), (Some(3), "twice: 5\n"), "{err}");
}

#[test]
fn a_program_dumps_its_own_heap() {
    let dir = scratch("self");
    let (code, out, err) = fixpt(&dir, &["run", "self.fx"]);
    assert_eq!((code, out.as_str()), (Some(0), "dumped\n"), "{err}");
    // `main` had set the count before it dumped; `resumed` is the start.
    let (code, out, err) = fixpt(&dir, &["resume", "self.img", "--", "x", "y", "z"]);
    assert_eq!((code, out.as_str()), (Some(5), "resumed: count 41, args 3\n"), "{err}");
}

#[test]
fn a_stale_dump_or_none_is_refused() {
    let dir = scratch("stale");
    assert_eq!(fixpt(&dir, &["dump", "--check-sources", "counter.img", "counter.fx"]).0, Some(0));
    let text = std::fs::read_to_string(dir.join("counter.fx")).expect("read");
    std::fs::write(dir.join("counter.fx"), format!("{text};; changed\n")).expect("written");
    let (code, _, err) = fixpt(&dir, &["resume", "counter.img"]);
    assert_eq!(code, Some(1));
    assert!(err.contains("is stale"), "{err}");
    let (code, _, err) = fixpt(&dir, &["resume", "more.fx"]);
    assert_eq!(code, Some(1));
    assert!(err.contains("it is not a dump"), "{err}");
}

/// Stale by a file the program loads, not only one it was given: `lib.fx`,
/// which `loads.fx` loads (`load-module`).
#[test]
fn a_dump_is_stale_when_a_file_its_load_read_changes() {
    let dir = scratch("loaded");
    let (code, _, err) = fixpt(&dir, &["dump", "--check-sources", "loads.img", "loads.fx"]);
    assert_eq!(code, Some(0), "{err}");
    let (code, out, err) = fixpt(&dir, &["resume", "loads.img"]);
    assert_eq!((code, out.as_str()), (Some(0), "base 3\n"), "{err}");
    std::fs::write(dir.join("lib.fx"), "(define base int 4)\n").expect("written");
    let (code, _, err) = fixpt(&dir, &["resume", "loads.img"]);
    assert_eq!(code, Some(1));
    assert!(err.contains("is stale"), "{err}");
}

/// A dump, unless told to check its sources, stands alone, an application:
/// its sources changed or gone, it runs as its load left it.
#[test]
fn a_dump_outlives_its_sources() {
    let dir = scratch("standalone");
    let (code, _, err) = fixpt(&dir, &["dump", "loads.img", "loads.fx"]);
    assert_eq!(code, Some(0), "{err}");
    std::fs::write(dir.join("lib.fx"), "(define base int 4)\n").expect("written");
    std::fs::remove_file(dir.join("loads.fx")).expect("removed");
    let (code, out, err) = fixpt(&dir, &["resume", "loads.img"]);
    assert_eq!((code, out.as_str()), (Some(0), "base 3\n"), "{err}");
}

/// The REPL's session dumped, `main` its start or the one named; resumed,
/// as the session left it.
#[test]
fn the_repl_dumps_its_session() {
    let dir = scratch("repl");
    let forms = [
        "(define n (ref int @heap) (new 40))",
        "(define bump! (subr (maxeff (read @heap) (write @heap) (read (globals n))) () unit) (lambda () (set n (+ (get n) 1))))",
        "(bump!)",
        "(define main (subr (maxeff (io stdout) (read @heap) (write @heap) (read (globals n bump!))) () int) \
         (lambda () (begin (bump!) (write-out (string-append \"n \" (int->string (get n)) \"\\n\")) 3)))",
        "(define other (subr (io stdout) () int) (lambda () (begin (write-out \"other\\n\") 4)))",
        ",dump main.img",
        ",dump other.img other",
        ",dump none.img nosuch",
    ];
    let mut child = Command::new(FIXPT)
        .arg("repl")
        .current_dir(&dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("fixpt runs");
    use std::io::Write;
    child.stdin.take().expect("its input").write_all(format!("{}\n", forms.join("\n")).as_bytes()).expect("written");
    let out = child.wait_with_output().expect("it ends");
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(said.contains("; dumped to main.img: `fixpt resume main.img` calls `main`"), "{said}");
    assert!(said.contains("; the program defines no `nosuch`"), "{said}");
    let (code, out, err) = fixpt(&dir, &["resume", "main.img"]);
    assert_eq!((code, out.as_str()), (Some(3), "n 42\n"), "{err}");
    let (code, out, err) = fixpt(&dir, &["resume", "other.img"]);
    assert_eq!((code, out.as_str()), (Some(4), "other\n"), "{err}");
}

#[test]
fn a_machine_that_cannot_dump_says_so() {
    let dir = scratch("machines");
    for m in ["rs-scheme-vm", "fx-ast-eval"] {
        let (code, _, err) = fixpt(&dir, &["--machine", m, "dump", "counter.img", "counter.fx"]);
        assert_eq!(code, Some(1), "{m}");
        assert!(err.contains("this machine cannot dump a program"), "{m}: {err}");
        let (code, out, err) = fixpt(&dir, &["--machine", m, "run", "self.fx"]);
        assert_eq!((code, out.as_str()), (Some(0), "no dump: this machine cannot dump its heap\n"), "{m}: {err}");
    }
}
