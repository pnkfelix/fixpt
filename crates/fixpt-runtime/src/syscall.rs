//! The syscalls this runtime provides (`docs/research/syscalls.md`): each a
//! capability a program declares by name with `define-syscall` or
//! `define-optional-syscall`, at a type both sides state. A program's
//! declaration and an entry here are compared as text, each type in its
//! canonical form (`docs/fx26.md`, "Syscalls"), so this table keeps each
//! type written out, as the checkers print it (a test in `fixpt-fx26` says
//! they agree).

use crate::error::Outcome;
use crate::runtime::Runtime;
use fixpt_heap::Value;

/// One syscall: its host name (`namespace:name/version`), its type in
/// canonical form, and what it does, given its arguments.
pub struct Syscall {
    pub host: &'static str,
    pub canonical: &'static str,
    pub run: fn(&mut Runtime, &[Value]) -> Outcome<Value>,
}

/// What runs a procedural macro's transformer (`fixpt_fx26::macros::
/// procedural::run`), installed by the crate that has one, which this
/// runtime does not depend on: FX-26 text in, the last form's value printed,
/// or why not, out (`%fx26-expand-procedural`).
pub static PROCEDURAL: std::sync::OnceLock<fn(&str) -> Result<String, String>> = std::sync::OnceLock::new();

/// A limit of macro expansion (`TODO.md` §231), `name` `USES` (the uses
/// one form's expansion may expand, 10000 unless said) or `DEPTH` (how
/// deep they may be, each in the expansion of the one before, 1000 unless
/// said), as `FIXPT_MACRO_<name>` sets it in the process's environment
/// (set empty, unsaid): read here for both front ends, so that they agree
/// and say alike why a value is no limit.
pub fn macro_limit(name: &str) -> Result<usize, String> {
    // `RECHECK`: whether a use a template made is aligned with its
    // signature again, 0 (no, the default) or 1 (`typed-macros.md`,
    // "Decided: a use a template made is not aligned again").
    let (default, least, most) = match name {
        "USES" => (10_000, 1, 1_000_000_000),
        "DEPTH" => (1_000, 1, 1_000_000_000),
        "RECHECK" => (0, 0, 1),
        // `CONTRACTS`: whether a procedural macro's expansion is held to its
        // contract, 1 (the default) or 0 (`typed-macros.md`, "Decided:
        // procedural macros checked by their contracts").
        "CONTRACTS" => (1, 0, 1),
        // `CONFIRM`: whether the expander confirms, as it resolves an
        // expansion's aliases, the one checker's assumption about a macro a
        // template defines, 1 (the default) or 0: a name an expansion wrote
        // into the macro it defines is read where the macro that wrote it
        // is defined (`docs/research/macros-one-checker.md`, step 2f).
        "CONFIRM" => (1, 0, 1),
        // `TEST_REALIAS`: for a test of `CONFIRM` alone, an expander broken
        // on purpose, 0 (the default) or 1: an alias in a template aliased
        // again, which moves what it names to where that macro is defined.
        "TEST_REALIAS" => (0, 0, 1),
        // `WORLDS`: whether each `syntax-rules` clause's pattern variables
        // are reported as FX-26 types over worlds, 0 (the default) or 1
        // (`docs/research/macros-one-checker.md`, step 2); 1 while a
        // thread collects the reports (`worlds_collect`).
        "WORLDS" if WORLDS.with(|w| w.borrow().is_some()) => return Ok(1),
        "WORLDS" => (0, 0, 1),
        // `SHADOW`: whether each `syntax-rules` clause is elaborated too, and
        // checked by FX-26's checker, Herman's checker deciding, each macro
        // the two judge differently said (`shadow_said`), 1 (the default)
        // or 0 (`docs/research/macros-one-checker.md`, step 3).
        "SHADOW" => (1, 0, 1),
        _ => return Err(format!("no limit of macro expansion is named `{name}`")),
    };
    let var = format!("FIXPT_MACRO_{name}");
    match std::env::var_os(&var) {
        None => Ok(default),
        Some(v) if v.to_str().is_some_and(|s| s.trim().is_empty()) => Ok(default),
        Some(v) => match v.to_str().map(str::trim).and_then(|s| s.parse::<usize>().ok()) {
            Some(n) if (least..=most).contains(&n) => Ok(n),
            _ if matches!(name, "RECHECK" | "CONTRACTS" | "CONFIRM" | "TEST_REALIAS" | "WORLDS" | "SHADOW") => Err(format!("`{var}` is `{}`: it is 0 or 1", v.to_string_lossy())),
            _ => Err(format!("`{var}` is `{}`: a limit of macro expansion is a whole number from 1 to 1000000000", v.to_string_lossy())),
        },
    }
}

thread_local! {
    /// The reports of worlds collected on this thread, if a caller collects
    /// them (`worlds_collect`); else they are written on standard error.
    static WORLDS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// One report of a clause's worlds, by either front end (`FIXPT_MACRO_WORLDS`;
/// `%macros:worlds`): collected, or on standard error. Where only shadow mode
/// asked for it (`FIXPT_MACRO_SHADOW`), a clause's elaboration kept for its
/// check (`shadow_kept`), the rest dropped.
pub fn worlds_said(line: &str) {
    let kept = WORLDS.with(|w| w.borrow_mut().as_mut().map(|v| v.push(line.to_string())).is_some());
    if kept {
        return;
    }
    if macro_limit("WORLDS") == Ok(1) {
        eprintln!("{line}");
    } else if line.starts_with("elaborated: ") {
        SHADOW.with(|s| s.borrow_mut().push(line.to_string()));
    }
}

thread_local! {
    /// Shadow mode's elaborations not yet checked, on this thread.
    static SHADOW: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Shadow mode's verdicts collected on this thread, if a caller collects
    /// them (`shadow_collect`); else they are written on standard error.
    static SHADOW_SAID: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// Whether each clause is elaborated: reported (`FIXPT_MACRO_WORLDS`) or
/// checked in shadow mode (`FIXPT_MACRO_SHADOW`).
pub fn elaborating() -> bool {
    macro_limit("WORLDS") == Ok(1) || macro_limit("SHADOW") == Ok(1)
}

/// Whether shadow mode is on: `FIXPT_MACRO_SHADOW=1` (the default), and the
/// clauses not reported instead (`FIXPT_MACRO_WORLDS`).
pub fn shadowing() -> bool {
    macro_limit("SHADOW") == Ok(1) && macro_limit("WORLDS") != Ok(1)
}

/// How many of shadow mode's elaborations wait on this thread: a mark for
/// [`shadow_kept`].
pub fn shadow_waiting() -> usize {
    SHADOW.with(|s| s.borrow().len())
}

/// Shadow mode's elaborations kept since `mark` ([`shadow_waiting`]), taken.
pub fn shadow_kept(mark: usize) -> Vec<String> {
    SHADOW.with(|s| {
        let mut s = s.borrow_mut();
        let at = mark.min(s.len());
        s.split_off(at)
    })
}

/// One of shadow mode's verdicts: collected, or on standard error.
pub fn shadow_said(line: &str) {
    let kept = SHADOW_SAID.with(|w| w.borrow_mut().as_mut().map(|v| v.push(line.to_string())).is_some());
    if !kept {
        eprintln!("fixpt: {line}");
    }
}

/// Shadow mode's verdicts on this thread collected from now on, if `on`; or
/// no longer. What was collected so far.
pub fn shadow_collect(on: bool) -> Vec<String> {
    SHADOW_SAID.with(|w| std::mem::replace(&mut *w.borrow_mut(), on.then(Vec::new)).unwrap_or_default())
}

/// The reports of worlds on this thread collected from now on, if `on`, as
/// if `FIXPT_MACRO_WORLDS=1`; or no longer. What was collected so far.
pub fn worlds_collect(on: bool) -> Vec<String> {
    WORLDS.with(|w| std::mem::replace(&mut *w.borrow_mut(), on.then(Vec::new)).unwrap_or_default())
}

/// The most arguments a syscall takes.
pub const MAX_ARGS: usize = 6;

/// The syscalls this runtime has.
pub const SYSCALLS: &[Syscall] = &[
    // An executable view of a flat array's range. Fixpt's flat arrays move
    // when collected, so it never keeps one at an address that does not
    // change: the view fails, -1, as the note allows.
    Syscall {
        host: "code:exec-view/1",
        canonical: "(poly ((r1 region)) (subr (maxeff (io sys) (write r1)) ((flatarrayof i64 r1) int int) int))",
        run: |_rt, _a| Ok(Value::fixnum(-1)),
    },
    Syscall { host: "code:page-words/1", canonical: "(subr (io sys) () int)", run: |_rt, _a| Ok(Value::fixnum(page_words())) },
    // The instruction cache made to see a view's words as written: no view
    // is ever made here, so there is nothing to flush.
    Syscall {
        host: "code:flush/1",
        canonical: "(poly ((r1 region)) (subr (maxeff (io sys) (read r1)) ((flatarrayof i64 r1) int int) unit))",
        run: |_rt, _a| Ok(Value::UNIT),
    },
    // A string's length in UTF-8 bytes, which `string->utf8` gives only by
    // copying (Kayak's, for joining strings in one buffer). Pure: a call
    // may be moved, shared or dropped. A string here is a character a
    // half-word, so it is counted, but nothing is made.
    Syscall {
        host: "kayak:string-utf8-length/1",
        canonical: "(subr pure (string) int)",
        run: |rt, a| {
            let s = a[0];
            if !rt.heap.is_a(s, fixpt_heap::ObjType::String) {
                return rt.type_error("a string", s);
            }
            Ok(Value::fixnum((0..rt.heap.string_len(s)).map(|i| rt.heap.string_ref(s, i).len_utf8() as i64).sum()))
        },
    },
];

/// The words in one page of this machine.
fn page_words() -> i64 {
    (fixpt_memmgmt::reserve::probe::page() / 8) as i64
}

/// What this runtime has under `host`: the syscall, if its type is
/// `canonical`; else its own type, if it has the name at another.
fn find(host: &str, canonical: &str) -> Result<&'static Syscall, Option<&'static str>> {
    match SYSCALLS.iter().find(|s| s.host == host) {
        Some(s) if s.canonical == canonical => Ok(s),
        Some(s) => Err(Some(s.canonical)),
        None => Err(None),
    }
}

/// A required syscall's check, as its declaration runs: `label` is how its
/// messages name it, `syscall NAME ("HOST")`.
pub fn require(rt: &mut Runtime, label: &str, host: &str, canonical: &str) -> Outcome<Value> {
    match find(host, canonical) {
        Ok(_) => Ok(Value::UNIT),
        Err(None) => rt.fail(&format!("{label}: this runtime has none"), &[]),
        Err(Some(theirs)) => rt.fail(&format!("{label}: declared {canonical}; this runtime's is {theirs}"), &[]),
    }
}

/// Whether this runtime has `host` at the type `canonical`.
pub fn available(host: &str, canonical: &str) -> bool {
    find(host, canonical).is_ok()
}

/// A call of a syscall, with its arguments.
pub fn call(rt: &mut Runtime, label: &str, host: &str, canonical: &str, args: &[Value]) -> Outcome<Value> {
    match find(host, canonical) {
        Ok(s) => (s.run)(rt, args),
        Err(_) => rt.fail(&format!("{label}: not available on this runtime"), &[]),
    }
}
