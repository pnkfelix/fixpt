//! FX-26 for a web page (`docs/web.md`): the toolchain compiled to
//! WebAssembly (wasm32-wasip1), driven by `web/fixpt.js` in a worker.
//!
//! A page asks for a session on one of the machines that need no machine
//! code (`rs-scheme-vm`, `fx-ast-eval`, `fx-cells-rsinterp`), then gives it
//! text to run, a REPL entry at a time; definitions persist between
//! entries, as at the CLI's REPL. What each form does is told as it
//! happens, one event a line on the standard output (WASI's `fd_write`),
//! which the worker hands to the page at once: what checking found, before
//! the form runs; what it printed; its value or why it failed. So a long
//! run shows its type and effect first, as the CLI does
//! (`docs/requests/eval-type-and-effect-first.md`).
//!
//! An event is a line that starts with U+001E (record separator) and is a
//! JSON object: `{"kind": K, "text": T}`, K one of `checked`, `printed`,
//! `value`, `error`, `note`. Any other output (a program writing the
//! standard output itself) is the program's own, and shown as it is.
//!
//! The session and its text live in this module's statics: a page's worker
//! has one thread, and one session. Text goes in through a buffer the page
//! writes into ([`exports`]), so that nothing here reads memory it did not
//! hand out.

use fixpt_engine::Backend;
use fixpt_fx26::session::{Fx26Session, Outcome, Strategy, Told};
use fixpt_fx26::{Checker, Top};
use fixpt_heap::Value;
use fixpt_read::FileId;
use std::cell::RefCell;
use std::io::Write as _;

pub mod exports;

/// The machines a page may ask for: those that run no machine code. The
/// first is the default.
pub const MACHINES: [(&str, Strategy, &str); 4] = [
    ("fx-cells-rsinterp", Strategy::Cellular, "cellular words by the compiler written in FX-26, interpreted by Rust"),
    ("fx-cells-wasmjit", Strategy::Cellular, "the same, the words entered often compiled to WebAssembly by Rust"),
    ("rs-scheme-vm", Strategy::Lower, "lowered to Scheme by Rust, run on the bytecode VM"),
    ("fx-ast-eval", Strategy::Evaluate, "run by the evaluator written in FX-26"),
];

thread_local! {
    /// How deep in the program's words (`%run-word`) and in the front
    /// end's (`%run-front-end`) the machines are.
    static DEPTHS: std::cell::Cell<(u32, u32)> = const { std::cell::Cell::new((0, 0)) };
}

/// Whether the page's Stop may stop what runs now: the program's own
/// code, with no work of the front end's under way, as a macro the
/// program defined runs while the front end checks. Stopped mid-work, the
/// front end would leave the session's state half made.
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
fn interruptible() -> bool {
    DEPTHS.with(|d| matches!(d.get(), (p, 0) if p > 0))
}

/// `run` with one more level of the program's words (`program`) or the
/// front end's in progress, as `interruptible` reads them.
fn deeper(program: bool, run: impl FnOnce() -> Result<Value, String>) -> Result<Value, String> {
    let by = |n: i32| DEPTHS.with(|d| {
        let (p, f) = d.get();
        d.set(if program { (p.wrapping_add_signed(n), f) } else { (p, f.wrapping_add_signed(n)) });
    });
    by(1);
    let r = run();
    by(-1);
    r
}

/// The cellular machine running one of the program's words.
fn program_word(rt: &mut fixpt_runtime::Runtime, word: Value, args: &[Value]) -> Result<Value, String> {
    deeper(true, || fixpt_engine::cellular::run_word(rt, word, args))
}

/// The cellular machine running one of the front end's words.
fn front_end_word(rt: &mut fixpt_runtime::Runtime, word: Value, args: &[Value]) -> Result<Value, String> {
    deeper(false, || fixpt_engine::cellular::run_word(rt, word, args))
}

/// The session, once started.
pub struct Web {
    session: Fx26Session,
    /// Which machine, by name.
    pub machine: &'static str,
}

thread_local! {
    static WEB: RefCell<Option<Web>> = const { RefCell::new(None) };
}

/// One event, on the standard output: a line of its own, flushed, so that
/// the page has it before the next form runs.
pub fn emit(kind: &str, text: &str) {
    let line = event_line(kind, text);
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(line.as_bytes());
    let _ = out.flush();
}

/// An event as its line: the separator, the JSON object, a newline.
pub fn event_line(kind: &str, text: &str) -> String {
    format!("\u{1e}{{\"kind\":{},\"text\":{}}}\n", json_string(kind), json_string(text))
}

/// `s` as a JSON string.
pub fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c == '\u{2028}' || c == '\u{2029}' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// What checking found, as the CLI's REPL says it before the value.
fn report(c: &Checker, top: &Top) -> String {
    match top {
        Top::Exp(k) => format!(": {} ! {}", c.show_ty(k.ty), c.show_effect(&k.effect)),
        Top::Define { name, ty, effect, .. } => format!("{} : {} ! {}", c.interner.name(*name), c.show_ty(*ty), c.show_effect(effect)),
        Top::DefineRec { bindings, .. } => {
            bindings.iter().map(|(n, t, _)| format!("{} : {} ! pure", c.interner.name(*n), c.show_ty(*t))).collect::<Vec<_>>().join("\n")
        }
        Top::DefineType { name, ty } => format!("{} = {}", c.interner.name(*name), c.show_definition(*ty)),
        Top::DefineTypeFamily { name } => format!("{}: a type with parameters", c.interner.name(*name)),
        Top::DefineGenerative { name, .. } => format!("{}: a new type", c.interner.name(*name)),
        Top::DefineEffect { name, effect } => format!("{} = {}", c.interner.name(*name), c.show_effect(effect)),
        Top::DefineConvention { name } => format!("{}: the native convention", c.interner.name(*name)),
    }
}

/// Whether a definition is a macro's template's check, which the program
/// does not name: not told, as the CLI does not show it.
fn shown(c: &Checker, top: &Top) -> bool {
    !matches!(top, Top::Define { name, .. } if fixpt_fx26::macros::template_check(c.interner.name(*name)))
}

/// Each form told as it is checked and as it runs, by events.
#[derive(Default)]
struct Telling {
    /// What checking found for the form running now is told.
    announced: bool,
}

impl Telling {
    fn tell(&mut self, c: &Checker, told: Told<'_>) {
        match told {
            Told::Checked(top) => {
                if shown(c, top) {
                    emit("checked", &report(c, top));
                }
                self.announced = true;
            }
            Told::Ran(out) => self.ran(c, out),
        }
    }

    fn ran(&mut self, c: &Checker, out: &Outcome) {
        // Told nothing of its check (a definition read from a `.fasl`).
        if !std::mem::take(&mut self.announced) && shown(c, &out.top) {
            emit("checked", &report(c, &out.top));
        }
        if !out.printed.is_empty() {
            emit("printed", &out.printed);
        }
        match &out.value {
            Ok(Some(v)) => emit("value", v),
            Ok(None) => {}
            Err(e) => emit("error", &format!("evaluation failed: {e}")),
        }
    }
}

/// The machine named `name`, if a page may have it.
pub fn machine(name: &str) -> Option<(&'static str, Strategy)> {
    let name = if name.is_empty() { MACHINES[0].0 } else { name };
    MACHINES.iter().find(|(n, ..)| *n == name).map(|(n, s, _)| (*n, *s))
}

/// A session on machine `name` (the default if empty), replacing any: as
/// the CLI starts one (`fixpt-cli`'s `fx26::start`), without native code.
/// The FX-26 front end's cache is read from the cache directory, which the
/// page fills (`web/fixpt.js`); if it is not there, the front end is
/// checked and compiled now, and kept there.
pub fn start(name: &str) -> Result<&'static str, String> {
    let (machine, strategy) = machine(name).ok_or_else(|| {
        let names: Vec<&str> = MACHINES.iter().map(|(n, ..)| *n).collect();
        format!("no machine `{name}` here: one of {}", names.join(", "))
    })?;
    WEB.with(|w| w.borrow_mut().take());
    let mut s = Fx26Session::with_backend_preloaded_in(Backend::Bytecode, None, false, strategy).map_err(|e| e.to_string())?;
    s.scheme.runtime_unrooted().run_word = Some(program_word);
    s.front_end_native = false;
    s.native_keeping = None;
    s.scheme.runtime_unrooted().front_end_run_word = Some(front_end_word);
    s.front_end_compiled = true;
    // The program's words given register code too, as the front end's own
    // words always are, on `fx-cells-wasmjit`, which runs it; elsewhere it
    // only costs time. `FIXPT_REGISTER_CODE` says otherwise: `0` off, else
    // on (`docs/web.md`, "Register code").
    s.register_code = match std::env::var("FIXPT_REGISTER_CODE") {
        Ok(v) => v != "0",
        Err(_) => machine == "fx-cells-wasmjit",
    };
    // On `fx-cells-wasmjit`, the cellular machine's words compiled to
    // WebAssembly once entered, or looped in, often enough
    // (`FIXPT_WASM_JIT_AFTER` times, 1000 by default: fewer compiles more
    // of the front end's words, each run a few times, at a cost greater
    // than they save); at most `FIXPT_WASM_JIT_BYTES` of modules kept.
    fixpt_engine::cellular::set_jit((machine == "fx-cells-wasmjit").then(jit));
    // The page's Stop, asked at each time slice's end (`docs/web.md`,
    // "Stopping a form").
    #[cfg(target_arch = "wasm32")]
    fixpt_runtime::sched::set_interrupt_check(|| interruptible() && fixpt_native::wasm::host_interrupted());
    // Each form's step limit, the REPL's by default: `FIXPT_STEP_LIMIT`, a
    // number, or `none` for no limit, as a whole program run has.
    if let Ok(limit) = std::env::var("FIXPT_STEP_LIMIT") {
        s.set_step_limit(limit.parse().ok());
    }
    // The front end loaded now, not at the first entry (`read_program`
    // loads it): a page is told it is ready when it is.
    s.read_program(FileId(0), "0").map_err(|e| e.message.to_string())?;
    let telling = std::rc::Rc::new(RefCell::new(Telling::default()));
    s.told = Some(Box::new(move |c, told| telling.borrow_mut().tell(c, told)));
    WEB.with(|w| *w.borrow_mut() = Some(Web { session: s, machine }));
    Ok(machine)
}

/// The compiler of cells into WebAssembly, one for the module's life.
fn jit() -> &'static dyn fixpt_engine::cellular::CellJit {
    JIT.with(|j| *j)
}

thread_local! {
    static JIT: &'static fixpt_native::wasm::WasmJit = Box::leak(Box::new(fixpt_native::wasm::WasmJit::new(
        env_number("FIXPT_WASM_JIT_AFTER").unwrap_or(1000) as u32,
        env_number("FIXPT_WASM_JIT_BYTES").unwrap_or(fixpt_native::wasm::DEFAULT_MAX_BYTES),
    )));
}

fn env_number(name: &str) -> Option<u64> {
    std::env::var(name).ok().and_then(|n| n.parse().ok())
}

/// What the compiler of cells into WebAssembly has done.
pub fn jit_stats() -> fixpt_native::wasm::Stats {
    JIT.with(|j| j.stats())
}

/// Where compiled code stopped most (`WasmJit::stops`).
pub fn jit_stops(n: usize) -> Vec<(String, u64)> {
    JIT.with(|j| j.stops(n))
}

/// Where error `e` is, in `text`, as the CLI says it: `<input>:LINE:COL:`,
/// then the message.
fn located(session: &Fx26Session, text: &str, e: &fixpt_fx26::FxError) -> String {
    if e.span.file == fixpt_fx26::FRONT_END_FILE {
        return e.message.to_string();
    }
    if e.span.file == FileId(0) {
        let (line, col) = fixpt_fx26::chars::line_col(text, e.span.start as usize);
        return format!("<input>:{line}:{col}: {}", e.message);
    }
    let (n, line, col) = session.place(e.span);
    format!("{n}:{line}:{col}: {}", e.message)
}

/// Run `text`'s forms in the session, each told as it goes; whether all
/// ran. The first that fails to check or run stops the rest, as at the
/// CLI's REPL.
pub fn eval(text: &str) -> Result<bool, String> {
    WEB.with(|w| {
        let mut w = w.borrow_mut();
        let web = w.as_mut().ok_or("no session: start one first")?;
        let s = &mut web.session;
        let forms = match s.read_program(FileId(0), text) {
            Ok(f) => f,
            Err(e) => {
                emit("error", &format!("read error: {}", located(s, text, &e)));
                return Ok(false);
            }
        };
        for form in &forms {
            match s.run_each(form) {
                Ok(outs) => {
                    if outs.iter().any(|o| o.value.is_err()) {
                        return Ok(false);
                    }
                }
                Err(e) => {
                    emit("error", &located(s, text, &e));
                    return Ok(false);
                }
            }
        }
        Ok(true)
    })
}

/// What to say about `text`, an entry still being typed
/// (`fixpt_fx26::typing`), told as one `notes` event: a JSON array of
/// `{message, error, from, to}`, `from` and `to` in characters and absent
/// where a note is about no particular ones. Nothing is kept.
pub fn notes(text: &str) -> Result<(), String> {
    WEB.with(|w| {
        let mut w = w.borrow_mut();
        let web = w.as_mut().ok_or("no session: start one first")?;
        let notes = fixpt_fx26::typing::notes(&mut web.session, text);
        emit("notes", &notes_json(&notes));
        Ok(())
    })
}

fn notes_json(notes: &[fixpt_fx26::typing::Note]) -> String {
    let each = notes.iter().map(|n| {
        let span = n.span.map(|(from, to)| format!(",\"from\":{from},\"to\":{to}")).unwrap_or_default();
        format!("{{\"message\":{},\"error\":{}{span}}}", json_string(&n.message), n.error)
    });
    format!("[{}]", each.collect::<Vec<_>>().join(","))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn notes_are_a_json_array() {
        use fixpt_fx26::typing::Note;
        let notes = [
            Note { span: Some((3, 9)), message: "no \"car\"".into(), error: true },
            Note { span: None, message: "next: an expression".into(), error: false },
        ];
        assert_eq!(notes_json(&notes), r#"[{"message":"no \"car\"","error":true,"from":3,"to":9},{"message":"next: an expression","error":false}]"#);
        assert_eq!(notes_json(&[]), "[]");
    }

    #[test]
    fn json_strings_escape_what_json_must() {
        assert_eq!(json_string("a\"b\\c\nd\u{1}"), "\"a\\\"b\\\\c\\nd\\u0001\"");
        assert_eq!(json_string("λ ✓"), "\"λ ✓\"");
    }

    #[test]
    fn events_are_one_line_each() {
        let line = event_line("value", "1\n2");
        assert_eq!(line, "\u{1e}{\"kind\":\"value\",\"text\":\"1\\n2\"}\n");
        assert_eq!(line.matches('\n').count(), 1);
    }

    #[test]
    fn machines_by_name() {
        assert_eq!(machine("").map(|m| m.0), Some("fx-cells-rsinterp"));
        assert_eq!(machine("fx-cells-wasmjit").map(|m| m.0), Some("fx-cells-wasmjit"));
        assert_eq!(machine("rs-scheme-vm").map(|m| m.0), Some("rs-scheme-vm"));
        assert!(machine("fx-regs-rsjit-nativecc").is_none());
    }
}
