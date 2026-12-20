//! FX-26 at the command line.
//!
//! A form is checked, lowered to Scheme that carries what the checker proved
//! (`fixpt_fx26::lower`), and run. The REPL prints what FX-87's did — the
//! value, then ` : <type> ! <effect>` — and `,code` shows the lowered Scheme
//! (on a machine that compiles to cellular words, the words each form makes).
//!
//! Definitions persist between inputs: `(define name type expression)`,
//! `(define name expression)` and `(define-type name type)`.

use crate::lineedit::{Line, LineReader, Note};
use fixpt_engine::Backend;
use fixpt_fx26::session::{Fx26Session, Outcome, Strategy, Told};
use fixpt_fx26::{Checker, Top};
use fixpt_fx26::heap_syn::Form;
use fixpt_read::{FileId, Sym, SyntaxProfile};

/// The line and column of character `at` of `text`: a span's, in
/// characters (`fixpt_fx26::chars`).
fn line_col(text: &str, at: usize) -> (usize, usize) {
    fixpt_fx26::chars::line_col(text, at)
}

/// `FILE LINE COL`, as `,at` takes it: the file's name may hold spaces;
/// the line and column are its last two words, each 1 or more.
fn parse_origin(arg: &str) -> Option<(String, usize, usize)> {
    let mut words = arg.trim().rsplitn(3, char::is_whitespace);
    let col = words.next()?.parse::<usize>().ok().filter(|c| *c >= 1)?;
    let line = words.next()?.parse::<usize>().ok().filter(|l| *l >= 1)?;
    let file = words.next()?.trim().trim_matches('"');
    (!file.is_empty()).then(|| (file.to_string(), line, col))
}

/// A macro's name as the program has it: a module's or a file's, which the
/// expander has by `%syntax:key:name` (`TODO.md` §341, 5, C), by `name`.
fn macro_shown(n: &str) -> &str {
    if n.starts_with("%syntax:") { n.rsplit(':').next().unwrap_or(n) } else { n }
}

fn located(name: &str, text: &str, e: &fixpt_fx26::FxError) -> String {
    // An error in the front end itself says where in it, not in `text`.
    if e.span.file == fixpt_fx26::FRONT_END_FILE {
        return e.message.to_string();
    }
    let mut out = format!("{}: {}", place(name, text, e.span), e.message);
    let trace = fixpt_read::expansion_trace(e.span);
    out.push_str(&promise_broken(&trace));
    // Text a macro's template made: each use that made it, innermost first.
    for use_ in trace {
        out.push_str(&format!("\n  in the expansion of `{}` at {}", macro_shown(&use_.name), place(name, text, use_.at)));
    }
    out
}

/// Where an error is in what a typed macro's clause made, checked once
/// where it was defined (`Expansion::typed`): a line saying that its check
/// promised otherwise, so the fault is the checker's, not the program's
/// (`docs/research/typed-macros.md`, "Typed holes": the expansions' check a
/// safety net that tests the promise). The innermost such macro's. Else
/// nothing.
fn promise_broken(trace: &[fixpt_read::Expansion]) -> String {
    match trace.iter().find(|u| u.typed) {
        Some(u) => format!(
            "\n  a broken promise: `{}` is a typed macro, its template checked once where it is defined, so what it makes should check; this is a fault in the checker, not in the program",
            u.name
        ),
        None => String::new(),
    }
}

/// `e`, an error in what the REPL read, said where it is in the session's
/// text (`Fx26Session::place`: which entry, its line and column), then at
/// each use of a macro that made its text, innermost first. One in a file
/// loaded, as [`located`] says it.
fn located_in(session: &Fx26Session, name: &str, text: &str, e: &fixpt_fx26::FxError) -> String {
    if e.span.file != FileId(0) {
        return located(name, text, e);
    }
    let at = |s: fixpt_read::Span| {
        let (n, line, col) = session.place(s);
        format!("{n}:{line}:{col}")
    };
    let mut out = format!("{}: {}", at(e.span), e.message);
    let trace = fixpt_read::expansion_trace(e.span);
    out.push_str(&promise_broken(&trace));
    for use_ in trace {
        out.push_str(&format!("\n  in the expansion of `{}` at {}", macro_shown(&use_.name), at(use_.at)));
    }
    out
}

/// Where `span` is: in `text`, named `name`; or, of text a macro's template
/// made, in the text its definition was read from, if that is another (an
/// earlier REPL entry's), named for the macro.
fn place(name: &str, text: &str, span: fixpt_read::Span) -> String {
    let made = fixpt_read::expansion(span.expansion);
    match made.as_ref().and_then(|m| m.text.as_ref().map(|t| (m, t))) {
        Some((m, t)) if &**t != text => {
            let (line, col) = line_col(t, span.start as usize);
            format!("`{}`'s definition:{line}:{col}", m.name)
        }
        _ => {
            let (line, col) = line_col(text, span.start as usize);
            format!("{name}:{line}:{col}")
        }
    }
}

/// A warning, on the standard error, of the first sum label a program's file
/// writes bare, `ok` for `#:ok`, and how many more (`fixpt_fx26::labels`).
fn warn_bare_labels(name: &str, text: &str) {
    if let Some((at, label, more)) = fixpt_fx26::labels::bare_labels(text) {
        let (line, col) = line_col(text, at);
        eprintln!("fixpt: {name}:{line}:{col}: {}", fixpt_fx26::labels::bare_label_warning(&label, more));
    }
}

/// A warning, on the standard error, for each type a whole program defines
/// more than once (`TODO.md` §34), at its second definition.
fn warn_types_again(session: &mut Fx26Session, name: &str, text: &str, forms: &[Form]) {
    for (n, span) in session.checking(|c| c.types_defined_again(forms)) {
        let (line, col) = line_col(text, span.start as usize);
        eprintln!("fixpt: {name}:{line}:{col}: {}", fixpt_fx26::top::type_again_warning(session.checker.interner.name(n)));
    }
}

/// What checking found, as `eval` and the REPL print it before the form
/// runs: an expression's `: T ! E`, then its value on a line of its own.
fn report(c: &Checker, top: &Top) -> String {
    match top {
        Top::Exp(k) => format!(": {} ! {}", c.show_ty(k.ty), c.show_effect(&k.effect)),
        Top::Define { name, ty, effect, .. } => {
            format!("{} : {} ! {}", c.interner.name(*name), c.show_ty(*ty), c.show_effect(effect))
        }
        Top::DefineRec { bindings, .. } => {
            let lines: Vec<String> =
                bindings.iter().map(|(n, t, _)| format!("{} : {} ! pure", c.interner.name(*n), c.show_ty(*t))).collect();
            lines.join("\n")
        }
        Top::DefineType { name, ty } => format!("{} = {}", c.interner.name(*name), c.show_definition(*ty)),
        Top::DefineTypeFamily { name } => format!("{}: a type with parameters", c.interner.name(*name)),
        Top::DefineGenerative { name, .. } => format!("{}: a new type", c.interner.name(*name)),
        Top::DefineEffect { name, effect } => format!("{} = {}", c.interner.name(*name), c.show_effect(effect)),
        Top::DefineConvention { name } => format!("{}: the native convention", c.interner.name(*name)),
    }
}

/// One result: what it printed, its value and what checking found — or why
/// running it failed.
/// At the prompt, a line for each kernel's word `top` defines: a list it
/// heads is a call of the definition from here on, and `#%fx::w` the form
/// (`TODO.md` §341, 2; the user's, 2026-12-09: a REPL says so, a file not).
fn shadowing_said(session: &Fx26Session, top: &Top) {
    let names: Vec<Sym> = match top {
        Top::Define { name, .. } => vec![*name],
        Top::DefineRec { bindings, .. } => bindings.iter().map(|(n, ..)| *n).collect(),
        _ => Vec::new(),
    };
    for n in names {
        let n = session.checker.interner.name(n);
        if fixpt_fx26::macros::reserved(n) {
            println!("; `({n} …)` calls this definition from here on; `(#%fx::{n} …)` is the kernel's form");
        }
    }
}

/// How a driver shows each form as its session tells of it
/// (`fixpt_fx26::session::Told`; `docs/requests/eval-type-and-effect-first.md`):
/// what checking found, on a line of its own, as soon as the check is done,
/// before the form runs, so that it is on the screen during a long run; then
/// what the form printed; then its value, on a line of its own, or why
/// running it failed. A prediction, then what became of it.
#[derive(Default)]
struct Showing {
    /// `,code`: what each form became, after what checking found.
    show_code: bool,
    /// `,disassemble`: the value alone, a string, as its characters.
    disassembling: bool,
    /// What checking found for the form running now is shown.
    announced: bool,
    /// A failure left to the driver to say (`eval_program`, which looks
    /// for `exit` first), after which nothing more is shown.
    keep_failure: bool,
    stopped: bool,
}

type Shown = std::rc::Rc<std::cell::RefCell<Showing>>;

/// `session` made to show its forms as it runs them, as `state` says.
fn showing(session: &mut Fx26Session, state: Showing) -> Shown {
    let shown = Shown::new(std::cell::RefCell::new(state));
    let it = shown.clone();
    session.told = Some(Box::new(move |c, told| it.borrow_mut().tell(c, told)));
    shown
}

/// A line of the driver's own, begun on a line of its own however the
/// program left the last.
fn own_line(line: &str) {
    if fixpt_runtime::world::take_stdout_mid_line() {
        println!();
    }
    println!("{line}");
}

/// What checking found, shown: not of a macro's template's check, which the
/// program does not name.
fn found(c: &Checker, top: &Top) -> Option<String> {
    match top {
        Top::Define { name, .. } if fixpt_fx26::macros::template_check(c.interner.name(*name)) => None,
        _ => Some(report(c, top)),
    }
}

impl Showing {
    fn tell(&mut self, c: &Checker, told: Told<'_>) {
        if self.stopped {
            return;
        }
        match told {
            Told::Checked(top) => {
                if !self.disassembling
                    && let Some(line) = found(c, top)
                {
                    own_line(&line);
                }
                self.announced = true;
            }
            Told::Ran(out) => self.show(c, out),
        }
    }

    fn show(&mut self, c: &Checker, out: &Outcome) {
        // Told nothing of its check (a definition read from a `.fasl`).
        if !std::mem::take(&mut self.announced)
            && !self.disassembling
            && let Some(line) = found(c, &out.top)
        {
            own_line(&line);
        }
        if self.show_code && !out.code.is_empty() {
            for line in out.code.to_string().lines() {
                own_line(&format!("; {line}"));
            }
        }
        print!("{}", out.printed);
        fixpt_runtime::world::note_stdout(out.printed.as_bytes());
        match &out.value {
            Ok(Some(v)) if self.disassembling => print!("{}", unwrite_string(v).unwrap_or_else(|| format!("{v}\n"))),
            Ok(Some(v)) => own_line(v),
            Ok(None) => {}
            // Left to the driver, which may find the program exited.
            Err(_) if self.keep_failure => {
                self.stopped = true;
                return;
            }
            Err(e) => {
                if fixpt_runtime::world::take_stdout_mid_line() {
                    println!();
                }
                eprintln!("! evaluation failed: {e}");
            }
        }
        // A definition's own printing ended, so that the next line is one.
        if fixpt_runtime::world::take_stdout_mid_line() {
            println!();
        }
    }
}

/// In check mode, `text`, named `name`, the program's places for reports
/// (`CostPredictions::places`): read from its start, as `read_program` reads.
fn cost_places(session: &mut Fx26Session, name: &str, text: &str) {
    if session.checker.predictions.check.is_some() {
        session.checker.predictions.places = vec![(0, name.to_string(), std::sync::Arc::from(text))];
    }
}

/// In check mode, the summary of what broke, at the program's end.
fn cost_summary(session: &mut Fx26Session) {
    if session.checker.predictions.check.is_some()
        && let Err(e) = session.lowered().eval_to_string("<cost-predictions>", "(%cp-summary)")
    {
        eprintln!("fixpt: the cost predictions' summary: {e}");
    }
}

fn start(backend: Backend) -> Result<Fx26Session, i32> {
    // The front end native wherever native code runs, whatever the
    // program's convention: its cache, the front end as its first run left
    // it, read into the heap first, before the runtime and the prelude
    // intern anything (`TODO.md` §161). The cellular front end's cache is of
    // it before its run, which every process then makes again, its register
    // words assembled again (`TODO.md` §168): some 4 s of a debug build's
    // start, 0.6 s natively; 7.3 s where the compiler written in FX-26 makes
    // each procedure's code, which read it back too (`TODO.md` §252), but
    // makes no native front end and compiles nothing at `adapt` (below).
    let by_fx26 = crate::NATIVE_BY_FX26.get().copied().unwrap_or(false);
    let native_front_end = fixpt_fx26::session::native_front_end_default();
    // Read in first only where the program will run on it: lowered, the
    // Rust checker checks, and a session may not load the front end at
    // all (read in when it does).
    let lowered = crate::FX26_RUN.get().copied().unwrap_or_default() == fixpt_fx26::session::Strategy::Lower;
    let keeping = (native_front_end && !lowered).then_some(NATIVE_KEEPING);
    let native = crate::NATIVE_CONVENTION.get().copied().unwrap_or(false);
    let strategy = crate::FX26_RUN.get().copied().unwrap_or_default();
    let mut s = Fx26Session::with_backend_preloaded_in(backend, keeping, native, strategy).map_err(|e| {
        eprintln!("fixpt: {e}");
        1
    })?;
    if let Some(m) = crate::CELLULAR_MACHINE.get() {
        s.scheme.runtime_unrooted().run_word = Some(*m);
    }
    s.scheme.runtime_unrooted().machine_code = crate::CELLULAR_MACHINE_CODE.get().copied().flatten();
    s.scheme.runtime_unrooted().place_code = crate::CELLULAR_PLACE_CODE.get().copied().flatten();
    s.register_code = crate::CELLULAR_MACHINE_NAME.get().is_some_and(|n| n.contains("register code"));
    s.redefine = Some(ask_redefine);
    s.checker.syscalls = crate::SYSCALLS.get().copied().unwrap_or(false);
    if crate::NATIVE_CONVENTION.get().copied().unwrap_or(false) {
        s.set_native_convention(true);
        s.native_runner = Some(run_native);
        s.native_compiler = Some(fixpt_native::direct::compile_closure);
        // Lines for a debugger (`fixpt_native::jitdebug`): from the sources
        // the session keeps.
        if fixpt_native::jitdebug::enabled() {
            fixpt_fx26::sources::want();
            fixpt_native::jitdebug::set_resolver(fixpt_fx26::sources::resolve);
            // And `,disassemble`'s, to say where each procedure was written.
            fixpt_runtime::disasm::set_resolver(fixpt_fx26::sources::resolve);
        }
        // Each procedure's code made by the compiler written in FX-26.
        if by_fx26 {
            s.native_fx = Some(compile_by_fx26);
            s.native_runner = Some(run_native_fx);
        }
        // Staged code compiled as the program's procedures are (`TODO.md`
        // §201).
        s.scheme.runtime_unrooted().stage_native = Some(if by_fx26 { stage_native_fx } else { stage_native_rust });
        // What the native convention's compiler starts from.
        s.register_code = true;
        s.scheme.runtime_unrooted().native_code = Some(fixpt_native::direct::code_text);
    }
    // Cellular code calls native code (what the native compiler did not
    // decline, or an adapter), and a conversion makes adapters.
    if fixpt_native::NATIVE_CONVENTION_AVAILABLE {
        s.scheme.runtime_unrooted().call_native = Some(fixpt_native::direct::call_native);
        s.scheme.runtime_unrooted().adapt = Some(fixpt_native::direct::adapt);
    }
    if native_front_end {
        // What cellular code makes, compiled natively where it can be, on
        // the machine `run_native` runs on: by the compiler written in
        // Rust, so not where the one written in FX-26 makes each
        // procedure's code, whose program's code is all its own, as its
        // oracle compares it (`TODO.md` §121).
        if !by_fx26 {
            fixpt_native::direct::compile_when_adapting(true);
        }
        // The front end native: about 3% of loading kayak's compiler
        // (`TODO.md` §126), its native code kept in the cache after its
        // first run, and read back.
        s.front_end_native = true;
        s.native_keeping = Some(NATIVE_KEEPING);
        // Made here, if its cache has none, only where `adapt` compiles
        // natively; elsewhere read back or not taken (the cellular one).
        s.makes_native_front_end = !by_fx26;
    } else {
        // Not the library's default here: the cellular front end.
        s.front_end_native = false;
        s.native_keeping = None;
    }
    crate::apply_heap_policy(&mut s.scheme);
    if let Some(l) = crate::STEP_LIMIT.get() {
        s.set_step_limit(*l);
    }
    // The front end's checker and compilers as register code, on the hand
    // register machine, whatever machine runs the program. Where there is no
    // native machine (not arm64), on the cellular machine written in Rust.
    s.scheme.runtime_unrooted().front_end_run_word = Some(crate::register_machine());
    s.front_end_compiled = std::env::var_os("FIXPT_FRONT_END_LOWERED").is_none();
    if let Some(l) = crate::SPECULATION_STEP_LIMIT.get() {
        s.speculation_limit = *l;
    }
    // Check mode, before anything is read (`CostPredictions::check`).
    s.checker.predictions.check = crate::CHECK_COST_PREDICTIONS.get().copied();
    s.checker.predictions.fuel = crate::CHECK_COST_FUEL.get().copied();
    Ok(s)
}

/// How the native front end's cache is read back (`TODO.md` §126).
const NATIVE_KEEPING: fixpt_fx26::session::NativeKeeping = fixpt_fx26::session::NATIVE_KEEPING;

pub fn repl(backend: Backend) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let engine = match backend {
        Backend::Ast => "AST engine",
        Backend::Bytecode => "bytecode engine",
    };
    println!("fixpt {} — FX-26, {engine}", env!("CARGO_PKG_VERSION"));
    // Say what runs each form: the machine chooses.
    let machine = crate::CELLULAR_MACHINE_NAME.get().copied().unwrap_or("the cellular machine written in Rust");
    let how = match session.strategy {
        Strategy::Lower => format!("lowered to Scheme and run on the {engine}"),
        Strategy::Evaluate => "run by the evaluator written in FX-26".to_string(),
        Strategy::Cellular if session.native_runner.is_some() => format!(
            "compiled by the compiler written in FX-26, then in the native convention, and run as machine code (where it cannot be yet, on {machine}, saying why)"
        ),
        Strategy::Cellular => format!("compiled to cellular words by the compiler written in FX-26, and run on {machine}"),
    };
    println!("(each form is checked, {how}.");
    println!(" Machine: {}; `fixpt machines` lists the others.", crate::FX26_MACHINE_NAME.get().map(String::as_str).unwrap_or("rs-scheme-vm"));
    match session.strategy {
        Strategy::Lower => println!(" `,help` for commands, `,code` to show the lowered Scheme. ^D leaves.)"),
        Strategy::Cellular => println!(" `,help` for commands, `,code` to show the words each form makes. ^D leaves.)"),
        _ => println!(" `,help` for commands, `,code` to show the lowering to Scheme, which is not what runs. ^D leaves.)"),
    }

    // FX-26 code reads FX-26 input: the eager reader written in FX-26, run
    // compiled with the front end once its licence is checked
    // (`fixpt_fx26::eager`). Without it, the Rust reader.
    let mut eager = match fixpt_fx26::eager::Eager::start(&mut session) {
        Ok(r) => {
            println!("(read as you type by the eager reader written in FX-26; its licence checked)");
            Some(r)
        }
        Err(why) => {
            println!("(the FX-26 eager reader is not used: {why})");
            None
        }
    };
    let mut reader = LineReader::new(".fixpt_fx26_history", SyntaxProfile::FX26);
    let mut show_code = false;
    let shown = showing(&mut session, Showing::default());
    let mut n = 0usize;
    // `--emacs`: where the next form was sent from (`,at`), as a file's name
    // and its line and column, so that its errors are said there.
    let emacs = crate::EMACS.get().copied().unwrap_or(false);
    let mut origin: Option<(String, usize, usize)> = None;
    // A redefinition at another type leaves the definitions that use the
    // name out of date, keeping the old global, until `,rerun-outdated`:
    // so that a load does not run again what it will define again.
    session.set_defer_reruns(true);
    let mut outdated_said = Vec::new();
    // The forms the checker took, as typed, and the files loaded: the
    // program `,verify` verifies.
    let mut program = String::new();
    // The same, each form or file a source of its own, kept where it is in
    // what it came from: the program `,query` asks about.
    let mut sources: Vec<fixpt_fx26::query::Source> = Vec::new();
    loop {
        // Said when what is out of date changes.
        let outdated = session.outdated();
        if outdated != outdated_said && !outdated.is_empty() {
            println!("{}", outdated_line(&outdated));
        }
        outdated_said = outdated;
        reader.set_completions(session.checking(|c| known_names(c)));
        let line = {
            let mut oracle = Oracle { session: &mut session, reader: eager.as_mut() };
            reader.read_with("fx26> ", if emacs { "" } else { "     | " }, &mut oracle, "")
        };
        let text = match line {
            Line::Eof => {
                reader.save();
                return 0;
            }
            Line::Interrupted | Line::Ask { .. } => continue,
            Line::Form(text) => text,
        };
        // `,at FILE LINE COL` (with `--emacs`): the next form is from FILE,
        // starting at LINE and COL.
        if emacs && let Some(arg) = text.trim().strip_prefix(",at ") {
            match parse_origin(arg) {
                Some(o) => origin = Some(o),
                None => println!("; `,at FILE LINE COL`: where the next form was sent from"),
            }
            continue;
        }
        if let Some(ask) = crate::help::parse(&text) {
            session.checking(|c| crate::help::answer(c, &ask));
            continue;
        }
        // `,redefine b|r`: what the next redefinition that would break
        // definitions does, said ahead of it (for input no one is asked).
        if let Some(arg) = text.trim().strip_prefix(",redefine") {
            use fixpt_fx26::session::Redefine;
            session.next_redefine = match arg.trim() {
                "b" | "break" => Some(Redefine::Break),
                "r" | "refuse" => Some(Redefine::Refuse),
                _ => {
                    println!("; `,redefine b|r`: the next redefinition that would break definitions breaks them, or is refused");
                    continue;
                }
            };
            continue;
        }
        // `,list-outdated`: the definitions out of date, and why each is.
        if text.trim() == ",list-outdated" {
            let outdated = session.outdated();
            if outdated.is_empty() {
                println!("; nothing is out of date");
            }
            for (names, since) in outdated {
                println!("; {} uses {}, defined again since at another type", quoted(&names), quoted(&since));
            }
            continue;
        }
        // `,rerun-outdated`: each definition out of date run again.
        if text.trim() == ",rerun-outdated" {
            for (names, out) in session.rerun_outdated() {
                match out {
                    Ok(out) => {
                        print!("{}", out.printed);
                        if let Err(e) = &out.value {
                            println!("; {} failed as it ran again: {e}", quoted(&names));
                        }
                    }
                    Err(e) => println!("; {} stays out of date: {}", quoted(&names), e.message.lines().next().unwrap_or("")),
                }
            }
            outdated_said = Vec::new();
            if session.outdated().is_empty() {
                println!("; nothing is out of date");
            }
            continue;
        }
        // `,dump IMAGE [START]`: the session's heap dumped, as `fixpt dump`
        // dumps a program's, its start START or `main` (`TODO.md` §189).
        if let Some(arg) = text.trim().strip_prefix(",dump")
            && (arg.is_empty() || arg.starts_with(char::is_whitespace))
        {
            match arg.split_whitespace().collect::<Vec<_>>()[..] {
                [image] | [image, _] => {
                    let start = arg.split_whitespace().nth(1).unwrap_or("main");
                    let machine = crate::FX26_MACHINE_NAME.get().map_or("", String::as_str);
                    match session.dump_image(std::path::Path::new(image), start, machine, &[]) {
                        Ok(()) => println!("; dumped to {image}: `fixpt resume {image}` calls `{start}`"),
                        Err(e) => println!("; {e}"),
                    }
                }
                _ => println!("; `,dump IMAGE [START]`: the session's heap dumped to IMAGE, `fixpt resume IMAGE` calling START (`main` if none)"),
            }
            continue;
        }
        // `,inliners NAME`: the globals whose code inlines NAME's calls.
        if let Some(rest) = text.trim().strip_prefix(",inliners") {
            let name = rest.trim();
            match session.inliners(name) {
                Ok(Ok(ns)) if ns.is_empty() => println!("; no global's code inlines `{name}`"),
                Ok(Ok(ns)) => {
                    let ns: Vec<String> = ns.iter().map(|n| format!("`{n}`")).collect();
                    println!("; inlining `{name}`: {}", ns.join(", "));
                    println!(";   (redefined, `{name}` is called by them instead: nothing is compiled again)");
                }
                Ok(Err(why)) => println!("; {why}"),
                Err(e) => eprintln!("; {}", e.message),
            }
            continue;
        }
        // `,time E`: E run as any form is, then how long its code ran, and
        // what the heap did meanwhile.
        let (timing, text) = match text.trim().strip_prefix(",time") {
            Some(e) if e.starts_with(char::is_whitespace) && !e.trim().is_empty() => (true, e.trim().to_string()),
            Some(e) if e.trim().is_empty() => {
                println!("; `,time E`: run E, then say how long it took to check, generate code for and run, and its collections");
                continue;
            }
            _ => (false, text),
        };
        // `,load FILE`: the file's forms run as a file's are (its types
        // declared ahead), each shown as an entry's is; a `load-module` in
        // it is from the file's directory.
        if let Some(arg) = text.trim().strip_prefix(",load")
            && (arg.is_empty() || arg.starts_with(char::is_whitespace))
        {
            let path = arg.trim().trim_matches('"');
            if path.is_empty() {
                println!("; `,load FILE`: run the file's forms here, as `fixpt eval` runs a file");
                continue;
            }
            match std::fs::read_to_string(path) {
                Ok(t) => {
                    let dir = std::path::Path::new(path).parent().map(|d| d.to_path_buf());
                    let outer = std::mem::replace(&mut session.checker.base_dir, dir);
                    if eval_program_in(&mut session, path, &t, false) == 0 {
                        program += &t;
                        program.push('\n');
                        sources.push(fixpt_fx26::query::Source { name: path.to_string(), text: t, base: session.checker.base_dir.clone() });
                    }
                    session.checker.base_dir = outer;
                }
                Err(e) => println!("; cannot read `{path}`: {e}"),
            }
            continue;
        }
        // `,compile-file FILE`: the module file's `.fasl` made beside it
        // (`docs/research/fasl.md`), as `fixpt compile-file` makes it.
        if let Some(arg) = text.trim().strip_prefix(",compile-file")
            && (arg.is_empty() || arg.starts_with(char::is_whitespace))
        {
            let (mut program, mut cellular, mut path) = (false, false, arg.trim());
            loop {
                if let Some(p) = path.strip_prefix("--program") {
                    (program, path) = (true, p.trim());
                } else if let Some(p) = path.strip_prefix("--cellular") {
                    (cellular, path) = (true, p.trim());
                } else {
                    break;
                }
            }
            let path = path.trim_matches('"');
            if path.is_empty() {
                println!("; `,compile-file [--program] [--cellular] FILE`: make the file's `.fasl` beside it, which a load of it (or, a program's, `,load`) reads while it is fresh; its native code kept, or its cellular words alone");
                continue;
            }
            let was = std::mem::replace(&mut session.fasl_cellular, cellular);
            match session.compile_file(path, program) {
                Ok(made) => println!("; compiled `{path}` to `{}`", made.display()),
                Err(e) => println!("; {e}"),
            }
            session.fasl_cellular = was;
            continue;
        }
        // `,query KIND ARG`: the definitions made here that answer it
        // (`fixpt_fx26::query`), each with its type and place.
        if let Some(arg) = text.trim().strip_prefix(",query")
            && (arg.is_empty() || arg.starts_with(char::is_whitespace))
        {
            if arg.trim().is_empty() {
                println!("; `,query KIND ARG`: the definitions made here that answer it:");
                for (u, what) in fixpt_fx26::query::USAGE {
                    println!(";   {u:<28} {what}");
                }
                continue;
            }
            match answer_query(&mut session, &sources, arg) {
                Ok(lines) => lines.iter().for_each(|l| println!("{l}")),
                Err(e) => println!("; {e}"),
            }
            continue;
        }
        // `,verify [NAME …]`: the forms typed so far, compiled with
        // certificates, each word verified (or only those named).
        if let Some(arg) = text.trim().strip_prefix(",verify")
            && (arg.is_empty() || arg.starts_with(char::is_whitespace))
        {
            if program.trim().is_empty() {
                println!("; nothing to verify yet: `,verify` verifies what has been defined here");
                continue;
            }
            let only: Vec<String> = arg.split_whitespace().map(String::from).collect();
            let base = session.checker.base_dir.clone();
            match fixpt_fx26::verifying::report(&mut session.scheme, &program, None, base, &only) {
                Ok((lines, _)) => lines.iter().for_each(|l| println!("; {l}")),
                Err(e) => println!("; {e}"),
            }
            continue;
        }
        // `,pending [clear]`: the entries waiting on types not defined yet.
        if let Some(arg) = text.trim().strip_prefix(",pending") {
            match arg.trim() {
                "" if session.pending.is_empty() => println!("; nothing is pending"),
                "" => println!("{}", pending_line(&mut session)),
                "clear" => {
                    session.pending.clear();
                    println!("; nothing is pending");
                }
                _ => println!("; `,pending` shows the entries waiting on types not defined yet; `,pending clear` drops them"),
            }
            continue;
        }
        // `,native NAME [ARG…]`: NAME's procedure in the native convention.
        if let Some(rest) = text.trim().strip_prefix(",native") {
            native(&mut session, rest, true);
            continue;
        }
        // `,disassemble-asm E`: the same, with each word's machine code as
        // the machine that runs it has it: native code, decoded, or, for
        // the stencil machine, its stencils' Rust source.
        let (asm, text) = match text.trim().strip_prefix(",disassemble-asm") {
            Some(e) => (true, format!(",disassemble {e}")),
            None => (false, text),
        };
        session.scheme.runtime_unrooted().show_machine_code = asm;
        // (In the native convention the procedures are machine code, which
        // it shows, whatever the cellular machine is.)
        if asm && session.strategy != Strategy::Lower && session.native_runner.is_none() {
            let name = crate::CELLULAR_MACHINE_NAME.get().copied().unwrap_or("");
            if crate::CELLULAR_MACHINE_CODE.get().copied().flatten().is_none() {
                println!("; {name} interprets the cells: it has no machine code for a word to show.");
                if name.contains("hand-encoded") {
                    println!(";   `--machine fx-cells-rsjit-cellcc`, `fx-cells-fxjit-cellcc` or `fx-regs-rsjit-cellcc` compiles each word.");
                }
            }
        }
        // `,disassemble E`: E's cellular code, shown, as `disassemble` gives
        // it (lowered to Scheme, there is none).
        let text = match text.trim().strip_prefix(",disassemble") {
            Some(e) if !e.trim().is_empty() && session.strategy == Strategy::Lower => {
                println!("; lowered to Scheme, `{}` is a Scheme procedure, with no cellular code:", e.trim());
                println!(";   `,code` shows a form's lowering; run on another machine (`fixpt machines`) to disassemble.");
                continue;
            }
            Some(e) if !e.trim().is_empty() => {
                shown.borrow_mut().disassembling = true;
                // A polymorphic value projected first, any description
                // standing in for each binder: `proj` compiles to nothing,
                // so the code shown is the same, and it is checked as
                // written. (Its type not known, the error is the form's.)
                match session.checking(|c| c.stand_ins(e.trim())) {
                    Ok((levels, places)) if !levels.is_empty() => {
                        let projected = levels.iter().fold(e.trim().to_string(), |x, ins| format!("(proj {x} {})", ins.join(" ")));
                        println!("; as {projected}: `proj` compiles to nothing");
                        // A place stood in for is made around it.
                        places.iter().rev().fold(format!("(disassemble {projected})"), |x, p| format!("(letrena {p} {x})"))
                    }
                    _ => format!("(disassemble {e})"),
                }
            }
            _ => {
                shown.borrow_mut().disassembling = false;
                text
            }
        };
        // `,step-limit [N|none]`: the limit on a form's steps, shown or set.
        if let Some(arg) = text.trim().strip_prefix(",step-limit") {
            let show = |l: Option<u64>| l.map_or("none".to_string(), |n| n.to_string());
            match arg.trim() {
                "" => println!("; step limit: {}", show(session.step_limit())),
                v => match crate::parse_limit(v) {
                    Some(l) => {
                        session.set_step_limit(l);
                        println!("; step limit: {}", show(l));
                    }
                    None => eprintln!("; `,step-limit` takes a count of steps, or none"),
                },
            }
            continue;
        }
        match text.trim() {
            "" => continue,
            ",code" => {
                show_code = !show_code;
                shown.borrow_mut().show_code = show_code;
                let what = if session.strategy == Strategy::Cellular { "cellular words" } else { "lowered Scheme" };
                session.show_words = show_code && session.strategy == Strategy::Cellular;
                println!("; {what}: {}", if show_code { "on" } else { "off" });
                continue;
            }
            ",quit" => {
                reader.save();
                return 0;
            }
            _ => {}
        }
        n += 1;
        // Sent from a file (`,at`): read where it stands there, so that
        // each position in it is the file's.
        let (name, text) = match origin.take() {
            Some((file, line, col)) => (file, format!("{}{}{text}", "\n".repeat(line - 1), " ".repeat(col - 1))),
            None => (format!("<fx26:{n}>"), text),
        };
        let forms = match session.read_entry(&name, &text) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("read error: {}", located_in(&session, &name, &text, &e));
                continue;
            }
        };
        // An entry of types naming types not defined yet waits for them; the
        // one that supplies the last runs with every entry waiting.
        use fixpt_fx26::session::Consider;
        match session.consider(&forms) {
            Consider::Pends(_) => {
                session.hold(&forms);
                println!("{}", pending_line(&mut session));
                continue;
            }
            Consider::Completes(names) => {
                complete_pending(&mut session, &forms, &names, &name, &text);
                continue;
            }
            Consider::Run => {}
        }
        // The place of the form before: the definitions a use of a macro
        // makes are each at the use's (`Macros::expand_top`), its text one.
        let mut last = None;
        // Where in the entry the first form the checker refused starts, if
        // one was: `,verify`'s program takes the entry's text up to it.
        let mut refused_at: Option<usize> = None;
        for form in &forms {
            if let Some(lines) = session.checking(|c| answer_hole(c, form)) {
                for l in lines {
                    println!("{l}");
                }
                continue;
            }
            let before = timing.then(|| GcStats::start_form(&mut session));
            let ran = session.run_each(form);
            say_fasl_notes(&mut session);
            // A form that left the terminal raw, done or failed, leaves the
            // REPL's own as it was (`TODO.md` §95).
            let _ = fixpt_runtime::tty::restore();
            if let Some(b) = before {
                GcStats::of(&mut session).form_since(&b);
                GcStats::end_form(&mut session, &b);
            }
            if ran.is_err() && refused_at.is_none() {
                refused_at = Some(form.span().start as usize - session.entry_start(form.span()));
            }
            if ran.is_ok() && last.replace(form.span()) != Some(form.span()) {
                // What comes before it in its entry blank, so that its places
                // are its own there.
                // In characters, as spans are (`fixpt_fx26::chars`).
                let entry = session.entry_start(form.span());
                let start = form.span().start as usize - entry;
                let before: String = text.chars().take(start).map(|c| if c == '\n' { c } else { ' ' }).collect();
                let own = before + session.session_text_at(form.span());
                sources.push(fixpt_fx26::query::Source { name: name.clone(), text: own, base: session.checker.base_dir.clone() });
            }
            match ran {
                // A top-level `include`'s forms, each shown as it ran.
                Ok(outs) => {
                    for out in outs {
                        shadowing_said(&session, &out.top);
                    }
                }
                Err(e) => {
                    shown.borrow_mut().announced = false;
                    eprintln!("{}", located_in(&session, &name, &text, &e));
                    if let Some(note) = pending_note(&mut session, &e.message) {
                        eprintln!("{note}");
                    }
                }
            }
        }
        // `,verify`'s program: the entry as written, up to a form refused,
        // so that what made no form (a `define-syntax`) is in it too
        // (`TODO.md` §216).
        let kept: String = match refused_at {
            None => text.clone(),
            Some(k) => text.chars().take(k).collect(),
        };
        if !kept.trim().is_empty() {
            program += &kept;
            program.push('\n');
        }
        // What this entry defined may be what the entries waiting lacked.
        if !session.pending.is_empty() && session.awaiting().is_empty() {
            let names: Vec<String> = session.pending.iter().flat_map(|p| p.defines.clone()).collect();
            complete_pending(&mut session, &[], &names, &name, &text);
        }
    }
}

/// The entries waiting, and what for, as a line.
fn pending_line(session: &mut Fx26Session) -> String {
    let quote = |ns: &[String]| ns.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
    let defines: Vec<String> = session.pending.iter().flat_map(|p| p.defines.clone()).collect();
    format!("; pending: {}, awaiting definitions of: {}", quote(&defines), quote(&session.awaiting()))
}

/// For a refusal that names something an entry waiting defines: that it
/// is waiting, and for what.
fn pending_note(session: &mut Fx26Session, message: &str) -> Option<String> {
    let first = message.lines().next().unwrap_or("");
    let waiting = session.pending.iter().flat_map(|p| p.defines.clone()).find(|d| first.contains(&format!("`{d}`")))?;
    let awaiting: Vec<String> = session.awaiting().iter().map(|n| format!("`{n}`")).collect();
    Some(format!("  `{waiting}` is pending, awaiting definitions of: {}", awaiting.join(", ")))
}

/// The entries waiting, with `forms`, run now that nothing is missing.
/// Each shown as it ran (`Showing`).
fn complete_pending(session: &mut Fx26Session, forms: &[Form], names: &[String], name: &str, text: &str) {
    match session.complete(forms) {
        Ok(outs) => {
            for o in outs {
                if let Err(e) = o {
                    eprintln!("{}", located_in(session, name, text, &e));
                }
            }
            let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
            println!("; no longer pending: {}", names.join(", "));
        }
        Err(e) => eprintln!("{}", located_in(session, name, text, &e)),
    }
}

/// Names as messages show them: `a`, `b`.
fn quoted(names: &[String]) -> String {
    names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
}

/// What is out of date, said in one line.
fn outdated_line(outdated: &[(Vec<String>, Vec<String>)]) -> String {
    let names: Vec<String> = outdated.iter().flat_map(|(ns, _)| ns.clone()).collect();
    let n = names.len();
    let shown = if n <= 6 { quoted(&names) } else { format!("{}, …", quoted(&names[..5])) };
    format!("; out of date ({n}), using what was defined again: {shown}; `,rerun-outdated` runs them again")
}

/// A redefinition that would break definitions, asked about at a terminal
/// (`Fx26Session::redefine`); anywhere else, `b`, as the session does with
/// no one to ask.
fn ask_redefine(q: &fixpt_fx26::session::Redefinition) -> fixpt_fx26::session::Redefine {
    use fixpt_fx26::session::Redefine;
    use std::io::{BufRead, IsTerminal, Write};
    if !std::io::stdin().is_terminal() {
        return Redefine::Break;
    }
    let names: Vec<String> = q.names.iter().map(|n| format!("`{n}`")).collect();
    println!("; redefining {} breaks what uses it as it was:", names.join(", "));
    for (n, why) in &q.breaking {
        println!(";   {n}: {why}");
    }
    if !q.rerun.is_empty() {
        println!("; and runs again, as they still check: {}", q.rerun.join(", "));
    }
    println!("; [b]reak them: unusable until you define them again (the default)");
    println!("; [r]efuse this redefinition: nothing changes");
    println!(";   (to keep an old value, bind it: `(define d (let ((g g)) …))`)");
    print!("; which? [b] ");
    let _ = std::io::stdout().flush();
    let mut line = String::new();
    let _ = std::io::stdin().lock().read_line(&mut line);
    match line.trim() {
        "r" | "refuse" => Redefine::Refuse,
        _ => Redefine::Break,
    }
}

/// Run every form of `files` in one session, printing only what the program
/// prints. The first error, static or dynamic, stops it.
/// The status a program's run ends with when it fails (`TODO.md` §84):
/// what `exit` asked for, if it did; else 70, `EX_SOFTWARE`, the failure
/// said on the standard error.
fn failed_status(session: &mut Fx26Session, message: impl FnOnce() -> String) -> i32 {
    if let Some(status) = exited(session) {
        return status;
    }
    eprintln!("fixpt: {}", message());
    70
}

/// The status the program's `exit` asked for, if it called it.
fn exited(session: &mut Fx26Session) -> Option<i32> {
    session.scheme.runtime_unrooted().world.exit
}

/// `fixpt run`: each file's forms, in one session; then, if the program
/// defines `main`, a call of it (`TODO.md` §84). What follows `--` is the
/// program's own arguments, which `args` gives. The status is `main`'s
/// result's low byte if that is an integer, else 0; 70 if the run fails
/// (`failed_status`); `exit`'s, if it is called; 1 if a file cannot be
/// read or the program is refused. With `FIXPT_GC_SUMMARY`, what the heap
/// did, at its end, as `eval_program` says it.
/// `--cost-predictions`, if given, on program `text` named `name`: each site
/// with no cost prediction listed on stderr, with their count; under
/// `strict`, an error each, and 1 to exit with if there is one. Nothing
/// without the flag.
pub fn cost_prediction_lint(name: &str, text: &str) -> Result<(), i32> {
    use fixpt_fx26::predict_lint::LintMode;
    let Some(&mode) = crate::COST_PREDICTIONS.get() else { return Ok(()) };
    let mut c = fixpt_fx26::Checker::new();
    let missing = match c.missing_cost_predictions(FileId(0), text) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("fixpt: {}", located(name, text, &e));
            return Err(1);
        }
    };
    let error = if mode == LintMode::Strict { "fixpt: " } else { "" };
    for e in &missing {
        eprintln!("{error}{}", located(name, text, e));
    }
    let n = missing.len();
    let sites = if n == 1 { "site" } else { "sites" };
    eprintln!("{name}: {n} {sites} without a cost prediction");
    if mode == LintMode::Strict && n > 0 { Err(1) } else { Ok(()) }
}

pub fn run_files(backend: Backend, files: &[String]) -> i32 {
    let (files, args) = match files.iter().position(|a| a == "--") {
        Some(i) => (&files[..i], &files[i + 1..]),
        None => (files, &[][..]),
    };
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let report = std::env::var_os("FIXPT_GC_SUMMARY").is_some() || std::env::var_os("FIXPT_GC_REPORT").is_some();
    let before = GcStats::of(&mut session);
    let code = run_files_in(&mut session, files, args);
    cost_summary(&mut session);
    if report {
        GcStats::of(&mut session).since(&before);
    }
    code
}

/// What the loads just checked found of `.fasl`s and did not use, said
/// (`Checker::fasl_notes`), as Larceny's `require` warns of a stale one.
fn say_fasl_notes(session: &mut Fx26Session) {
    for note in session.checker.fasl_notes.drain(..) {
        eprintln!("fixpt: {note}");
    }
}

/// `fixpt compile-file FILE…`: each module file's `.fasl` made beside it
/// (`Fx26Session::compile_file`), in one session, in order.
pub fn compile_files(backend: Backend, files: &[String]) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    // `--program` and `--cellular`, in either order, before the files.
    let flags = files.iter().take_while(|f| *f == "--program" || *f == "--cellular").count();
    let program = files[..flags].iter().any(|f| f == "--program");
    session.fasl_cellular = files[..flags].iter().any(|f| f == "--cellular");
    for f in &files[flags..] {
        match session.compile_file(f, program) {
            Ok(made) => println!("; compiled `{f}` to `{}`", made.display()),
            Err(e) => {
                eprintln!("fixpt compile-file: {e}");
                return 1;
            }
        }
        say_fasl_notes(&mut session);
    }
    0
}

/// `fixpt dump IMAGE FILE…` (`TODO.md` §189): the files, one program,
/// checked and compiled by the front end written in FX-26 alone, its
/// top-level forms run, and the heap dumped to IMAGE, `main` its start
/// (`Fx26Session::dump_image`). Files from one directory: the program's
/// loads are from the first's. Keyed by no file, an application that
/// outlives its sources; or, if `check_sources`, by every file the load
/// read, so that a change to one makes it stale.
pub fn dump_files(backend: Backend, image: &str, files: &[String], machine: &str, check_sources: bool) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    if crate::STEP_LIMIT.get().is_none() {
        session.set_step_limit(None);
    }
    // What the dump is keyed by, if its sources are to be checked: the
    // files given, and every file their load reads.
    if check_sources {
        fixpt_fx26::reads::log_begin();
    }
    let mut sources = Vec::new();
    for f in files {
        match std::fs::read_to_string(f) {
            Ok(t) => sources.push((canonical(f), t)),
            Err(e) => {
                eprintln!("fixpt: cannot read {f}: {e}");
                return 1;
            }
        }
    }
    let joined: String = sources.iter().map(|(_, t)| format!("{t}\n")).collect();
    session.checker.base_dir = files.first().and_then(|f| std::path::Path::new(f).parent().map(|d| d.to_path_buf()));
    match session.compile_with_own_compiler_showing(&joined, false) {
        Ok((out, _)) if out.starts_with("!!") => {
            eprintln!("fixpt: {}", out.trim_start_matches("!! "));
            return 1;
        }
        Ok(_) => {}
        Err(e) => {
            eprintln!("fixpt: {}", e.message);
            return 1;
        }
    }
    let keyed = if check_sources { &sources[..] } else { &[][..] };
    match session.dump_image(std::path::Path::new(image), "main", machine, keyed) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("fixpt dump: {e}");
            1
        }
    }
}

/// File `f`'s path, made absolute, as a dump keeps it.
fn canonical(f: &str) -> String {
    std::fs::canonicalize(f).map_or_else(|_| f.to_string(), |p| p.display().to_string())
}

/// `fixpt resume IMAGE [FILE…] -- ARG…` (`TODO.md` §189): the program
/// dumped to IMAGE (`dump_files`, or its own `dump-heap!`), the files
/// checked and run as more of it, and its start called with the
/// arguments, as `fixpt run` calls `main`; refused if IMAGE was dumped by
/// another build, on another machine, or, dumped by `fixpt dump
/// --check-sources`, if a file its load read (those given, and those they
/// load or include) has changed since.

pub fn resume(backend: Backend, image: &str, files: &[String], args: &[String], machine: &str) -> i32 {
    let bytes = match fixpt_heap::Mapped::open(std::path::Path::new(image)) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("fixpt resume: cannot read {image}: {e}");
            return 1;
        }
    };
    let (key, paths) = match fixpt_fx26::session::dump_header(bytes.get(..).unwrap_or(&[])) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("fixpt resume: {image}: {e}");
            return 1;
        }
    };
    // Each file its load read, as it is now: one changed, made, or gone
    // since makes it stale.
    if fixpt_fx26::session::dump_key(machine, &fixpt_fx26::session::dump_files_now(&paths)) != key {
        eprintln!("fixpt resume: {image} is stale (a file its load read changed, or it was dumped on another machine): dump it again");
        return 1;
    }
    drop(bytes);
    fixpt_fx26::session::resume_from(std::path::Path::new(image));
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    session.scheme.runtime_unrooted().world.args = args.to_vec();
    if crate::STEP_LIMIT.get().is_none() {
        session.set_step_limit(None);
    }
    let mut more = Vec::new();
    for f in files {
        match std::fs::read_to_string(f) {
            Ok(t) => more.push((f.clone(), t)),
            Err(e) => {
                eprintln!("fixpt resume: cannot read {f}: {e}");
                return 1;
            }
        }
    }
    match session.resumed_start(&more) {
        Ok(v) => v.trim().parse::<i128>().map_or(0, |n| n.rem_euclid(256) as i32),
        Err(e) => exited(&mut session).unwrap_or_else(|| {
            eprintln!("fixpt resume: {e}");
            1
        }),
    }
}

/// What a form of a program run printed (`fixpt run`): its notes, the
/// lines that begin `; ` (what runs as cellular code, what was defined
/// again), to standard error, so that standard output is the program's
/// own (Heist's `fixpt-inlined-member-extract.md`); the rest, a top-level
/// expression's value, to standard output. The REPL shows both inline.
fn print_run(printed: &str) {
    for line in printed.split_inclusive('\n') {
        if line.starts_with("; ") {
            eprint!("{line}");
        } else {
            print!("{line}");
        }
    }
}

/// `run_files`, in `session`: the files, then `main`.
fn run_files_in(session: &mut Fx26Session, files: &[String], args: &[String]) -> i32 {
    session.scheme.runtime_unrooted().world.args = args.to_vec();
    // A program run whole has no budget, as the REPL's forms do, unless
    // one is asked for (`TODO.md` §84): it ends when it ends.
    if crate::STEP_LIMIT.get().is_none() {
        session.set_step_limit(None);
    }
    if let Err(code) = load_files_in(session, files) {
        return code;
    }
    let main = session.checker.interner.intern("main");
    if session.checker.global_type(main).is_none() {
        return 0;
    }
    let call = match session.checking(|c| c.read_in(FileId(0), "(main)")) {
        Ok(forms) => forms,
        Err(e) => {
            eprintln!("fixpt: {}", e.message);
            return 1;
        }
    };
    match session.run(&call[0]) {
        Ok(out) => {
            print_run(&out.printed);
            match out.value {
                Ok(v) => v.and_then(|v| v.trim().parse::<i128>().ok()).map_or(0, |n| n.rem_euclid(256) as i32),
                Err(e) => failed_status(session, || e),
            }
        }
        Err(e) => exited(session).unwrap_or_else(|| {
            eprintln!("fixpt: `main`: {}", e.message);
            1
        }),
    }
}

/// The files run in `session`, in order, as `fixpt run` runs them, but
/// not `main`: an `Err` of the status if one fails.
fn load_files_in(session: &mut Fx26Session, files: &[String]) -> Result<(), i32> {
    // A dump the program makes of itself (`dump-heap!`) is keyed by the
    // machine, and by no file: it outlives its sources, as `fixpt dump`'s
    // does unless told to check them.
    session.dump_sources(crate::FX26_MACHINE_NAME.get().map_or("", String::as_str), Vec::new());
    for f in files {
        let text = match std::fs::read_to_string(f) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("fixpt: cannot read {f}: {e}");
                return Err(1);
            }
        };
        // A load's path is from the directory of the file it is in, as
        // `fixpt eval`'s and `,load`'s are: from its reading on, for an
        // `import-with-syntax` is read as its forms are (Heist's report,
        // 2026-11-18: read from the working directory).
        let dir = std::path::Path::new(f).parent().map(|d| d.to_path_buf());
        // Staged code's loads are from the program's directory too, until it
        // says otherwise (`stage-directory!`).
        session.scheme.runtime_unrooted().stage_dir = dir.clone().filter(|d| !d.as_os_str().is_empty());
        let outer = std::mem::replace(&mut session.checker.base_dir, dir);
        cost_places(session, f, &text);
        let forms = match session.read_program(FileId(0), &text) {
            Ok(forms) => forms,
            Err(e) => {
                session.checker.base_dir = outer;
                eprintln!("fixpt: read error: {}", located(f, &text, &e));
                return Err(1);
            }
        };
        // A file is a whole program: its definitions may come in any order.
        warn_types_again(session, f, &text, &forms);
        warn_bare_labels(f, &text);
        let path = canonical(f);
        session.source_file = Some(std::rc::Rc::new((path, text.clone())));
        session.program_file = Some(std::path::PathBuf::from(f));
        let ran = session.run_forms(&forms);
        session.program_file = None;
        say_fasl_notes(session);
        session.checker.base_dir = outer;
        let outs = match ran {
            Ok(outs) => outs,
            Err(e) => {
                eprintln!("fixpt: {}", located(f, &text, &e));
                return Err(1);
            }
        };
        for out in outs {
            match out {
                Ok(out) => {
                    print_run(&out.printed);
                    if let Err(e) = out.value {
                        return Err(failed_status(session, || e));
                    }
                }
                Err(e) => {
                    if let Some(status) = exited(session) {
                        return Err(status);
                    }
                    eprintln!("fixpt: {}", located(f, &text, &e));
                    return Err(1);
                }
            }
        }
    }
    Ok(())
}

/// `fixpt disassemble FILE… -- NAME…`: the files run as `fixpt run` runs
/// them, but not `main`; then each NAME's code shown: `native`, its
/// procedure in the native convention, as `,native NAME` shows it; else
/// its cellular code with each word's machine code, as `,disassemble-asm
/// NAME` does. 1 if a file fails, or a NAME cannot be shown.
pub fn disassemble_files(backend: Backend, files: &[String], names: &[String], native_code: bool) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    if crate::STEP_LIMIT.get().is_none() {
        session.set_step_limit(None);
    }
    // Only the cellular machines compile what is shown.
    if session.strategy != Strategy::Cellular {
        let machine = crate::FX26_MACHINE_NAME.get().map_or("", String::as_str);
        eprintln!("fixpt disassemble: {machine} has no compiled code to show: run on another machine (`fixpt machines`)");
        return 1;
    }
    if let Err(code) = load_files_in(&mut session, files) {
        return code;
    }
    let mut status = 0;
    for name in names {
        let shown = if native_code { native(&mut session, name, false) } else { cellular_listing(&mut session, name) };
        if !shown {
            status = 1;
        }
    }
    status
}

/// `,disassemble-asm NAME`'s listing of a global, printed: whether it was.
fn cellular_listing(session: &mut Fx26Session, name: &str) -> bool {
    if crate::CELLULAR_MACHINE_CODE.get().copied().flatten().is_none() && session.native_runner.is_none() {
        let machine = crate::CELLULAR_MACHINE_NAME.get().copied().unwrap_or("");
        eprintln!("fixpt disassemble: {machine} interprets the cells: it has no machine code to show (`--machine fx-cells-rsjit-cellcc` compiles each word)");
        return false;
    }
    session.scheme.runtime_unrooted().show_machine_code = true;
    let form = match session.checking(|c| c.read_in(FileId(0), &format!("(disassemble {name})"))) {
        Ok(forms) => forms,
        Err(e) => {
            eprintln!("fixpt: {}", e.message);
            return false;
        }
    };
    match session.run(&form[0]).map(|out| out.value) {
        Ok(Ok(Some(v))) => {
            print!("{}", unwrite_string(&v).unwrap_or_else(|| format!("{v}\n")));
            true
        }
        Ok(Ok(None)) => false,
        Ok(Err(e)) => {
            eprintln!("fixpt: `{name}`: {e}");
            false
        }
        Err(e) => {
            eprintln!("fixpt: `{name}`: {}", e.message);
            false
        }
    }
}

/// `fixpt query FILE… -- QUERY`: the program in the files checked, in
/// order, as `fixpt run` checks them, and the definitions that answer QUERY
/// (`fixpt_fx26::query`); 1 if it cannot be asked.
pub fn query_files(backend: Backend, paths: &[String], query: &str) -> i32 {
    let mut sources = Vec::new();
    for path in paths {
        match std::fs::read_to_string(path) {
            Ok(text) => {
                let base = std::path::Path::new(path).parent().map(|d| d.to_path_buf());
                sources.push(fixpt_fx26::query::Source { name: path.clone(), text, base });
            }
            Err(e) => {
                eprintln!("fixpt: cannot read {path}: {e}");
                return 1;
            }
        }
    }
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    match answer_query(&mut session, &sources, query) {
        Ok(lines) => {
            lines.iter().for_each(|l| println!("{l}"));
            0
        }
        Err(e) => {
            eprintln!("fixpt: {e}");
            1
        }
    }
}

/// `query` asked of `sources`, checked again as `session`'s checker is
/// set: a line for each answer, definite ones first, or a line saying
/// there are none.
fn answer_query(session: &mut Fx26Session, sources: &[fixpt_fx26::query::Source], query: &str) -> Result<Vec<String>, String> {
    let (q, around) = fixpt_fx26::query::parse(query)?;
    let hits = session.fresh(|c| fixpt_fx26::query::load(c, sources)?.answer(&q, around.as_deref()))?;
    if hits.is_empty() {
        return Ok(vec![format!("; no definition answers `{}`", query.trim())]);
    }
    let mut out = Vec::new();
    let (mut said_may, mut said_site, mut said_local) = (false, false, false);
    for h in hits {
        if h.local && !said_local {
            out.push(format!("; and local names in scope around {}:", around.as_deref().unwrap_or("")));
            said_local = true;
        } else if h.site && !said_site {
            out.push("; and local names bound to one instantiated so:".to_string());
            said_site = true;
        } else if h.may && !said_may && !h.site && !h.local {
            out.push("; and may, once instantiated:".to_string());
            said_may = true;
        }
        let may = if h.may && h.local { " (may, once instantiated)" } else { "" };
        out.push(format!("{} : {}  ; {}{may}", h.name, h.ty, h.place));
    }
    Ok(out)
}

/// A command's INPUT, its arguments: a file, if there is one at the one
/// argument's path; the standard input, if that is `-`; or else the text
/// of the arguments, joined. Its name for messages, and its text.
pub fn input(args: &[String]) -> Result<(String, String), String> {
    match args {
        [a] if a == "-" => {
            let mut text = String::new();
            std::io::Read::read_to_string(&mut std::io::stdin(), &mut text).map_err(|e| format!("cannot read the standard input: {e}"))?;
            Ok(("<stdin>".to_string(), text))
        }
        [a] if std::path::Path::new(a).is_file() => {
            std::fs::read_to_string(a).map(|t| (a.clone(), t)).map_err(|e| format!("cannot read {a}: {e}"))
        }
        _ => Ok(("<argument>".to_string(), args.join(" "))),
    }
}

/// `fixpt check`: both checkers on a program, each form's type and effect;
/// said once where they agree, both where they do not (and then 1).
/// `fixpt verify`: the program's words verified against their
/// certificates (`fixpt_fx26::verifying`), or only those `only` names.
pub fn verify(backend: Backend, name: &str, text: &str, only: &[String]) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let base = std::path::Path::new(name).parent().map(|d| d.to_path_buf());
    // A program given as text, not a file, has no name to say places by.
    let file = std::path::Path::new(name).is_file().then_some(name);
    match fixpt_fx26::verifying::report(&mut session.scheme, text, file, base, only) {
        Ok((lines, all)) => {
            for l in lines {
                println!("{l}");
            }
            if all { 0 } else { 1 }
        }
        Err(e) => {
            eprintln!("fixpt verify: {e}");
            1
        }
    }
}

/// `fixpt test`: the program run, then its specified procedures and
/// harnesses tested on drawn inputs (`fixpt_fx26::spec_tests`).
pub fn test(backend: Backend, name: &str, text: &str, runs: usize) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    session.checker.base_dir = std::path::Path::new(name).parent().map(|d| d.to_path_buf());
    let tested = match fixpt_fx26::spec_tests::test_program(&mut session, text, runs) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("fixpt test: {e}");
            return 1;
        }
    };
    let mut found = false;
    for t in &tested {
        if t.expression {
            match (&t.counterexample, &t.failure) {
                (Some(c), _) => {
                    found = true;
                    println!("{}: a counterexample: {c}", t.name);
                }
                (None, Some(f)) => println!("{}: {f}", t.name),
                (None, None) => {}
            }
            continue;
        }
        let taken = t.runs - t.passed_over - t.unfinished;
        let mut line = format!("{}: {} inputs, {taken} taken", t.name, t.runs);
        if t.unfinished > 0 {
            line += &format!(", {} not finished", t.unfinished);
        }
        match (&t.counterexample, &t.failure) {
            (Some(c), _) => {
                found = true;
                line += &format!("; a counterexample: {c}");
            }
            (None, Some(f)) => line += &format!("; {f}"),
            (None, None) => line += "; no counterexample",
        }
        println!("{line}");
    }
    if tested.is_empty() {
        println!("; nothing to test: no procedure with a specification, nor a harness");
    }
    i32::from(found)
}

pub fn check(backend: Backend, name: &str, text: &str, module: bool) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    // A `load-module`'s path is from the file's directory, as `eval`'s is.
    session.checker.base_dir = std::path::Path::new(name).parent().map(|d| d.to_path_buf());
    // A module file (Heist's should-work note, entry 24): one headed
    // `module-parameters`, which no program is, or any with `--module`,
    // checked as a `load-module` of it checks it, its globals the module's
    // own, fixed, not a program's, which a later definition may change.
    // What is said is the type its load has.
    let module = module || headed_module(text);
    let loaded;
    let (name, text) = if module {
        let Some(file) = std::path::Path::new(name).file_name().filter(|_| std::path::Path::new(name).is_file()) else {
            eprintln!("fixpt check: a module file is a file: `{name}` is none");
            return 2;
        };
        let file = file.to_string_lossy().replace('\\', "\\\\").replace('"', "\\\"");
        println!("; {name}, checked as a module file");
        loaded = format!("(load-module \"{file}\")");
        (name, loaded.as_str())
    } else {
        (name, text)
    };
    let (fx26, rust) = match fixpt_fx26::compare::both_checkers(&mut session, text) {
        Ok(both) => both,
        Err(e) => {
            eprintln!("fixpt: the FX-26 front end: {}", located(name, text, &e));
            return 1;
        }
    };
    let say = |r: &fixpt_fx26::syn::Checked26, who: &str| match r {
        Ok(lines) => lines.iter().for_each(|l| println!("{who}{l}")),
        Err(e) => println!("{who}! {}", located(name, text, e)),
    };
    let same = match (&fx26, &rust) {
        (Ok(a), Ok(b)) => a == b,
        (Err(a), Err(b)) => fixpt_fx26::compare::same_error(a, b),
        _ => false,
    };
    // A file of definitions alone refused for reading a global, which as a
    // module file's it would not, may mean it so: say how to check it so.
    let reads_global = |r: &fixpt_fx26::syn::Checked26| matches!(r, Err(e) if e.message.contains("(globals "));
    let hint = || {
        if !module && reads_global(&fx26) && std::path::Path::new(name).is_file() && definitions_alone(text) {
            println!("; checked as a program, whose globals a later definition may change: `fixpt check --module {name}` checks it as a module file");
        }
    };
    if same {
        say(&fx26, "");
        println!("; both checkers agree");
        if fx26.is_err() {
            hint();
        }
        i32::from(fx26.is_err())
    } else {
        say(&fx26, "FX-26: ");
        say(&rust, "Rust:  ");
        println!("; the checkers disagree");
        1
    }
}

/// Whether `text`'s first form is `(module-parameters …)`: a module file's
/// header, which begins no program.
fn headed_module(text: &str) -> bool {
    let mut interner = fixpt_read::Interner::new();
    let first = fixpt_read::Reader::new(text, fixpt_read::FileId(0), fixpt_read::SyntaxProfile::FX26, &mut interner).read();
    match first {
        Ok(Some(fixpt_read::Syntax { datum: fixpt_read::Datum::List { items, .. }, .. })) => {
            matches!(items.first().map(|h| &h.datum), Some(fixpt_read::Datum::Symbol(s)) if interner.name(*s) == "module-parameters")
        }
        _ => false,
    }
}

/// Whether `text`'s forms are definitions alone, and comments: no
/// expression, as a module file's items may be.
fn definitions_alone(text: &str) -> bool {
    let mut interner = fixpt_read::Interner::new();
    let Ok(forms) = fixpt_read::Reader::new(text, fixpt_read::FileId(0), fixpt_read::SyntaxProfile::FX26, &mut interner).read_all() else { return false };
    let item = |s: &fixpt_read::Syntax| match &s.datum {
        fixpt_read::Datum::Str(_) => true,
        fixpt_read::Datum::List { items, .. } => match items.first().map(|h| &h.datum) {
            Some(fixpt_read::Datum::Symbol(h)) => {
                let h = interner.name(*h);
                h.starts_with("define") || matches!(h, "hide" | "import" | "include" | "import-with-syntax" | "begin-for-syntax")
            }
            _ => false,
        },
        _ => false,
    };
    !forms.is_empty() && forms.iter().all(item)
}

/// `fixpt check --reps`: each name the program defines, in order, with its
/// type's rep as the Rust checker exports it (`NAME HEX`, the binary form
/// in lowercase hexadecimal, or with `text` the readable form), or `NAME
/// declined`; then, where the FX-26 checker's rep of the name's latest
/// definition is another, `NAME differs REP` (kayak's request,
/// `docs/fx26.md`). A form refused ends them, said on the standard error,
/// and then 1.
pub fn check_reps(backend: Backend, name: &str, text: &str, readable: bool) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    session.checker.base_dir = std::path::Path::new(name).parent().map(|d| d.to_path_buf());
    // The FX-26 checker's, if it takes the whole program, told of the
    // `include`s as `both_checkers` tells it.
    let (rust, refused) = session.fresh(|mut c| {
        let reps = fixpt_fx26::compare::rust_reps(&mut c, text);
        fixpt_fx26::compare::tell_front_end(&mut c, text);
        reps
    });
    let ours = match session.check_with_own_checker(text) {
        Ok(Ok(_)) => session.own_checked_reps().unwrap_or_default(),
        _ => Vec::new(),
    };
    let show = |b: &[u8]| {
        if readable {
            fixpt_reps::binary::decode(b, true).map(|r| fixpt_reps::text::write(&r)).unwrap_or_else(|e| format!("unreadable: {e}"))
        } else {
            b.iter().map(|x| format!("{x:02x}")).collect()
        }
    };
    for (i, (n, rep)) in rust.iter().enumerate() {
        match rep {
            Some(b) => println!("{n} {}", show(b)),
            None => println!("{n} declined"),
        }
        // The FX-26 checker's is of the name's latest definition only.
        let latest = !rust[i + 1..].iter().any(|(m, _)| m == n);
        if let Some((_, theirs)) = ours.iter().rev().find(|(m, _)| m == n).filter(|_| latest) {
            if rep.as_ref() != Some(theirs) {
                println!("{n} differs {}", show(theirs));
            }
        }
    }
    match refused {
        Some(e) => {
            eprintln!("fixpt: {}", located(name, text, &e));
            1
        }
        None => 0,
    }
}

/// `fixpt compile`: both compilers on a program, with register code; the
/// code the FX-26 one made, and whether the Rust one made the same (both,
/// if not, and then 1). With `full` (`--full-literals`), every literal in
/// full, in a form read back exactly (`docs/fx26.md`, "The compile
/// listing's literals").
pub fn compile(backend: Backend, name: &str, text: &str, full: bool) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    session.checker.base_dir = std::path::Path::new(name).parent().map(|d| d.to_path_buf());
    let (fx26, rust, declined) = match fixpt_fx26::compare::both_compilers_declining(&mut session, text, full) {
        Ok(both) => both,
        Err(e) => {
            eprintln!("fixpt: {}", located(name, text, &e));
            return 1;
        }
    };
    print!("{declined}");
    match (&fx26, &rust) {
        (Ok(a), Ok(b)) if a == b => {
            print!("{a}");
            println!("; both compilers made this");
            0
        }
        (Err(a), Err(b)) if a == b => {
            println!("! {a}");
            println!("; both compilers refuse it");
            1
        }
        _ => {
            for (who, r) in [("FX-26", &fx26), ("Rust", &rust)] {
                println!("; the {who} compiler:");
                match r {
                    Ok(code) => print!("{code}"),
                    Err(e) => println!("! {e}"),
                }
            }
            println!("; the compilers disagree");
            1
        }
    }
}

/// `fixpt eval` of a file: the whole program (definitions in any order),
/// each form's value and type; or, `raw`, only the last form's value, a
/// string, its characters exactly (`fixpt eval --raw`).
pub fn eval_program(backend: Backend, name: &str, text: &str, raw: bool) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    // `FIXPT_GC_SUMMARY` (or its older name, `FIXPT_GC_REPORT`): what the
    // heap did while the program ran, at its end.
    let report = std::env::var_os("FIXPT_GC_SUMMARY").is_some() || std::env::var_os("FIXPT_GC_REPORT").is_some();
    // A `load-module`'s relative path is from the program's directory.
    session.checker.base_dir = std::path::Path::new(name).parent().map(|d| d.to_path_buf());
    let before = GcStats::of(&mut session);
    let code = eval_program_in(&mut session, name, text, raw);
    cost_summary(&mut session);
    if report {
        GcStats::of(&mut session).since(&before);
    }
    code
}

/// What the heap has done, for `FIXPT_GC_REPORT` and `,time`.
struct GcStats {
    time: std::time::Instant,
    run: u64,
    compile: u64,
    major: u64,
    minor: u64,
    nanos: u64,
    minor_nanos: u64,
    allocated: u64,
    copied: u64,
    minor_copied: u64,
    peak: u64,
    max_major: u64,
    max_minor: u64,
}

impl GcStats {
    fn of(s: &mut Fx26Session) -> GcStats {
        let rt = s.scheme.runtime_unrooted();
        let (run, compile) = (rt.run_nanos, rt.compile_nanos);
        let h = &rt.heap;
        GcStats {
            time: std::time::Instant::now(),
            run,
            compile,
            major: h.gc_count,
            minor: h.minor_count,
            nanos: h.gc_nanos,
            minor_nanos: h.minor_nanos,
            allocated: h.allocated(),
            copied: h.words_copied,
            minor_copied: h.minor_words_copied,
            peak: h.peak_words,
            max_major: h.max_major_nanos,
            max_minor: h.max_minor_nanos,
        }
    }

    /// Before a form `,time` runs: the longest pauses and the peak, kept
    /// for the session, start again from nothing, so that they are the
    /// form's own; `b.max_*` and `b.peak` keep the session's.
    fn start_form(s: &mut Fx26Session) -> GcStats {
        let b = GcStats::of(s);
        let h = &mut s.scheme.runtime_unrooted().heap;
        (h.max_major_nanos, h.max_minor_nanos, h.peak_words) = (0, 0, 0);
        b
    }

    /// After it: the session's longest pauses and peak again, counting the
    /// form's.
    fn end_form(s: &mut Fx26Session, b: &GcStats) {
        let h = &mut s.scheme.runtime_unrooted().heap;
        h.max_major_nanos = h.max_major_nanos.max(b.max_major);
        h.max_minor_nanos = h.max_minor_nanos.max(b.max_minor);
        h.peak_words = h.peak_words.max(b.peak);
    }

    /// What `,time` says of one form, run since `b`.
    fn form_since(&self, b: &GcStats) {
        println!("{}", self.form_line(b));
    }

    /// One line, the form's phases in the order they happen: checking
    /// (reading, both checkers, lowering: what is neither of the others),
    /// code generation, and the run; then the heap's part in it.
    fn form_line(&self, b: &GcStats) -> String {
        let ms = |n: u64| n as f64 / 1e6;
        let all = self.time.duration_since(b.time).as_nanos() as u64;
        let (run, codegen) = (self.run - b.run, self.compile - b.compile);
        let check = all.saturating_sub(run + codegen);
        let mut line = format!("; check {:.3} ms, codegen {:.3} ms, run {:.3} ms", ms(check), ms(codegen), ms(run));
        line.push_str(&format!("; {:.3} M words allocated", (self.allocated - b.allocated) as f64 / 1e6));
        let (major, minor) = (self.major - b.major, self.minor - b.minor);
        let major_ns = (self.nanos - b.nanos) - (self.minor_nanos - b.minor_nanos);
        let mut gcs = Vec::new();
        if major > 0 {
            gcs.push(format!("{major} major, {:.2} ms (longest {:.2})", ms(major_ns), ms(self.max_major)));
        }
        if minor > 0 {
            gcs.push(format!("{minor} minor, {:.2} ms (longest {:.2})", ms(self.minor_nanos - b.minor_nanos), ms(self.max_minor)));
        }
        line.push_str(&if gcs.is_empty() { "; no collections".to_string() } else { format!("; {}", gcs.join("; ")) });
        line
    }

    /// On stderr: what the heap did since `b`, the front end's loading
    /// left out.
    fn since(&self, b: &GcStats) {
        let ms = |n: u64| n as f64 / 1e6;
        let mw = |n: u64| n as f64 / 1e6;
        eprintln!(
            "; the program: {:.3} s; {} major collection(s), {:.1} ms; {} minor, {:.1} ms; {:.1} M words allocated; copied {:.1} M by major, {:.1} M by minor",
            self.time.duration_since(b.time).as_secs_f64(),
            self.major - b.major,
            ms((self.nanos - b.nanos) - (self.minor_nanos - b.minor_nanos)),
            self.minor - b.minor,
            ms(self.minor_nanos - b.minor_nanos),
            mw(self.allocated - b.allocated),
            mw((self.copied - b.copied) - (self.minor_copied - b.minor_copied)),
            mw(self.minor_copied - b.minor_copied),
        );
        // Since the session began: the front end's loading included.
        eprintln!(
            "; longest pause {:.2} ms major, {:.2} ms minor; at most {:.1} M words in use",
            ms(self.max_major),
            ms(self.max_minor),
            mw(self.peak)
        );
    }
}

fn eval_program_in(session: &mut Fx26Session, name: &str, text: &str, raw: bool) -> i32 {
    // Each form shown as it runs (`Showing`), the first failure left to
    // what follows to say; `--raw`, nothing. The driver's own put back after
    // (the REPL's, for `,load`).
    let outer = session.told.take();
    if !raw {
        showing(session, Showing { keep_failure: true, ..Showing::default() });
    }
    let code = eval_program_told(session, name, text, raw);
    session.told = outer;
    code
}

fn eval_program_told(session: &mut Fx26Session, name: &str, text: &str, raw: bool) -> i32 {
    cost_places(session, name, text);
    let forms = match session.read_program(FileId(0), text) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("fixpt: read error: {}", located(name, text, &e));
            return 1;
        }
    };
    warn_types_again(session, name, text, &forms);
    warn_bare_labels(name, text);
    session.program_file = Some(std::path::PathBuf::from(name));
    let ran = session.run_forms(&forms);
    session.program_file = None;
    say_fasl_notes(session);
    let outs = match ran {
        Ok(outs) => outs,
        Err(e) => {
            eprintln!("fixpt: {}", located(name, text, &e));
            return 1;
        }
    };
    let n = outs.len();
    for (i, out) in outs.into_iter().enumerate() {
        match out {
            Ok(out) if raw => {
                if let Err(e) = &out.value {
                    if let Some(status) = exited(session) {
                        return status;
                    }
                    eprintln!("! evaluation failed: {e}");
                    return 1;
                }
                if i + 1 == n {
                    return print_raw(session, &out);
                }
            }
            // Shown as it ran; its failure said here.
            Ok(out) => {
                if let Err(e) = &out.value {
                    if let Some(status) = exited(session) {
                        return status;
                    }
                    if fixpt_runtime::world::take_stdout_mid_line() {
                        println!();
                    }
                    eprintln!("! evaluation failed: {e}");
                    return 1;
                }
            }
            Err(e) => {
                eprintln!("fixpt: {}", located(name, text, &e));
                return 1;
            }
        }
    }
    if raw {
        eprintln!("fixpt eval --raw: no form gives a string");
        return 1;
    }
    0
}

/// `fixpt eval --raw`: the last form's value, a string, as its characters,
/// with nothing before or after them.
fn print_raw(session: &Fx26Session, out: &Outcome) -> i32 {
    use std::io::Write;
    let shown = match &out.top {
        Top::Exp(k) => session.checker.show_ty(k.ty),
        _ => String::from("definition"),
    };
    let chars = match (&out.value, shown.as_str()) {
        (Ok(Some(w)), "string") => unwrite_string(w),
        _ => None,
    };
    let Some(chars) = chars else {
        eprintln!("fixpt eval --raw: the last form is a {shown}, not a string");
        return 1;
    };
    let mut stdout = std::io::stdout().lock();
    if stdout.write_all(chars.as_bytes()).and_then(|()| stdout.flush()).is_err() {
        return 1;
    }
    0
}

/// A string as the printer writes it (`fixpt_runtime::print`'s
/// `put_string`), read back: its characters. None if `w` is no such.
fn unwrite_string(w: &str) -> Option<String> {
    let inner = w.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let mut cs = inner.chars();
    while let Some(c) = cs.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match cs.next()? {
            '"' => out.push('"'),
            '\\' => out.push('\\'),
            'n' => out.push('\n'),
            't' => out.push('\t'),
            'r' => out.push('\r'),
            'x' => {
                let hex: String = cs.by_ref().take_while(|c| *c != ';').collect();
                out.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
            }
            _ => return None,
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    /// Every character the printer escapes, and some it does not, read back.
    #[test]
    fn a_written_string_reads_back() {
        let s: String = (0u32..0x80).chain([0xe9, 0x2026, 0x1f600]).filter_map(char::from_u32).collect();
        let mut heap = fixpt_heap::Heap::new();
        let v = heap.make_string(&s);
        let w = fixpt_runtime::print::write_value(&heap, v);
        assert_eq!(super::unwrite_string(&w).as_deref(), Some(s.as_str()), "{w}");
    }
}

/// Run the forms of `text` and print what each is.
pub fn eval(backend: Backend, text: &str) -> i32 {
    let mut session = match start(backend) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let forms = match session.read_program(FileId(0), text) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("fixpt: read error: {}", located("<argument>", text, &e));
            return 1;
        }
    };
    let _shown = showing(&mut session, Showing::default());
    for form in &forms {
        let ran = session.run_each(form);
        say_fasl_notes(&mut session);
        match ran {
            // Each shown as it ran (`Showing`).
            Ok(outs) => {
                if outs.iter().any(|o| o.value.is_err()) {
                    return 1;
                }
            }
            Err(e) => {
                eprintln!("fixpt: {}", located("<argument>", text, &e));
                return 1;
            }
        }
    }
    0
}

/// Names for completion and for not colouring as unbound: what the
/// environment binds, the type names, and the reserved words.
fn known_names(c: &Checker) -> Vec<String> {
    let mut names: Vec<String> = c
        .value_names()
        .into_iter()
        .chain(c.type_names())
        .chain(c.base_names())
        .map(|s| c.interner.name(s).to_string())
        .chain(fixpt_fx26::top::KEYWORDS.iter().map(|k| k.to_string()))
        .collect();
    names.sort();
    names.dedup();
    names
}

// ------------------------------------------------------------------- help

impl crate::help::Helpful for Checker {
    fn dialect(&self) -> &'static str {
        "FX-26"
    }

    fn typed(&self) -> bool {
        true
    }

    fn holes(&self) -> bool {
        true
    }

    fn describe(&mut self, name: &str) -> Vec<String> {
        let Some(sym) = self.interner.get(name) else { return Vec::new() };
        let mut out = Vec::new();
        if let Some(t) = self.type_of_name(sym) {
            out.push(format!("{name} : {}", self.show_ty(t)));
        }
        for (s, kind, shown) in self.description_entries() {
            if s == sym {
                out.push(format!("{shown}  ({})", a_kind(kind)));
            }
        }
        out
    }

    /// Names containing `pattern`, in every namespace: values, and each
    /// kind of description. `KIND TEXT` (`value`, `type`, `family`,
    /// `generative`, `effect`, `region` or `base`) looks in that one only.
    fn apropos(&mut self, pattern: &str) -> Vec<String> {
        const KINDS: [&str; 7] = ["value", "type", "family", "generative", "effect", "region", "base"];
        let (only, text) = match pattern.split_once(char::is_whitespace) {
            Some((k, rest)) if KINDS.contains(&k) && !rest.trim().is_empty() => (Some(k), rest.trim()),
            _ => (None, pattern),
        };
        let wants = |k: &str| only.is_none_or(|o| o == k || (o == "base" && k == "base type"));
        let mut out: Vec<String> = Vec::new();
        if wants("value") {
            out.extend(self.value_names().into_iter().filter(|s| self.interner.name(*s).contains(text)).filter_map(|s| {
                let t = self.type_of_name(s)?;
                Some(format!("{} : {}", self.interner.name(s), self.show_ty(t)))
            }));
        }
        for (s, kind, shown) in self.description_entries() {
            if wants(kind) && self.interner.name(s).contains(text) {
                out.push(format!("{shown}  ({})", a_kind(kind)));
            }
        }
        out.sort();
        out.dedup();
        out
    }

    fn fits(&mut self, type_text: &str) -> Option<Result<Vec<String>, String>> {
        let want = match self.type_of_str(type_text) {
            Ok(t) => t,
            Err(e) => return Some(Err(String::from(e.message))),
        };
        Some(Ok(self.search(|c, params, _| params.first().is_some_and(|p| c.subtype(want, *p)))))
    }

    fn returns(&mut self, type_text: &str) -> Option<Result<Vec<String>, String>> {
        let want = match self.type_of_str(type_text) {
            Ok(t) => t,
            Err(e) => return Some(Err(String::from(e.message))),
        };
        Some(Ok(self.search(|c, _, result| c.subtype(result, want))))
    }
}

/// A search over the subroutines in the environment. Polymorphic ones are
/// not instantiated — FX-26 has no inference yet (plan step 4) — so they are
/// found only by name.
trait Search {
    fn search(
        &mut self,
        keep: impl FnMut(&mut Checker, &[fixpt_fx26::ast::TyId], fixpt_fx26::ast::TyId) -> bool,
    ) -> Vec<String>;
}

impl Search for Checker {
    fn search(
        &mut self,
        mut keep: impl FnMut(&mut Checker, &[fixpt_fx26::ast::TyId], fixpt_fx26::ast::TyId) -> bool,
    ) -> Vec<String> {
        let mut out = Vec::new();
        for s in self.value_names() {
            let Some(t) = self.type_of_name(s) else { continue };
            let fixpt_fx26::ast::Ty::Subr { params, result, .. } = self.arena.get(t).clone() else {
                continue;
            };
            if keep(self, &params, result) {
                out.push(format!("{} : {}", self.interner.name(s), self.show_ty(t)));
            }
        }
        out.sort();
        out
    }
}

// ----------------------------------------------- help inside an expression

/// Where a `,help` hole is in `form`, if `form` is an application with one.
fn hole_position(c: &mut Checker, form: &Form) -> Option<(Vec<Form>, usize)> {
    let items = c.items_of(form)?;
    let is_hole = |c: &mut Checker, s: &Form| match c.items_of(s).as_deref() {
        Some([u, h]) => {
            let (u, h) = (c.sym_of(u), c.sym_of(h));
            u.zip(h).is_some_and(|(u, h)| c.interner.name(u) == "unquote" && matches!(c.interner.name(h), "help" | "?"))
        }
        _ => false,
    };
    let at = (0..items.len()).find(|&i| is_hole(c, &items[i]))?;
    Some((items, at))
}

/// The static answer to a hole: what the argument there must be.
fn answer_hole(c: &mut Checker, form: &Form) -> Option<Vec<String>> {
    let (items, at) = hole_position(c, form)?;
    if at == 0 {
        return Some(vec!["; FX-26 answers a hole in argument position, not as the operator".into()]);
    }
    let op = c.written(&items[0]);
    Some(match c.describe_argument(&items, at) {
        Some(t) => vec![format!("; the hole wants: {t}  (argument {at} of {op})")],
        None => vec![format!("; `{op}` is not a subroutine whose argument {at} can be known here")],
    })
}

// ------------------------------------------------ checking while typing

/// Reads with the Rust reader, and checks the form as it is typed — see
/// [`crate::speculate`]. A finished expression is also *run* as it is typed,
/// when its effect is licensed (`fixpt_fx26::licence`): its value is shown
/// before `Enter`, and nothing it could do is visible to the program.
struct Oracle<'a> {
    session: &'a mut Fx26Session,
    /// The eager reader written in FX-26, deciding what `Enter` does.
    reader: Option<&'a mut fixpt_fx26::eager::Eager>,
}

impl crate::lineedit::Oracle for Oracle<'_> {
    fn status(&mut self, text: &str, at_enter: bool) -> crate::lineedit::Status {
        match self.reader.as_deref_mut() {
            // A `,help` hole in FX-26 is answered once the form is entered,
            // so a hole mid-form is just an unfinished form.
            Some(r) => {
                use crate::lineedit::Status;
                use fixpt_fx26::eager::Status as Eager;
                match r.status(&mut self.session.scheme, text, at_enter) {
                    Ok(Eager::Complete) => Status::Complete,
                    Ok(Eager::Incomplete | Eager::Hole { .. }) => Status::Incomplete,
                    Ok(Eager::Invalid { at, message }) => Status::Invalid { at, message },
                    // The eager reader failing is a bug in it, not the
                    // user's problem: the Rust reader answers instead.
                    Err(_) => crate::lineedit::Reread(SyntaxProfile::FX26).status(text, at_enter),
                }
            }
            None => crate::lineedit::Reread(SyntaxProfile::FX26).status(text, at_enter),
        }
    }

    fn notes(&mut self, text: &str) -> Vec<Note> {
        let Some(p) = crate::speculate::partial(text, SyntaxProfile::FX26) else {
            return Vec::new();
        };
        // Leave no trace: symbols read here are forgotten afterwards, so a
        // typo never turns up as a completion.
        let mark = self.session.checker.interner.len();
        let notes = speculative_notes(self.session, text, &p);
        self.session.checker.interner.truncate(mark);
        notes
    }
}

fn speculative_notes(session: &mut Fx26Session, text: &str, p: &crate::speculate::Partial) -> Vec<Note> {
    let notes = speculative_notes_now(session, text, p);
    if !notes.is_empty() || session.pending.is_empty() {
        return notes;
    }
    // Nothing else to say: what is waiting, and for what.
    let line = pending_line(session);
    vec![Note { span: None, message: line.trim_start_matches("; ").to_string(), error: false }]
}

fn speculative_notes_now(session: &mut Fx26Session, text: &str, p: &crate::speculate::Partial) -> Vec<Note> {
    // A macro defined in what is typed is defined for it alone.
    let kept = session.checker.macros_kept();
    let notes = speculative_notes_read(session, text, p);
    session.checker.macros_put_back(kept);
    notes
}

fn speculative_notes_read(session: &mut Fx26Session, text: &str, p: &crate::speculate::Partial) -> Vec<Note> {
    // Read as the next entry would be, its places past the session's text.
    let Ok((forms, base)) = session.read_trial(&p.closed) else { return Vec::new() };
    // A finished entry of types that names types not defined yet would wait,
    // or complete what is waiting: said before what checking it alone finds.
    if p.finished(text) {
        use fixpt_fx26::session::Consider;
        let quote = |ns: Vec<String>| ns.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
        let message = match session.consider(&forms) {
            Consider::Pends(m) => Some(format!("pending when entered, awaiting definitions of: {}", quote(m))),
            Consider::Completes(n) => Some(format!("completes what is pending: {}", quote(n))),
            Consider::Run => None,
        };
        if let Some(message) = message {
            return vec![Note { span: None, message, error: false }];
        }
    }
    // Each form is tried in the environment the ones before it would make,
    // and all of it is forgotten afterwards.
    let error = session.checking(|c| try_all(c, &forms, &mut |e| {
        // In what is typed, or (of a macro's template, typed before) not.
        // In characters past `base` (`fixpt_fx26::chars`); `believe` and
        // `char_span` take bytes of what is typed.
        let typed = e.span.start as usize >= base && e.span.file == FileId(0);
        let (start, end) = (e.span.start as usize - if typed { base } else { 0 }, e.span.end as usize - if typed { base } else { 0 });
        let (start, end) = (fixpt_fx26::chars::byte_at(&p.closed, start), fixpt_fx26::chars::byte_at(&p.closed, end));
        (p.finished(text) || (typed && p.believe(start, end))).then(|| Note {
            span: if typed { char_span(text, start, end) } else { None },
            message: e.message.to_string(),
            error: true,
        })
    }));
    if let Some(note) = error {
        return vec![note];
    }
    // One finished expression: run it early, if the licence allows.
    if p.finished(text)
        && let [form] = &forms[..]
    {
        use fixpt_fx26::session::Speculation;
        let message = match session.speculate(form) {
            Speculation::Value(v) => Some(format!("= {v}")),
            Speculation::Failed(e) => Some(format!("running it fails: {e}")),
            Speculation::NotLicensed(atom) => Some(format!("not run early: it may {atom}")),
            Speculation::Rejected(_) | Speculation::NotAnExpression => None,
        };
        return message.map(|message| vec![Note { span: None, message, error: false }]).unwrap_or_default();
    }
    let hint = session.checking(|c| {
        let hint = p.hole_form.as_ref().and_then(|h| {
            let form = c.read_in(FileId(0), h).ok()?.into_iter().next()?;
            let (items, at) = hole_position(c, &form)?;
            let want = c.describe_argument(&items, at)?;
            let op = c.written(&items[0]);
            Some(format!("argument {at} of {op} wants {want}"))
        });
        // Else what the grammar and the types around the hole say goes there.
        hint.or_else(|| {
            let forms: Vec<Form> =
                [&p.with_hole, &p.with_fill].into_iter().flatten().filter_map(|t| c.read_in(FileId(0), t).ok()?.into_iter().next()).collect();
            let next = c.describe_hole(&forms)?;
            // An operator could be anything; saying so says nothing.
            (!(p.hole_first && next == "an expression")).then(|| format!("next: {next}"))
        })
    });
    hint.map(|message| vec![Note { span: None, message, error: false }]).unwrap_or_default()
}

/// Try `forms` in order, each in the scope of the ones before, keeping
/// nothing; the first error `judge` accepts is the answer.
fn try_all(
    c: &mut Checker,
    forms: &[Form],
    judge: &mut dyn FnMut(&fixpt_fx26::FxError) -> Option<Note>,
) -> Option<Note> {
    let (first, rest) = forms.split_first()?;
    c.try_top(first, |c, r| match r {
        Err(e) => judge(&e),
        Ok(_) => try_all(c, rest, judge),
    })
}

/// A byte span of `text` as characters, if it is a real one.
fn char_span(text: &str, start: usize, end: usize) -> Option<(usize, usize)> {
    if start >= end || end > text.len() {
        return None;
    }
    Some((text[..start].chars().count(), text[..end].chars().count()))
}

#[cfg(test)]
mod speculative {
    use super::*;
    use crate::lineedit::Oracle as _;

    fn notes_in(s: &mut Fx26Session, text: &str) -> Vec<Note> {
        let before = s.checker.interner.len();
        let notes = Oracle { session: s, reader: None }.notes(text);
        assert_eq!(s.checker.interner.len(), before, "checking left symbols behind");
        notes
    }

    fn session() -> Fx26Session {
        Fx26Session::with_backend(Backend::Ast).expect("starts")
    }

    fn notes(text: &str) -> Vec<Note> {
        notes_in(&mut session(), text)
    }

    #[test]
    fn an_error_in_a_finished_subform_is_reported_while_typing() {
        let n = notes("(+ 1 (car 5) ");
        assert_eq!(n.len(), 1, "{n:?}");
        assert!(n[0].error);
        // The argument itself, and the pair `+` needs one element of.
        assert_eq!(n[0].span, Some((10, 11)), "{n:?}");
        assert_eq!(n[0].message, "argument 1 is a int, where a (oneof nil (pairof int ? r)) is expected");
    }

    #[test]
    fn what_closing_off_would_break_is_not_reported() {
        for text in ["(if", "(if #t", "(+ 1", "(lambda ((x int))"] {
            assert!(notes(text).iter().all(|n| !n.error), "{text:?}: {:?}", notes(text));
        }
    }

    /// An error in text a macro's template made names each use that made
    /// it, innermost first, after its own place in the template.
    #[test]
    fn an_error_in_an_expansion_names_its_uses() {
        let text = include_str!("../../fixpt-fx26/tests/programs/macros/nested-error.fx");
        let mut s = session();
        let e = s.run_program(text).err().expect("refused");
        let lines: Vec<String> = located("p.fx", text, &e).lines().map(String::from).collect();
        assert_eq!(lines[0], "p.fx:7:17: argument 2 is a bool, where a int is expected");
        assert_eq!(lines[1..], ["  in the expansion of `add-one` at p.fx:11:12", "  in the expansion of `twice-add` at p.fx:12:1"]);
    }

    /// An error in what a typed macro's clause made, which its check once,
    /// where it was defined, promised would check, is said to be the
    /// checker's fault (`typed-macros.md`, "Typed holes", the user's
    /// 2026-11-14); one in what an untyped macro made, or in a use's own
    /// expression, is the program's, as before.
    #[test]
    fn an_error_a_typed_macro_made_is_a_broken_promise() {
        let text = "(foo 1) (trusty #t)";
        let error_in = |typed: bool| {
            let made = fixpt_read::record_expansion("trusty", fixpt_read::Span::new(FileId(0), 8, 19), None, typed);
            let mut span = fixpt_read::Span::new(FileId(0), 1, 4);
            span.expansion = made;
            located("p.fx", text, &fixpt_fx26::FxError::at(span, "argument 1 is a bool, where a int is expected"))
        };
        let typed = error_in(true);
        assert!(typed.contains("a broken promise: `trusty` is a typed macro") && typed.contains("in the expansion of `trusty`"), "{typed}");
        let untyped = error_in(false);
        assert!(!untyped.contains("broken promise") && untyped.contains("in the expansion of `trusty`"), "{untyped}");
        // A use's expression held to its hole's type: the program's error.
        let text = include_str!("../../fixpt-fx26/tests/programs/macros/typed-contract.fx");
        let e = session().run_program(text).err().expect("refused");
        let said = located("p.fx", text, &e);
        assert!(said.contains("a int is expected here") && !said.contains("broken promise"), "{said}");
    }

    /// A macro defined in what is typed is used there, and is not defined
    /// once it is gone (`typed-macros.md`, item 6).
    #[test]
    fn a_macro_typed_is_defined_for_it_alone() {
        let mut s = session();
        let n = notes_in(&mut s, "(define-syntax m (macro (_ expr) expr) (syntax-rules ((_ e) e))) (m 5)");
        assert!(n.iter().all(|n| !n.error), "{n:?}");
        assert!(notes_in(&mut s, "(m 5)").first().is_some_and(|n| n.error));
    }

    #[test]
    fn a_finished_form_is_judged_whole() {
        assert!(notes("(+ 1 #t)").first().is_some_and(|n| n.error));
    }

    /// A finished expression whose effect is licensed runs as it is typed,
    /// and its value is the hint.
    #[test]
    fn a_licensed_expression_shows_its_value_before_enter() {
        assert_eq!(notes("(+ 1 2)")[0].message, "= 3");
        assert_eq!(notes("(car (cons 1 #t))")[0].message, "= 1");
    }

    /// One that is not licensed says why, and does not run.
    #[test]
    fn an_unlicensed_expression_says_why_it_was_not_run() {
        let mut s = session();
        let forms = s.checking(|c| c.read_in(FileId(0), "(define c (ref int @c) (new 1))")).expect("reads");
        s.run(&forms[0]).expect("runs");
        assert_eq!(notes_in(&mut s, "(set c 5)")[0].message, "not run early: it may (write @c)");
        let forms = s.checking(|c| c.read_in(FileId(0), "(define* peek (subr (read @c) () int) (lambda () (get c)))")).expect("reads");
        s.run(&forms[0]).expect("runs");
        let forms = s.checking(|c| c.read_in(FileId(0), "(peek)")).expect("reads");
        assert_eq!(s.run(&forms[0]).expect("runs").value, Ok(Some("1".into())));
    }

    #[test]
    fn the_argument_at_the_cursor_is_described() {
        let n = notes("(+ 1 ");
        assert_eq!(n.len(), 1, "{n:?}");
        assert!(!n[0].error);
        assert_eq!(n[0].message, "argument 2 of + wants int");
    }

    /// The hint infers from the arguments already written: once `cons` has
    /// an int, its pair's first element is known, and the second is not.
    #[test]
    fn the_hint_solves_what_the_arguments_so_far_determine() {
        assert_eq!(notes("(car ")[0].message, "argument 1 of car wants (oneof nil (pairof t1 t2 r))");
        assert_eq!(notes("(set-car! (cons 1 #t) ")[0].message.split(" wants ").nth(1), Some("int"));
    }

    /// The hint under a form being typed, in a session where `t` is a sum
    /// of `x` and `y` and `v` one of them.
    fn next_after(text: &str) -> String {
        let mut s = session();
        let defs = "(define-type t (sumof (x int) (y int))) (define v (the t (sum x 3)))";
        for f in s.checking(|c| c.read_in(FileId(0), defs)).expect("reads") {
            s.checking(|c| c.top(&f)).expect("checks");
        }
        notes_in(&mut s, text).first().map(|n| n.message.clone()).unwrap_or_default()
    }

    /// What goes next, from the grammar and the types around the hole.
    #[test]
    fn the_hint_says_what_goes_next() {
        let cases = [
            // The tags an arm may still take, and none once all have one.
            ("(tagcase v ", "an arm `(tag name body …)` for `x` (int), `y` (int), or `(else name body …)`"),
            ("(tagcase v (x n n) ", "an arm `(tag name body …)` for `y` (int), or `(else name body …)`"),
            ("(tagcase v (x n n) (y m m) ", "nothing: every tag has an arm"),
            ("(lambda ((w t)) (tagcase w (y k k) ", "an arm `(tag name body …)` for `x` (int), or `(else name body …)`"),
            // The tags of the sum expected, then the payload's type.
            ("(the t (sum ", "a tag, then its value: `x` (int), `y` (int)"),
            ("(the t (sum x ", "an expression of type int"),
            ("(the int (if #t 1 ", "an expression of type int"),
            ("(the int (tagcase v (x n n) (y m ", "an expression of type int"),
            // The shape of the form the hole is in, innermost first.
            ("(if ", "`(if test then else)`"),
            ("(lambda (", "a parameter is `name` or `(name type)`"),
            ("(the (subr ", "`(subr effect (param …) result)`"),
            ("(define-type u ", "a type"),
        ];
        for (text, want) in cases {
            assert_eq!(next_after(text), format!("next: {want}"), "{text}");
        }
        // An operator could be anything: nothing is said.
        assert_eq!(next_after("(f ("), "");
    }

    /// A type naming one not defined yet would wait: said as it is typed,
    /// and then, while it waits, what it awaits; and what completes it.
    #[test]
    fn what_is_pending_is_said_while_typing() {
        let mut s = session();
        let tree = "(define-datatype tree (leaf int) (node forest))";
        assert_eq!(notes_in(&mut s, tree)[0].message, "pending when entered, awaiting definitions of: `forest`");
        let forms = s.checking(|c| c.read_in(FileId(0), tree)).expect("reads");
        s.hold(&forms);
        assert_eq!(notes_in(&mut s, "(+ 1 ")[0].message.split(" wants ").next(), Some("argument 2 of +"), "other notes first");
        assert_eq!(notes_in(&mut s, "(")[0].message, "pending: `tree`, `leaf`, `node`, awaiting definitions of: `forest`");
        let forest = "(define-datatype forest (fnil) (fcons tree forest))";
        assert_eq!(notes_in(&mut s, forest)[0].message, "completes what is pending: `tree`, `leaf`, `node`");
    }

    #[test]
    fn a_definition_being_typed_is_not_kept() {
        let mut s = session();
        assert!(notes_in(&mut s, "(define z 4) (+ z 1)").is_empty());
        let x = s.checking(|c| c.read_in(FileId(0), "z")).expect("reads");
        assert!(s.checking(|c| c.top(&x[0])).is_err(), "a definition typed but not entered was kept");
    }
}

#[cfg(test)]
mod commands {
    use super::*;
    use crate::help::Helpful;

    #[test]
    fn known_names_include_definitions_types_and_keywords() {
        let mut c = Checker::new();
        let forms = c.read_in(FileId(0), "(define seven 7) (define-type cell (ref int @c))").expect("reads");
        for f in &forms {
            c.top(f).expect("checks");
        }
        let names = known_names(&c);
        for want in ["seven", "cell", "int", "cwcc", "lambda", "define-type"] {
            assert!(names.iter().any(|n| n == want), "missing {want:?}");
        }
    }

    #[test]
    fn describe_and_search() {
        let mut c = Checker::new();
        assert_eq!(c.describe("+"), ["+ : (subr pure (int int) int)"]);
        let returns = c.returns("bool").expect("typed").expect("a type");
        assert!(returns.iter().any(|l| l.starts_with("= :")), "{returns:?}");
        let fits = c.fits("int").expect("typed").expect("a type");
        assert!(fits.iter().any(|l| l.starts_with("+ :")), "{fits:?}");
        let why = c.returns("no-such-type").expect("typed").expect_err("not a type");
        assert!(why.contains("no-such-type"), "{why}");
    }

    #[test]
    fn a_hole_is_answered_from_the_operators_type() {
        let mut c = Checker::new();
        let forms = c.read_in(FileId(0), "(= 1 ,help)").expect("reads");
        let lines = answer_hole(&mut c, &forms[0]).expect("a hole");
        assert_eq!(lines, ["; the hole wants: int  (argument 2 of =)"]);
    }
}

/// "a type", "an effect": a kind of description, with its article.
fn a_kind(kind: &str) -> String {
    let article = if kind.starts_with(['a', 'e', 'i', 'o', 'u']) { "an" } else { "a" };
    let name = if kind == "family" { "type family" } else if kind == "generative" { "generative type" } else if kind == "region" { "private region" } else { kind };
    format!("{article} {name}")
}

/// `,native NAME [ARG…]`: the procedure the global NAME holds, compiled in
/// the native convention (`fixpt_native::direct`), with every procedure it
/// calls: its machine code shown, and, given integer ARGs, called on them.
/// What the compiler cannot do yet it says. `call`: whether to call it
/// (`fixpt disassemble` only shows it). Whether it was shown.
fn native(session: &mut Fx26Session, rest: &str, call: bool) -> bool {
    if session.strategy != Strategy::Cellular {
        println!("; `,native` compiles what the compiler written in FX-26 makes: run on another machine (`fixpt machines`).");
        return false;
    }
    // `,native (E)`: E, as a procedure of no arguments, compiled and run.
    if rest.trim().starts_with('(') {
        let limit = session.step_limit().unwrap_or(u64::MAX >> 1);
        let shown = session.with_thunk(rest.trim(), |rt, closure| {
            let mut out = String::new();
            let r = fixpt_native::direct::with_machine(|m| {
                let procs = m.compile(&mut rt.heap, closure)?;
                out.push_str(&listing(m, &rt.heap, &procs, "E"));
                Ok::<_, String>(m.call(rt, procs[0].1, &[], limit).map(|v| fixpt_runtime::write_value(&rt.heap, v)))
            })??;
            match r {
                Ok(v) => out.push_str(&format!("{v}\n")),
                Err(t) => out.push_str(&format!("! {}\n", t.what)),
            }
            Ok::<String, String>(out)
        });
        return match shown {
            Ok(Ok(Ok(out))) => {
                print!("{out}");
                true
            }
            Ok(Ok(Err(why))) => {
                println!("; not compiled in the native convention yet: {why}");
                false
            }
            Ok(Err(why)) => {
                println!("! {why}");
                false
            }
            Err(e) => {
                println!("! {e}");
                false
            }
        };
    }
    let mut words = rest.split_whitespace();
    let Some(name) = words.next() else {
        println!("; `,native NAME [ARG…]` or `,native (E)`: compiled in the native convention");
        return false;
    };
    let args: Option<Vec<i64>> = words.map(|a| a.parse().ok()).collect();
    let Some(args) = args else {
        println!("; `,native` takes integer arguments only, for now");
        return false;
    };
    let limit = session.step_limit().unwrap_or(u64::MAX >> 1);
    let shown = session.with_global_value(name, |rt, closure| {
        let mut m = fixpt_native::direct::DirectMachine::new()?;
        // Already native code (defined in the native convention): as it is.
        let (procs, mut out) = match fixpt_native::direct::DirectMachine::compiled_of(&rt.heap, closure) {
            Some(p) => (vec![(name.to_string(), p)], fixpt_native::direct::code_text(&rt.heap, closure).unwrap_or_default()),
            None => {
                let procs = m.compile(&mut rt.heap, closure)?;
                let out = listing(&m, &rt.heap, &procs, name);
                (procs, out)
            }
        };
        let p = procs[0].1;
        if call && (!args.is_empty() || p.arity == 0) {
            if p.arity != usize::MAX && args.len() != p.arity {
                return Err(format!("`{name}` takes {} argument(s)", p.arity));
            }
            let vals: Vec<fixpt_heap::Value> = args.iter().map(|a| fixpt_heap::Value::fixnum(*a)).collect();
            let start = std::time::Instant::now();
            let r = m.call(rt, p, &vals, limit);
            let ms = 1e3 * start.elapsed().as_secs_f64();
            match r {
                Ok(v) => out.push_str(&format!("{}\n; ({ms:.3} ms)\n", fixpt_runtime::write_value(&rt.heap, v))),
                Err(t) => out.push_str(&format!("! {} ({ms:.3} ms)\n", t.what)),
            }
        }
        Ok::<String, String>(out)
    });
    match shown {
        Ok(Ok(Ok(out))) => {
            print!("{out}");
            true
        }
        Ok(Ok(Err(why))) => {
            println!("; `{name}` is not compiled in the native convention yet: {why}");
            false
        }
        Ok(Err(why)) => {
            println!("! {why}");
            false
        }
        Err(e) => {
            println!("! {e}");
            false
        }
    }
}

/// Each procedure compiled, its instructions one to a line; the first
/// named `name`.
fn listing(m: &fixpt_native::direct::DirectMachine, heap: &fixpt_heap::Heap, procs: &[(String, fixpt_native::direct::Compiled)], name: &str) -> String {
    let mut out = String::new();
    for (i, (n, p)) in procs.iter().enumerate() {
        let n = if i == 0 { format!("{name} ({n})") } else { n.clone() };
        let lines = m.lines(heap, *p);
        out.push_str(&format!("; {n}, {} instructions:\n", lines.len()));
        for l in lines {
            out.push_str(&format!(";   {l}\n"));
        }
    }
    out
}

thread_local! {
    /// Why the compiler written in FX-26 last declined a thunk
    /// (`compile_by_fx26`), for its runner to say (`run_native_fx`).
    static FX_DECLINED: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// A cellular closure compiled in the native convention, each procedure's
/// code made by the compiler written in FX-26 for this machine
/// (`native-direct-x64.fx`, `native-direct-arm64.fx`: `DIRECT_FX`):
/// `fixpt_native::direct`'s driver asks for each procedure
/// (`DirectMachine::fx_next`), FX-26 makes its code
/// (`native-compile-x64-proc`, `native-compile-arm64-proc`), and the driver takes it
/// (`fx_emitted`) and places the lot (`fx_finish`). A native closure
/// already (not an adapter) is itself. Why not, if not, kept for the
/// runner too.
///
/// With `FIXPT_FX_NATIVE_ORACLE` set, each closure is compiled by the Rust
/// compiler too, on a machine of its own that compiles all this one does
/// (so that the call-outs are numbered alike), and the two compiles
/// compared (`fixpt_native::direct::describe`): what differs is said on
/// stderr, after `fx-native oracle:`.
pub(crate) fn compile_by_fx26(s: &mut fixpt_fx26::front::Front, closure: fixpt_scheme::Handle) -> Result<fixpt_scheme::Handle, String> {
    let oracle = std::env::var_os("FIXPT_FX_NATIVE_ORACLE").is_some();
    let want = oracle.then(|| oracle_compile(s, closure));
    let mut got = Vec::new();
    let r = compile_by_fx26_in(s, closure, oracle.then_some(&mut got));
    if let Some(want) = want {
        let codes = fixpt_native::direct::with_machine(|m| m.callout_codes()).unwrap_or_default();
        // Both described where they are now, a collection having moved
        // what either refers to since.
        let want = want.map(|(procs, wcodes)| (describe_held(s, &procs), wcodes));
        let got = describe_held(s, &got);
        match (&want, &r) {
            (Ok((w, wcodes)), Ok(_)) => {
                if let Some(k) = w.iter().zip(&got).position(|(a, b)| a != b).or((w.len() != got.len()).then(|| w.len().min(got.len()))) {
                    eprintln!("fx-native oracle: procedure {k} differs:\n  Rust  {}\n  FX-26 {}", w.get(k).map_or("none", |x| x), got.get(k).map_or("none", |x| x));
                } else if *wcodes != codes {
                    eprintln!("fx-native oracle: the call-outs differ: Rust {wcodes:?}, FX-26 {codes:?}");
                }
            }
            (Err(a), Err(b)) if a == b => {}
            (Err(a), Err(b)) => eprintln!("fx-native oracle: both decline, Rust: {a}; FX-26: {b}"),
            (Ok(_), Err(b)) => eprintln!("fx-native oracle: FX-26 declines what Rust compiles: {b}"),
            (Err(a), Ok(_)) => eprintln!("fx-native oracle: FX-26 compiles what Rust declines: {a}"),
        }
    }
    if let Err(why) = &r {
        FX_DECLINED.with(|d| *d.borrow_mut() = Some(why.clone()));
    }
    r
}

/// A compile's procedures, held by handles while a collection may move
/// them: each one's name, its code bloblet, how much is its own, and its
/// closure (`#f` but for the first).
type Held = Vec<(String, fixpt_scheme::Handle, usize, fixpt_scheme::Handle)>;

fn hold(s: &mut fixpt_fx26::front::Front, procs: &[(String, fixpt_native::direct::Compiled)]) -> Held {
    procs.iter().map(|(n, c)| (n.clone(), s.make(|_| c.code), c.len, s.make(|_| c.closure))).collect()
}

/// What `fixpt_native::direct::describe` says of held procedures.
fn describe_held(s: &mut fixpt_fx26::front::Front, held: &Held) -> Vec<String> {
    let mut out = Vec::new();
    s.make(|m| {
        let procs: Vec<(String, fixpt_native::direct::Compiled)> = held
            .iter()
            .map(|(n, code, len, closure)| (n.clone(), fixpt_native::direct::Compiled { code: m.get(*code), len: *len, arity: 0, closure: m.get(*closure) }))
            .collect();
        out = fixpt_native::direct::describe(m.heap(), &procs);
        fixpt_heap::Value::NULL
    });
    out
}

thread_local! {
    /// The oracle's machine (`compile_by_fx26`).
    static ORACLE: std::cell::RefCell<Option<fixpt_native::direct::DirectMachine>> = const { std::cell::RefCell::new(None) };
}

/// `closure` compiled by the Rust compiler on the oracle's machine: its
/// procedures, held, and the machine's call-outs after it.
fn oracle_compile(s: &mut fixpt_fx26::front::Front, closure: fixpt_scheme::Handle) -> Result<(Held, Vec<i64>), String> {
    let mut r = Err(String::new());
    s.make(|m| {
        let v = m.get(closure);
        let heap = m.heap();
        r = ORACLE.with(|o| {
            let mut o = o.borrow_mut();
            if o.is_none() {
                *o = Some(fixpt_native::direct::DirectMachine::new()?);
            }
            let dm = o.as_mut().expect("made");
            if fixpt_native::direct::DirectMachine::compiled_of(heap, v).is_some() && heap.adapted(v).is_none() {
                return Ok((Vec::new(), dm.callout_codes()));
            }
            let procs = dm.compile(heap, v)?;
            Ok((procs, dm.callout_codes()))
        });
        fixpt_heap::Value::NULL
    });
    r.map(|(procs, codes)| (hold(s, &procs), codes))
}

/// The compiler of this machine's native convention written in FX-26: its
/// file, and the front end's entry that compiles a procedure.
const DIRECT_FX: (&str, &str) =
    if cfg!(target_arch = "x86_64") { ("native-direct-x64.fx", "native-compile-x64-proc") } else { ("native-direct-arm64.fx", "native-compile-arm64-proc") };

fn compile_by_fx26_in(s: &mut fixpt_fx26::front::Front, closure: fixpt_scheme::Handle, described: Option<&mut Held>) -> Result<fixpt_scheme::Handle, String> {
    use fixpt_native::direct::{fx_begin, fx_emitted, fx_finish, fx_next, fx_park, fx_unpark, DirectMachine, FxEmitted};
    let mut begun = None;
    let mut native = false;
    s.make(|m| {
        let v = m.get(closure);
        let heap = m.heap();
        if DirectMachine::compiled_of(heap, v).is_some() && heap.adapted(v).is_none() {
            native = true;
        } else {
            begun = Some(fx_begin(heap, v));
        }
        fixpt_heap::Value::NULL
    });
    if native {
        return Ok(closure);
    }
    let mut c = begun.expect("begun")?;
    let abandon = |s: &mut fixpt_fx26::front::Front, c: fixpt_native::direct::FxCompile| {
        s.make(|m| {
            fixpt_native::direct::fx_abandon(m.heap(), c);
            fixpt_heap::Value::NULL
        });
    };
    loop {
        let mut next = Ok(None);
        s.make(|m| {
            let heap = m.heap();
            next = fx_next(heap, &mut c);
            fixpt_heap::Value::NULL
        });
        let req = match next {
            Ok(Some(r)) => r,
            Ok(None) => break,
            Err(why) => {
                abandon(s, c);
                return Err(why);
            }
        };
        // What FX-26 is given: its name, its lists, and the messages.
        let name = s.make(|m| m.heap().make_string(&req.name));
        let lists = s.make(|m| {
            let heap = m.heap();
            let lists: Vec<fixpt_heap::Value> = [&req.head, &req.hi, &req.lo, &req.ids, &req.kind, &req.a, &req.b, &req.c_hi, &req.c_lo]
                .iter()
                .map(|l| {
                    let items: Vec<fixpt_heap::Value> = l.iter().map(|&x| fixpt_heap::Value::fixnum(x)).collect();
                    heap.list_from(&items)
                })
                .collect();
            heap.list_from(&lists)
        });
        let errors = s.make(|m| {
            let heap = m.heap();
            let items: Vec<fixpt_heap::Value> = req.errors.iter().map(|e| heap.make_string(e)).collect();
            heap.list_from(&items)
        });
        // FX-26 runs with collection allowed, the driver's values rooted.
        s.make(|m| {
            let heap = m.heap();
            fx_park(heap, &mut c);
            fixpt_heap::Value::NULL
        });
        let made = fixpt_fx26::entries::call(s, DIRECT_FX.1, &[name, lists, errors]);
        s.make(|m| {
            let heap = m.heap();
            fx_unpark(heap, &mut c);
            fixpt_heap::Value::NULL
        });
        let made = match made {
            Ok(h) => h,
            Err(e) => {
                abandon(s, c);
                return Err(format!("{}: {e}", DIRECT_FX.0));
            }
        };
        let out = s.view(|v| {
            let r = v.get(made);
            let ints = |n: usize| r.product_field(n).and_then(|l| l.list()).unwrap_or_default().iter().filter_map(|x| x.fixnum()).collect::<Vec<i64>>();
            // The product's fields by their numbers, as FX-26 writes them.
            FxEmitted {
                code: ints(1).into_iter().map(|b| b as u8).collect(),
                len: r.product_field(2).and_then(|l| l.fixnum()).unwrap_or(0) as usize,
                fields: ints(3),
                callouts: ints(4),
                err: r.product_field(5).and_then(|e| e.string()).unwrap_or_default(),
                starts: ints(6),
            }
        });
        let mut taken = Ok(());
        s.make(|m| {
            let heap = m.heap();
            taken = fx_emitted(heap, &mut c, out);
            fixpt_heap::Value::NULL
        });
        if let Err(why) = taken {
            abandon(s, c);
            return Err(why);
        }
    }
    let mut finished = Err(String::new());
    let h = s.make(|m| {
        let heap = m.heap();
        finished = fx_finish(heap, c);
        match &finished {
            Ok(procs) => procs[0].1.closure,
            Err(_) => fixpt_heap::Value::FALSE,
        }
    });
    if let (Some(d), Ok(procs)) = (described, &finished) {
        *d = hold(s, procs);
    }
    finished.map(|_| h)
}

/// Staged code's procedure compiled as a program's is on a machine whose
/// native compiler is Rust's (`Runtime::stage_native`).
fn stage_native_rust(rt: &mut fixpt_runtime::Runtime, closure: fixpt_heap::Value) -> Result<fixpt_heap::Value, String> {
    fixpt_native::direct::compile_closure(&mut rt.heap, closure)
}

/// The same where it is FX-26's (`fx-regs-fxjit-nativecc`): the driver of
/// [`compile_by_fx26_in`], within a `stage`, on the runtime alone, its
/// values rooted by hand rather than by a session's handles. FX-26 runs as
/// the front end does, within the call (`call_front_end`).
fn stage_native_fx(rt: &mut fixpt_runtime::Runtime, closure: fixpt_heap::Value) -> Result<fixpt_heap::Value, String> {
    use fixpt_heap::Value;
    use fixpt_native::direct::{fx_abandon, fx_begin, fx_emitted, fx_finish, fx_next, fx_park, fx_unpark, DirectMachine, FxEmitted};
    if DirectMachine::compiled_of(&rt.heap, closure).is_some() && rt.heap.adapted(closure).is_none() {
        return Ok(closure);
    }
    // The compiler's entry, the FX-26 procedure (`fx26-native:`, not the
    // Scheme that calls it, `READER_PREFIX`), by its global's slot, read at
    // each call: a collection while FX-26 runs may move what it holds.
    let sym = rt.heap.intern(&format!("fx26-native:{}", DIRECT_FX.1));
    let slot = rt.heap.symbol_ref(sym);
    if rt.heap.global_at(&slot).is_unbound() {
        return Err("the compiler written in FX-26 is not loaded".into());
    }
    // Collection held off from here to the end but while FX-26 runs, when
    // the compile's values are rooted (`fx_park`): what is made between is
    // not moved.
    let mut c = fx_begin(&mut rt.heap, closure)?;
    loop {
        let req = match fx_next(&rt.heap, &mut c) {
            Ok(Some(r)) => r,
            Ok(None) => break,
            Err(why) => {
                fx_abandon(&mut rt.heap, c);
                return Err(why);
            }
        };
        let heap = &mut rt.heap;
        let name = heap.make_string(&req.name);
        let lists: Vec<Value> = [&req.head, &req.hi, &req.lo, &req.ids, &req.kind, &req.a, &req.b, &req.c_hi, &req.c_lo]
            .iter()
            .map(|l| {
                let items: Vec<Value> = l.iter().map(|&x| Value::fixnum(x)).collect();
                heap.list_from(&items)
            })
            .collect();
        let lists = heap.list_from(&lists);
        let errors: Vec<Value> = req.errors.iter().map(|e| heap.make_string(e)).collect();
        let errors = heap.list_from(&errors);
        let base = heap.push_root(name);
        heap.push_root(lists);
        heap.push_root(errors);
        fx_park(heap, &mut c);
        let args = [rt.heap.root_at(base), rt.heap.root_at(base + 1), rt.heap.root_at(base + 2)];
        let make = rt.heap.global_at(&slot);
        let made = fixpt_runtime::prim::call_front_end(rt, make, &args);
        // Read before the compile takes its values back, which allocates
        // nothing, but before anything else does; then the roots let go,
        // its (`fx_park`'s, above these) too.
        // By its fields, as a product's (`compile_by_fx26_in` reads it
        // so too).
        let out = made.map(|r| {
            let heap = &rt.heap;
            let ints = |n: usize| {
                let mut out = Vec::new();
                let mut l = heap.product_field(r, n);
                while l.is_pair() {
                    let x = heap.car(l);
                    if x.is_fixnum() {
                        out.push(x.as_fixnum());
                    }
                    l = heap.cdr(l);
                }
                out
            };
            let len = heap.product_field(r, 2);
            FxEmitted {
                code: ints(1).into_iter().map(|b| b as u8).collect(),
                len: if len.is_fixnum() { len.as_fixnum() as usize } else { 0 },
                fields: ints(3),
                callouts: ints(4),
                err: heap.string_to_rust(heap.product_field(r, 5)),
                starts: ints(6),
            }
        });
        fx_unpark(&mut rt.heap, &mut c);
        rt.heap.pop_roots_to(base);
        let out = match out {
            Ok(o) => o,
            Err(e) => {
                fx_abandon(&mut rt.heap, c);
                return Err(format!("{}: {e}", DIRECT_FX.0));
            }
        };
        if let Err(why) = fx_emitted(&rt.heap, &mut c, out) {
            fx_abandon(&mut rt.heap, c);
            return Err(why);
        }
    }
    fx_finish(&mut rt.heap, c).map(|procs| procs[0].1.closure)
}

/// How `fx-regs-fxjit-nativecc` runs an expression: the thunk, compiled by
/// FX-26 already (`compile_by_fx26`), run; one it declined, said so.
fn run_native_fx(rt: &mut fixpt_runtime::Runtime, closure: fixpt_heap::Value, fuel: u64) -> fixpt_fx26::session::NativeRun {
    use fixpt_fx26::session::NativeRun;
    // Not compiled: a cellular closure, or an adapter of one (`nclosure`),
    // which is a native closure that runs it as cellular code.
    let compiled = fixpt_native::direct::DirectMachine::compiled_of(&rt.heap, closure).filter(|_| rt.heap.adapted(closure).is_none());
    let Some(p) = compiled else {
        let why = FX_DECLINED.with(|d| d.borrow_mut().take()).unwrap_or_else(|| format!("not compiled by {}", DIRECT_FX.0));
        return NativeRun::Declined(why);
    };
    fixpt_native::direct::with_machine(|m| NativeRun::Ran(m.call(rt, p, &[], fuel).map_err(|t| t.what))).unwrap_or_else(|e| NativeRun::Ran(Err(e)))
}

/// The session's runner for the native convention (a `nativecc`
/// machine): the expression's procedure compiled (`fixpt_native::direct`)
/// and called.
fn run_native(rt: &mut fixpt_runtime::Runtime, closure: fixpt_heap::Value, fuel: u64) -> fixpt_fx26::session::NativeRun {
    use fixpt_fx26::session::NativeRun;
    fixpt_native::direct::with_machine(|m| {
        let start = std::time::Instant::now();
        let compiled = m.compile(&mut rt.heap, closure);
        rt.compile_nanos += start.elapsed().as_nanos() as u64;
        let procs = match compiled {
            Ok(p) => p,
            Err(why) => return NativeRun::Declined(why),
        };
        NativeRun::Ran(m.call(rt, procs[0].1, &[], fuel).map_err(|t| t.what))
    })
    .unwrap_or_else(|e| NativeRun::Ran(Err(e)))
}

