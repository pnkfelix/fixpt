//! Both checkers and both compilers on one program, side by side: what the
//! agreement tests compare, and what `fixpt check` and `fixpt compile` show.

use crate::check::Checker;
use crate::error::R;
use crate::session::Fx26Session;
use crate::syn::Checked26;
use crate::top::Top;
use fixpt_heap::Value;
use fixpt_read::FileId;

/// One checker for macros, step 2b: the kernel's forms as constructors over
/// worlds, as the Rust expander says them (`Macros::kernel_worlds`).
pub fn rust_kernel_worlds(c: &mut Checker) -> Vec<String> {
    c.syn(|c| crate::macros::Macros::kernel_worlds(&mut c.interner))
}

/// One checker for macros, step 2b: the library of syntax's types and
/// constructors, as the Rust expander writes it (`Macros::kernel_library`),
/// and each constructor it cannot write yet, and why.
pub fn rust_kernel_library(c: &mut Checker) -> (String, Vec<String>) {
    c.syn(|c| crate::macros::Macros::kernel_library(&mut c.interner))
}

/// What the Rust checker makes of `text`, as the FX-26 one says it (see
/// [`Checked26`]); under redefinition, each form with what it runs again.
pub fn check_with_rust_checker(c: &mut Checker, text: &str) -> Checked26 {
    let forms = c.read_in(FileId(0), text)?;
    let done = c.declare_ahead(&forms)?;
    let mut out: Vec<String> = c.types_defined_again(&forms).into_iter().map(|(n, _)| crate::top::type_again_warning(c.interner.name(n))).collect();
    for (f, done) in forms.iter().zip(done) {
        if done {
            // Declared ahead, not shaped: noted, its shapes none.
            c.syn(|c| c.declared_noted(&f.get()));
            continue;
        }
        // Not the hidden definitions of the files it loads (`hoisted`),
        // which the program does not name.
        for (top, _) in c.top_defining(f)?.run {
            match top {
                // Not named by its own module's descriptions (`print_self`).
                // Not a macro's template's check, which the program does
                // not name (`Macros::template_checks`).
                // Nor a load's hidden global written out, `(define
                // %shared:key (%loaded …))`, which only a load defines.
                Top::Define { name, .. } if crate::macros::template_check(c.interner.name(name)) || c.shared_globals.contains(&name) => {}
                Top::Define { name, ty, effect, .. } => {
                    c.print_self.set(Some(name));
                    out.push(format!("define {} : {} ! {}", c.interner.name(name), c.show_ty(ty), c.show_effect(&effect)));
                    c.print_self.set(None);
                }
                Top::DefineRec { bindings, .. } => {
                    for (name, ty, _) in bindings {
                        c.print_self.set(Some(name));
                        out.push(format!("define {} : {} ! pure", c.interner.name(name), c.show_ty(ty)));
                        c.print_self.set(None);
                    }
                }
                Top::Exp(k) => out.push(format!("{} ! {}", c.show_ty(k.ty), c.show_effect(&k.effect))),
                _ => {}
            }
        }
    }
    Ok(out)
}

/// Each name the Rust checker defines of `text`, in order, a `define-rec`'s
/// each, and its type's rep in its binary form (`Checker::export_ty`,
/// `docs/research/heap-types.md`), or `None` where export declines it; and
/// the error of the form refused, which ends them (`fixpt check --reps`).
/// The forms as [`check_with_rust_checker`] takes them.
pub fn rust_reps(c: &mut Checker, text: &str) -> (Vec<(String, Option<Vec<u8>>)>, Option<crate::error::FxError>) {
    let mut out = Vec::new();
    let forms = match c.read_in(FileId(0), text) {
        Ok(forms) => forms,
        Err(e) => return (out, Some(e)),
    };
    let done = match c.declare_ahead(&forms) {
        Ok(done) => done,
        Err(e) => return (out, Some(e)),
    };
    for (f, done) in forms.iter().zip(done) {
        if done {
            continue;
        }
        let run = match c.top_defining(f) {
            Ok(d) => d.run,
            Err(e) => return (out, Some(e)),
        };
        for (top, _) in run {
            let tys = match top {
                Top::Define { name, ty, .. } => vec![(name, ty)],
                Top::DefineRec { bindings, .. } => bindings.iter().map(|(n, t, _)| (*n, *t)).collect(),
                _ => continue,
            };
            for (n, t) in tys {
                let rep = c.export_ty(t).ok().map(|ex| fixpt_reps::binary::encode(&ex.rep));
                out.push((c.interner.name(n).to_string(), rep));
            }
        }
    }
    (out, None)
}

/// `s` with each `(maxeff …)`'s atoms sorted, as the two checkers may list
/// them in different orders.
pub fn canonical(s: &str) -> String {
    let mut out = String::new();
    let mut rest = s;
    while let Some(i) = rest.find("(maxeff ") {
        out.push_str(&rest[..i]);
        let inner = &rest[i + "(maxeff ".len()..];
        let (mut depth, mut end, mut items, mut start) = (0, inner.len(), Vec::new(), 0);
        for (j, c) in inner.char_indices() {
            match c {
                '(' => depth += 1,
                ')' if depth == 0 => {
                    end = j;
                    break;
                }
                ')' => depth -= 1,
                ' ' if depth == 0 => {
                    items.push(&inner[start..j]);
                    start = j + 1;
                }
                _ => {}
            }
        }
        items.push(&inner[start..end]);
        items.sort();
        out.push_str(&format!("(maxeff {})", items.join(" ")));
        rest = &inner[(end + 1).min(inner.len())..];
    }
    out.push_str(rest);
    out
}

/// [`canonical`] on each line, and on the error's message.
pub fn canonical_checked(r: Checked26) -> Checked26 {
    r.map(|ls| ls.iter().map(|l| canonical(l)).collect()).map_err(|mut e| {
        e.message = canonical(&e.message).into();
        e
    })
}

/// Whether two checkers' errors are one: their messages, where each is
/// said, and the uses of macros that made the text there, each where it is
/// and whether its clause was checked once (not the numbers the two
/// expanders gave their expansions).
pub fn same_error(a: &crate::FxError, b: &crate::FxError) -> bool {
    let place = |s: fixpt_read::Span| (s.file, s.start, s.end);
    let uses = |s: fixpt_read::Span| fixpt_read::expansion_trace(s).into_iter().map(|u| (u.name, place(u.at), u.typed)).collect::<Vec<_>>();
    a.message == b.message && place(a.span) == place(b.span) && uses(a.span) == uses(b.span)
}

/// Both checkers on `text`, canonical: the FX-26 one's, then the Rust
/// one's, with `s`'s convention. The outer error is the FX-26 front end
/// failing to read or parse.
pub fn both_checkers(s: &mut Fx26Session, text: &str) -> R<(Checked26, Checked26)> {
    // With `FIXPT_TIME_PHASES` set, how long each checker took.
    let timing = std::env::var_os("FIXPT_TIME_PHASES").is_some();
    let started = std::time::Instant::now();
    // The Rust checker first, so that the FX-26 front end can be told what
    // each top-level `include` gives, which only a checker knows; of the
    // session's heap, its transformers in the session's phase-1 namespace,
    // which the FX-26 one's are called in too.
    let rust = s.fresh(|mut c| {
        let rust = canonical_checked(check_with_rust_checker(&mut c, text));
        tell_front_end(&mut c, text);
        rust
    });
    let between = std::time::Instant::now();
    let fx26 = canonical_checked(s.check_with_own_checker(text)?);
    if timing {
        eprintln!("; the Rust checker {:.3} s, the FX-26 checker {:.3} s", (between - started).as_secs_f64(), between.elapsed().as_secs_f64());
    }
    Ok((fx26, rust))
}

/// What the FX-26 front end is told of `text` before it parses it, which
/// only a checker knows, `c` having checked it: what each top-level
/// `include` gives (`includes_given`). The standard bindings' names, which
/// a file's macro may name, it is told at every text (`syn::standard_names`).
pub fn tell_front_end(c: &mut Checker, text: &str) {
    crate::syn::set_includes(includes_given(c, text));
}

/// Each top-level `include` of `text`, checked by `c`: where it starts,
/// and the names of what its module gives (`Checker::include_names`); or
/// why it is refused, and where.
pub fn includes_given(c: &mut Checker, text: &str) -> Vec<crate::syn::IncludeGiven> {
    // The whole text read again, as it was first: from no macros, which
    // reading it defines again (an `import-with-syntax`'s, refused as
    // defined already otherwise); those the check left, put back.
    let kept = c.macros_kept();
    c.macros_put_back(c.macros_none());
    let forms = c.read_in(FileId(0), text);
    c.macros_put_back(kept);
    let Ok(forms) = forms else { return Vec::new() };
    let mut out = Vec::new();
    for f in &forms {
        let span = f.span();
        match c.syn(|c| c.include_names(&f.get())) {
            Ok(Some((_, vals, types, effects))) => {
                let names = |ns: Vec<fixpt_read::Sym>| ns.iter().map(|n| c.interner.name(*n).to_string()).collect();
                out.push(crate::syn::IncludeGiven { at: span.start, names: [names(vals), names(types), names(effects)], why: String::new(), why_at: span.start, why_end: span.end });
            }
            Ok(None) => {}
            Err(e) => out.push(crate::syn::IncludeGiven { at: span.start, names: Default::default(), why: e.message.into(), why_at: e.span.start, why_end: e.span.end }),
        }
    }
    out
}

/// Both compilers' code for `text`, disassembled, with register code: the
/// FX-26 one's, given what the Rust checker found, then the Rust one's; or
/// why either made none. The outer error is the program not checking.
pub fn both_compilers(s: &mut Fx26Session, text: &str) -> R<(Result<String, String>, Result<String, String>)> {
    both_compilers_declining(s, text, false).map(|(fx26, rust, _)| (fx26, rust))
}

/// `both_compilers`, and a line for each procedure the Rust compiler made
/// no register code for, and why: such a procedure runs as cellular code,
/// however it is called. With `full`, every literal in full, exactly
/// (`fixpt_runtime::literal`).
#[allow(clippy::type_complexity)]
pub fn both_compilers_declining(s: &mut Fx26Session, text: &str, full: bool) -> R<(Result<String, String>, Result<String, String>, String)> {
    let shown = |heap: &fixpt_heap::Heap, w: Value| match full {
        true => fixpt_runtime::disasm::disassemble_full(heap, w, None),
        false => fixpt_runtime::disasm::disassemble(heap, w),
    };
    let mut c = s.fresh_checker();
    let forms = c.read_in(FileId(0), text)?;
    let done = c.declare_ahead(&forms)?;
    let mut tops = Vec::new();
    for (f, done) in forms.iter().zip(done) {
        if !done {
            tops.extend(c.top_all(f)?);
        }
    }
    s.load_own_pieces()?;
    let limit = s.step_limit();
    s.scheme.set_step_limit(None);
    let out = s.scheme.scope(|sc| {
        let facts = crate::syn::rust_facts_in(sc, FileId(0), text, c.conv_default, c.syscalls)?;
        let fx26 = crate::syn::compile_to_word_with_registers(sc, FileId(0), text, facts)?;
        let fx26 = fx26.map(|w| {
            let mut text = String::new();
            sc.make(|m| {
                let w = m.get(w);
                text = shown(m.heap(), w);
                w
            });
            text
        });
        let mut rust = Err(String::new());
        let mut declined = String::new();
        sc.make(|m| {
            let mut comp = crate::cellular::Compiler::new(m.heap(), &c, text);
            comp.registers = true;
            let word = comp.program(&tops);
            declined =
                comp.register_report.iter().filter_map(|(n, why)| why.as_ref().map(|w| format!("; `{n}`: no register code: {w}\n"))).collect();
            drop(comp);
            rust = word.map(|w| shown(m.heap(), w));
            Value::NULL
        });
        Ok((fx26, rust, declined))
    });
    s.scheme.set_step_limit(limit);
    out
}
