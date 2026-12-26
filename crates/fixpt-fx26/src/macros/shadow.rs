//! One checker for macros, step 3: shadow mode
//! (`docs/research/macros-one-checker.md`; the user's "Turn on shadow
//! mode", 2026-12-20). Each `syntax-rules` clause is elaborated as it is
//! checked (`FIXPT_MACRO_SHADOW`, on by default), and each elaboration
//! checked by FX-26's checker after the library; Herman's checker decides,
//! and each macro the two judge differently is said, one line
//! (`fixpt_runtime::syscall::shadow_said`). A clause not elaborated yet
//! says nothing of its macro. Both front ends' elaborations are judged here:
//! the Rust one's as each definition is made (`Macros::define_written`),
//! checked by the Rust checker; the FX-26 one's after its checker is done
//! (`syn::check_with_fx26_checker`), checked by the FX-26 checker.

use std::collections::BTreeMap;

/// Each macro whose clauses' elaborations are `lines` (`elaborated: `name`:
/// …`, as both front ends report them, the name as the writer writes it,
/// [`said_name`]), judged by the one checker, `check`
/// the elaborated definition after the library, beside Herman's verdict on
/// the definition they are of, `refused`: a line for each the two judge
/// differently, by its name. One a clause of which is not elaborated: none.
pub fn verdicts(lines: &[String], refused: bool, mut check: impl FnMut(&str) -> Result<(), String>) -> Vec<String> {
    let mut by: BTreeMap<&str, (bool, Option<String>)> = BTreeMap::new();
    let mut seen = fixpt_hash::HashSet::default();
    for l in lines {
        let Some((name, body)) = l.strip_prefix("elaborated: `").and_then(said_name) else { continue };
        if !seen.insert(l) {
            continue;
        }
        let (not, why) = by.entry(name).or_default();
        if *not || why.is_some() {
            continue;
        }
        if body.starts_with("not elaborated: ") {
            *not = true;
        } else if let Some(w) = body.strip_prefix("refused: ") {
            *why = Some(w.to_string());
        } else if let Err(w) = check(body) {
            *why = Some(w.replace('\n', " "));
        }
    }
    let mut out = Vec::new();
    for (name, (not, why)) in by {
        match (not, refused, why) {
            (true, ..) => {}
            (false, false, Some(why)) => out.push(format!("shadow: `{name}`: Herman's checker accepts it, and the one checker refuses it: {why}")),
            (false, true, None) => out.push(format!("shadow: `{name}`: Herman's checker refuses it, and the one checker accepts it")),
            _ => {}
        }
    }
    out
}

/// `rest`, after a line's ``elaborated: ` ``: the macro's name, as the writer
/// writes a symbol, and what follows its `` `: ``. The name is read to its
/// closing bar if it has bars, else to the first `` ` `` (which a name
/// written without bars has none of), so that no name is taken for part of
/// the line (`TODO.md` §366: a macro `|my: id|` was split at its `: `).
fn said_name(rest: &str) -> Option<(&str, &str)> {
    let end = match rest.strip_prefix('|') {
        Some(barred) => {
            let mut chars = barred.char_indices();
            loop {
                match chars.next()? {
                    (_, '\\') => {
                        chars.next()?;
                    }
                    (i, '|') => break i + 2,
                    _ => {}
                }
            }
        }
        None => rest.find('`')?,
    };
    Some((&rest[..end], rest[end..].strip_prefix("`: ")?))
}

/// Elaborated definition `body` checked by the Rust checker, after `lib`, the
/// library (`Macros::kernel_library`, then `macros-library-prelude.fx`): in
/// a checker of its own that has checked the library, once on this thread
/// for each library, `body` checked in a scratch scope over it, so that
/// none of it stays. Both are the front end's own text, which it wrote
/// (`heap_syn::own_texts`): an alias, `§~K.N:x`, reads.
pub(crate) fn rust_check(lib: &str, body: &str) -> Result<(), String> {
    crate::heap_syn::own_texts(|| rust_check_own(lib, body))
}

/// [`rust_check`], reading the front end's own text.
fn rust_check_own(lib: &str, body: &str) -> Result<(), String> {
    thread_local! {
        static CHECKED: std::cell::RefCell<Option<(String, Result<crate::check::Checker, String>)>> = const { std::cell::RefCell::new(None) };
    }
    CHECKED.with(|k| {
        let mut k = k.borrow_mut();
        if k.as_ref().is_none_or(|(l, _)| l != lib) {
            let mut c = crate::check::Checker::with_convention(crate::ast::Conv::Cellular);
            let r = crate::compare::check_with_rust_checker(&mut c, lib).map(|_| c).map_err(|e| format!("the library: {}", e.message));
            *k = Some((lib.to_string(), r));
        }
        match &mut k.as_mut().expect("made").1 {
            Err(e) => Err(e.clone()),
            Ok(c) => c.scratch(|c| crate::compare::check_with_rust_checker(c, body)).map(|_| ()).map_err(|e| e.message.to_string()),
        }
    })
}
