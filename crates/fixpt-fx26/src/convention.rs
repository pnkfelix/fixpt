//! `(define-convention name clause …)` (`TODO.md` §97, `docs/research/
//! declared-conventions.md`): a declaration is accepted when its clauses,
//! each printed canonically and sorted by role, are those of a convention
//! this implementation supports (`fixpt_runtime::NATIVE_CONVENTIONS`:
//! fixpt's `native`, and the same with a barrier that calls a routine
//! before a store, `TODO.md` §347), or one with an older clause in place of
//! one (`NATIVE_CONVENTION_OLDER`, `docs/research/code-stubs.md`). The checker written in FX-26 does
//! the same (`check-program.fx`, `k-check-convention`), word for word.
//!
//! The `heap` clause (`TODO.md` §350) may be left out, meaning the first
//! convention's: the heap in its home, the state, with no allocation in line
//! stated. A convention whose `heap` clause is not the first's is of
//! another state, its heap pointer in registers (`docs/research/
//! convention-states.md`): accepted, but, until conversions between states
//! are built (§352), its name stands in no type.

use crate::error::{FxError, R};
use crate::heap_syn::{Syn, V};
use fixpt_read::{Num, Span, Sym};

const ATOMS: &str = "a convention's clause holds names, integers and lists";

/// `s` printed as both checkers print a clause: atoms apart by one space,
/// integers in decimal.
fn text(s: &Syn, name: &dyn Fn(Sym) -> String) -> R<String> {
    match &s.view() {
        // Not `#t`, `#f` or `#u`, which the reader written in FX-26 reads
        // as names.
        V::Symbol(x) if !name(*x).starts_with('#') => Ok(name(*x)),
        V::Number(Num::Int(n)) => Ok(n.to_string()),
        V::Nil => Ok("()".into()),
        V::List { items, tail: None } => {
            let parts: R<Vec<String>> = items.iter().map(|x| text(x, name)).collect();
            Ok(format!("({})", parts?.join(" ")))
        }
        _ => Err(FxError::at(s.span(), ATOMS)),
    }
}

/// A supported clause's role: its first word.
fn role_of(clause: &str) -> &str {
    let rest = &clause[1..];
    &rest[..rest.find([' ', ')']).unwrap_or(rest.len())]
}

/// The `heap` clause of a supported convention, `conv`'s lines.
fn heap_of(conv: &str) -> Option<&str> {
    conv.lines().find(|l| role_of(l) == "heap")
}

/// Whether `clauses`, the form at `span`'s, declare a native convention
/// supported; else why not, at the first clause, by role, that differs. If
/// so, whether it is of another state than the first's (`heap_of`).
pub fn check(span: Span, clauses: &[Syn], name: &dyn Fn(Sym) -> String) -> R<bool> {
    let mut ours: Vec<(String, String, Span)> = Vec::new();
    for c in clauses {
        let listed = c.list();
        let role = match listed.as_deref() {
            Some([h, ..]) if h.sym().is_some_and(|x| !name(x).starts_with('#')) => name(h.sym().expect("a symbol")),
            _ => return Err(FxError::at(c.span(), "a convention's clause is `(role …)`")),
        };
        ours.push((role, text(c, name)?, c.span()));
    }
    ours.sort_by(|a, b| a.0.cmp(&b.0));
    for w in ours.windows(2) {
        if w[0].0 == w[1].0 {
            return Err(FxError::at(w[1].2, format!("`define-convention`: two `{}` clauses", w[1].0)));
        }
    }
    // One supported, it is that one; none, why not, by the one whose
    // barrier is of the declaration's form, the routine's or the cards',
    // and whose heap is too, in its home or in registers.
    let form = |cs: &mut dyn Iterator<Item = (&str, &str)>| {
        let (mut before, mut held) = (false, false);
        for (role, text) in cs {
            before |= role == "barrier" && text.starts_with("(barrier (before-store");
            held |= role == "heap" && !text.starts_with("(heap (next (");
        }
        (before, held)
    };
    let ours_form = form(&mut ours.iter().map(|o| (o.0.as_str(), o.1.as_str())));
    let first_heap = heap_of(fixpt_runtime::NATIVE_CONVENTIONS[0]);
    let mut why = None;
    for conv in fixpt_runtime::NATIVE_CONVENTIONS {
        let held = heap_of(conv) != first_heap;
        // Its `heap` clause left out: the first's, then.
        let without;
        let theirs = if !held && !ours.iter().any(|o| o.0 == "heap") {
            without = conv.lines().filter(|l| role_of(l) != "heap").map(|l| l.to_string() + "\n").collect::<String>();
            &without[..]
        } else {
            conv
        };
        match compare(span, &ours, theirs) {
            Ok(()) => return Ok(held),
            Err(e) if form(&mut conv.lines().map(|l| (role_of(l), l))) == ours_form || why.is_none() => why = Some(e),
            Err(_) => {}
        }
    }
    Err(why.expect("a convention supported"))
}

/// Whether `ours`, sorted, are the clauses of `conv`, each its own or an
/// older one of its role; else why not, at the first that differs.
fn compare(span: Span, ours: &[(String, String, Span)], conv: &str) -> R<()> {
    let mut theirs: Vec<(&str, &str)> = conv.lines().map(|l| (role_of(l), l)).collect();
    theirs.sort_by(|a, b| a.0.cmp(b.0));
    let (mut i, mut j) = (0, 0);
    while i < ours.len() || j < theirs.len() {
        match (ours.get(i), theirs.get(j)) {
            (Some(o), Some(t)) if o.0 == t.0 => {
                if o.1 != t.1 && !fixpt_runtime::NATIVE_CONVENTION_OLDER.iter().any(|c| role_of(c) == o.0 && *c == o.1) {
                    return Err(FxError::at(o.2, format!("`define-convention`: the `{}` clause is not this implementation's: {}", o.0, t.1)));
                }
                i += 1;
                j += 1;
            }
            (Some(o), t) if t.is_none_or(|t| o.0.as_str() < t.0) => {
                return Err(FxError::at(o.2, format!("`define-convention`: this implementation's convention has no `{}` clause", o.0)));
            }
            (_, Some(t)) => {
                return Err(FxError::at(span, format!("`define-convention`: no `{}` clause, which this implementation's convention has", t.0)));
            }
            (_, None) => unreachable!("one list has more"),
        }
    }
    Ok(())
}
