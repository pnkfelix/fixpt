//! What to say about an entry while it is still being typed: the notes
//! the command-line REPL shows under the line (`fixpt-cli`'s `lineedit`)
//! and `<fx-repl>` shows on the web (`fixpt-web`). An error in a subform
//! already finished, what the argument at the cursor must be, or a
//! finished expression's value where its licence lets it run early. What
//! is typed is closed off as `fixpt_read::partial` says, and checked by the
//! checker written in Rust, all of it forgotten afterwards.

use crate::heap_syn::Form;
use crate::session::Fx26Session;
use crate::Checker;
use fixpt_read::partial::Partial;
use fixpt_read::{FileId, SyntaxProfile};

/// A remark about text still being typed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    /// The characters it is about (from, to), if it is about particular ones.
    pub span: Option<(usize, usize)>,
    pub message: String,
    /// An error rather than a hint.
    pub error: bool,
}

/// What to say about `text`, an entry not yet entered.
pub fn notes(session: &mut Fx26Session, text: &str) -> Vec<Note> {
    let Some(p) = fixpt_read::partial::partial(text, SyntaxProfile::FX26) else {
        return Vec::new();
    };
    // Leave no trace: symbols read here are forgotten afterwards, so a
    // typo never turns up as a completion.
    let mark = session.checker.interner.len();
    let notes = speculative_notes(session, text, &p);
    session.checker.interner.truncate(mark);
    notes
}

/// Where a `,help` hole is in `form`, if `form` is an application with one.
pub fn hole_position(c: &mut Checker, form: &Form) -> Option<(Vec<Form>, usize)> {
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

/// The entries waiting, and what for, as a line.
pub fn pending_line(session: &mut Fx26Session) -> String {
    let quote = |ns: &[String]| ns.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
    let defines: Vec<String> = session.pending.iter().flat_map(|p| p.defines.clone()).collect();
    format!("; pending: {}, awaiting definitions of: {}", quote(&defines), quote(&session.awaiting()))
}

fn speculative_notes(session: &mut Fx26Session, text: &str, p: &Partial) -> Vec<Note> {
    let notes = speculative_notes_now(session, text, p);
    if !notes.is_empty() || session.pending.is_empty() {
        return notes;
    }
    // Nothing else to say: what is waiting, and for what.
    let line = pending_line(session);
    vec![Note { span: None, message: line.trim_start_matches("; ").to_string(), error: false }]
}

fn speculative_notes_now(session: &mut Fx26Session, text: &str, p: &Partial) -> Vec<Note> {
    // A macro defined in what is typed is defined for it alone.
    let kept = session.checker.macros_kept();
    let notes = speculative_notes_read(session, text, p);
    session.checker.macros_put_back(kept);
    notes
}

fn speculative_notes_read(session: &mut Fx26Session, text: &str, p: &Partial) -> Vec<Note> {
    // Read as the next entry would be, its places past the session's text.
    let Ok((forms, base)) = session.read_trial(&p.closed) else { return Vec::new() };
    // A finished entry of types that names types not defined yet would wait,
    // or complete what is waiting: said before what checking it alone finds.
    if p.finished(text) {
        use crate::session::Consider;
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
        // In characters past `base` (`crate::chars`); `believe` and
        // `char_span` take bytes of what is typed.
        let typed = e.span.start as usize >= base && e.span.file == FileId(0);
        let (start, end) = (e.span.start as usize - if typed { base } else { 0 }, e.span.end as usize - if typed { base } else { 0 });
        let (start, end) = (crate::chars::byte_at(&p.closed, start), crate::chars::byte_at(&p.closed, end));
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
        use crate::session::Speculation;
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
    judge: &mut dyn FnMut(&crate::FxError) -> Option<Note>,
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
