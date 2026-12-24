//! Syscalls (`docs/research/syscalls.md`): `(define-syscall name "host"
//! type)` and `(define-optional-syscall name "host" type)`, declared only
//! by a runtime's own code, and `(syscall-available? name)`.
//!
//! A declaration is checked alone, never against a runtime: the form, the
//! type's shape, its effect, the types that cross, where it is. Its type is
//! then printed in canonical form, and the declaration expands into two
//! forms, each given that text: its run, which notes `NAME` in the
//! runtime's own table of syscalls declared (`%syscall-declare`), for a
//! required one after its check (`%syscall-require`); and `NAME`'s
//! definition, a procedure that calls the runtime by host name
//! (`%syscallN`). `(syscall-available? NAME)` asks that table by name
//! (`%syscall-declared?`), which no program can write: only a declaration's
//! run, which only a runtime's own code may hold (`docs/research/
//! syscalls.md`, "The runtime's table"). The checker written in FX-26 does
//! the same (`check-program.fx`, `k-define-syscall`), word for word.

use crate::ast::{Atom, Effect, IoKind, Kind, Region, Ty, TyId, D};
use crate::check::Checker;
use crate::error::{FxError, R};
use crate::top::Top;
use crate::heap_syn::{Syn, V};
use fixpt_read::Span;
use fixpt_hash::HashMap;

/// The most arguments a syscall takes (`fixpt_runtime::syscall::MAX_ARGS`).
pub const MAX_ARGS: usize = 6;

const SHAPE: &str = "a syscall's type is a `subr`, or a `poly` over regions only of one";
const CROSSING: &str =
    "a syscall takes and gives only `int`, `i64`, `u64`, `bool`, `char`, `unit`, `string`, `(flatarrayof i64 r)` and `(bytevectorof r)`";
const EFFECTS: &str =
    "a syscall's effect holds only reads, writes and allocations of its regions, I/O, `spin` and `nondet`";
const HOST: &str = "a syscall's host name is a string, `namespace:name/version`";

/// Whether `s` is a host name: a namespace, a colon, a name, a slash and a
/// version, the first two of lower-case letters, digits and `-`, the
/// version a number from 1.
pub fn valid_host(s: &str) -> bool {
    let part = |p: &str| !p.is_empty() && p.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-');
    let Some((ns, rest)) = s.split_once(':') else { return false };
    let Some((name, version)) = rest.rsplit_once('/') else { return false };
    part(ns)
        && part(name)
        && !version.is_empty()
        && version.bytes().all(|b| b.is_ascii_digit())
        && !version.starts_with('0')
}

/// A syntax tree's text, as the canonical form prints it: atoms apart by
/// one space, no other whitespace.
pub fn text(s: &Syn, name: &dyn Fn(fixpt_read::Sym) -> String) -> String {
    match &s.view() {
        V::Symbol(x) => name(*x),
        V::Nil => "()".to_string(),
        V::List { items, .. } => {
            let parts: Vec<String> = items.iter().map(|i| text(i, name)).collect();
            format!("({})", parts.join(" "))
        }
        _ => unreachable!("a canonical type holds names and lists"),
    }
}

/// The names a canonical type and a declaration's expansion are made of.
const NAMES: &[&str] = &[
    "poly", "region", "subr", "maxeff", "read", "write", "alloc", "io", "spin", "nondet", "flatarrayof", "bytevectorof", "i64",
    "lambda", "the", "begin", "define", "bool", "string", "pure", "%syscall-require", "%syscall-declare",
];

impl Checker {
    /// Each of `NAMES`, the region binders `r1` to `rn` and the parameters
    /// `x1` to `xn`, the `%syscallN`s and the I/O kinds, interned.
    fn syscall_names(&mut self, n: usize) -> HashMap<String, fixpt_read::Sym> {
        let mut all: Vec<String> = NAMES.iter().map(|s| s.to_string()).collect();
        all.extend((1..=n.max(MAX_ARGS)).flat_map(|i| [format!("r{i}"), format!("x{i}")]));
        all.extend((0..=MAX_ARGS).map(|i| format!("%syscall{i}")));
        all.extend(IoKind::ALL.iter().map(|k| k.name().to_string()));
        all.into_iter().map(|s| (s.clone(), self.interner.intern(&s))).collect()
    }

    /// `(define-syscall name "host" type)` (`required`), or
    /// `(define-optional-syscall …)`: checked, then the definition it
    /// expands into, checked as a module file built in is.
    pub(crate) fn define_syscall(&mut self, form: &Syn, items: &[Syn], required: bool) -> R<Top> {
        let span = form.span();
        let what = if required { "define-syscall" } else { "define-optional-syscall" };
        if self.in_built_in == 0 && !self.syscalls {
            return Err(FxError::at(span, "syscalls are declared only by a runtime's own code"));
        }
        let [_, name, host, ty] = items else {
            return Err(FxError::at(span, format!("`({what} name \"host-name\" type)`")));
        };
        let name = name.sym().ok_or_else(|| FxError::at(name.span(), "expected a name"))?;
        let host_name = match &host.view() {
            V::Str(h) if valid_host(h) => h.clone(),
            _ => return Err(FxError::at(host.span(), HOST)),
        };
        let t = self.parse_type_syn(ty)?;
        let binders = match self.arena.get(self.arena.resolve(t)) {
            Ty::Poly { binders, .. } => binders.len(),
            _ => 0,
        };
        let names = self.syscall_names(binders);
        let canonical = self.canonical(&names, t, ty.span(), span)?;
        let canonical_text = text(&canonical, &|s| self.interner.name(s).to_string());
        let (run, def) = self.syscall_expansion(&names, span, name, &host_name, &canonical, &canonical_text, required);
        self.in_built_in += 1;
        // Its run first, hidden as a loaded file's global is (`hoisted`).
        let first = self.top_syn(&run);
        let top = first.and_then(|first| {
            self.hoisted.push((first, crate::heap_syn::Form::new(run)));
            self.top_syn(&def)
        });
        self.in_built_in -= 1;
        top
    }

    /// `(syscall-available? name)`: whether the runtime's own code declared
    /// a syscall of the name, at a type the runtime has, asked of the
    /// runtime's table, the standard `%syscall-declared?` whatever the
    /// program names so: `((with #%fx %syscall-declared?) "name")`.
    pub(crate) fn syscall_available_form(&mut self, form: &Syn, items: &[Syn]) -> R<Syn> {
        let usage = "`(syscall-available? name)`";
        let [_, name] = items else {
            return Err(FxError::at(form.span(), usage));
        };
        let Some(n) = name.sym() else { return Err(FxError::at(name.span(), usage)) };
        let span = form.span();
        let sym = |c: &mut Self, s: &str| Syn::named(span, s, &mut c.interner);
        let asks = Syn::lst(span, vec![sym(self, "with"), sym(self, "#%fx"), sym(self, "%syscall-declared?")]);
        let named = Syn::datum(span, V::Str(self.interner.name(n).to_string()));
        Ok(Syn::lst(span, vec![asks, named]))
    }

    /// The forms a declaration is, its type `canonical`, `TEXT` printed,
    /// `LABEL` being `syscall NAME ("HOST")`:
    ///
    /// ```text
    /// (%syscall-declare LABEL "NAME" HOST TEXT)
    /// (define NAME TYPE (lambda ((x1 P1) …) (the R (%syscallN LABEL HOST TEXT x1 …))))
    /// ```
    ///
    /// for a required one the first `(begin (%syscall-require LABEL HOST
    /// TEXT) (%syscall-declare …))`; every part of the type the canonical
    /// form's. A `poly`'s
    /// binders are in scope in its definition, which is checked against its
    /// body.
    #[allow(clippy::too_many_arguments)]
    fn syscall_expansion(
        &self,
        names: &HashMap<String, fixpt_read::Sym>,
        span: Span,
        name: fixpt_read::Sym,
        host: &str,
        canonical: &Syn,
        text: &str,
        required: bool,
    ) -> (Syn, Syn) {
        let sym = |s: &str| Syn::symbol(span, names[s], &self.interner);
        let string = |s: &str| Syn::datum(span, V::Str(s.to_string()));
        let list = |items: Vec<Syn>| Syn::lst(span, items);
        let label = format!("syscall {} (\"{host}\")", self.interner.name(name));
        let parts = |s: &Syn| s.list().as_deref().expect("canonical").to_vec();
        let subr = match &parts(canonical)[..] {
            [h, _, body] if h.sym().is_some_and(|h| self.interner.name(h) == "poly") => body.clone(),
            _ => canonical.clone(),
        };
        let [_, _, params, result] = &parts(&subr)[..] else { unreachable!("a canonical `subr`") };
        let params = parts(params);
        let xs: Vec<Syn> = (1..=params.len()).map(|i| sym(&format!("x{i}"))).collect();
        // The call at the declared effect: `%syscallN`'s, a binder, so given.
        let [_, effect, ..] = &parts(&subr)[..] else { unreachable!("a canonical `subr`") };
        let strings = [sym("string"), sym("string"), sym("string")].into_iter().chain(params.iter().cloned());
        let at = list(vec![sym("subr"), effect.clone(), list(strings.collect()), result.clone()]);
        let op = list(vec![sym("the"), at, sym(&format!("%syscall{}", params.len()))]);
        let call = [op, string(&label), string(host), string(text)];
        let call = list(call.into_iter().chain(xs.iter().cloned()).collect());
        let typed = params.iter().zip(&xs).map(|(p, x)| list(vec![x.clone(), p.clone()])).collect();
        let value = list(vec![sym("lambda"), list(typed), list(vec![sym("the"), result.clone(), call])]);
        let declare = list(vec![sym("%syscall-declare"), string(&label), string(self.interner.name(name)), string(host), string(text)]);
        let run = match required {
            true => {
                let check = list(vec![sym("%syscall-require"), string(&label), string(host), string(text)]);
                list(vec![sym("begin"), check, declare])
            }
            false => declare,
        };
        (run, list(vec![sym("define"), Syn::symbol(span, name, &self.interner), canonical.clone(), value]))
    }

    /// Type `t`, a syscall's, in canonical form (`docs/fx26.md`,
    /// "Syscalls"): every name expanded, effects flattened, deduplicated and
    /// sorted by their text, region binders `r1`, `r2`, … in order.
    /// Refused, at `at`, where it is not a syscall's type.
    fn canonical(&self, names: &HashMap<String, fixpt_read::Sym>, t: TyId, at: Span, span: Span) -> R<Syn> {
        let sym = |s: &str| Syn::symbol(span, names[s], &self.interner);
        let list = |items: Vec<Syn>| Syn::lst(span, items);
        let fail = |m: &str| FxError::at(at, m);
        let t = self.arena.resolve(t);
        let (binders, body) = match self.arena.get(t).clone() {
            Ty::Poly { binders, body } => (binders, self.arena.resolve(body)),
            _ => (Vec::new(), t),
        };
        let mut renamed = HashMap::default();
        let mut written = Vec::new();
        for (i, (v, k)) in binders.iter().enumerate() {
            if *k != Kind::Region {
                return Err(fail(SHAPE));
            }
            let n = format!("r{}", i + 1);
            written.push(list(vec![sym(&n), sym("region")]));
            renamed.insert(*v, n);
        }
        let Ty::Subr { conv, effect, params, result, spec } = self.arena.get(body).clone() else {
            return Err(fail(SHAPE));
        };
        // Called as the program calls any procedure: no `conv` but its own.
        if conv != self.conv_default || spec.is_some() {
            return Err(fail(SHAPE));
        }
        if params.len() > MAX_ARGS {
            return Err(fail(&format!("a syscall takes at most {MAX_ARGS} arguments")));
        }
        let region = |r: Region| match r {
            Region::Var(v) => renamed.get(&v).map(|n| sym(n)).ok_or_else(|| fail("a syscall's regions are its `poly`'s")),
            _ => Err(fail("a syscall's regions are its `poly`'s")),
        };
        let crossing = |p: TyId| -> R<Syn> {
            let p = self.arena.resolve(p);
            match self.arena.get(p).clone() {
                Ty::Base(b) if ["int", "i64", "u64", "bool", "char", "unit", "string"].contains(&self.interner.name(b)) => {
                    Ok(Syn::symbol(span, b, &self.interner))
                }
                Ty::Named { which: crate::check::FLATARRAYOF_INDEX, args } => match &args[..] {
                    [D::Type(e), D::Region(r)]
                        if matches!(self.arena.get(self.arena.resolve(*e)), Ty::Base(b) if self.interner.name(*b) == "i64") =>
                    {
                        Ok(list(vec![sym("flatarrayof"), sym("i64"), region(*r)?]))
                    }
                    _ => Err(fail(CROSSING)),
                },
                Ty::Named { which: crate::check::BYTEVECTOROF_INDEX, args } => match &args[..] {
                    [D::Region(r)] => Ok(list(vec![sym("bytevectorof"), region(*r)?])),
                    _ => Err(fail(CROSSING)),
                },
                _ => Err(fail(CROSSING)),
            }
        };
        let effect = self.canonical_effect(&effect, &region, &sym, &list, &fail)?;
        let params = params.iter().map(|p| crossing(*p)).collect::<R<Vec<_>>>()?;
        let subr = list(vec![sym("subr"), effect, list(params), crossing(result)?]);
        Ok(match binders.is_empty() {
            true => subr,
            false => list(vec![sym("poly"), list(written), subr]),
        })
    }

    /// A syscall's effect, canonical: its atoms' texts sorted, each once;
    /// none `pure`, one alone, else in a `maxeff`.
    fn canonical_effect(
        &self,
        effect: &Effect,
        region: &dyn Fn(Region) -> R<Syn>,
        sym: &dyn Fn(&str) -> Syn,
        list: &dyn Fn(Vec<Syn>) -> Syn,
        fail: &dyn Fn(&str) -> FxError,
    ) -> R<Syn> {
        let mut atoms = Vec::new();
        for a in effect.0.iter() {
            atoms.push(match *a {
                Atom::Read(r) => list(vec![sym("read"), region(r).map_err(|_| fail(EFFECTS))?]),
                Atom::Write(r) => list(vec![sym("write"), region(r).map_err(|_| fail(EFFECTS))?]),
                Atom::Alloc(r) => list(vec![sym("alloc"), region(r).map_err(|_| fail(EFFECTS))?]),
                Atom::Io(k) => list(vec![sym("io"), sym(k.name())]),
                Atom::Spin => sym("spin"),
                Atom::Nondet => sym("nondet"),
                Atom::Stage => sym("stage"),
                _ => return Err(fail(EFFECTS)),
            });
        }
        let name = |s: fixpt_read::Sym| self.interner.name(s).to_string();
        let mut texts: Vec<(String, Syn)> = atoms.into_iter().map(|a| (text(&a, &name), a)).collect();
        texts.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        texts.dedup_by(|a, b| a.0 == b.0);
        let mut atoms: Vec<Syn> = texts.into_iter().map(|(_, a)| a).collect();
        Ok(match atoms.len() {
            0 => sym("pure"),
            1 => atoms.pop().expect("one"),
            _ => list(std::iter::once(sym("maxeff")).chain(atoms).collect()),
        })
    }
}
