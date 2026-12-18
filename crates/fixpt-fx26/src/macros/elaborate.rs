//! One checker for macros, step 2b (`docs/research/macros-one-checker.md`):
//! a `syntax-rules` clause's template elaborated into the library's
//! constructors (`worlds::library`), a definition of the type step 2a gives
//! the clause, for FX-26's checker to check (the shadow mode, step 3).
//!
//! The template is matched against the constructors' signatures by its
//! structure (pairs, `()`, words); each part is elaborated at its
//! parameter's type. Worlds are proposed by unification and written out,
//! each constructor applied to its worlds by `proj` (FX-26 infers no world
//! that only a result has). The proposal decides nothing: FX-26's checker
//! checks the whole, annotated term, and where unification fails the
//! proposal is kept as it is, for the checker to refuse.
//!
//! Where a signature says only `defn`, not what a use defines, what the
//! template defines is its result: the world after it is proposed with the
//! rest (each use's definitions are checked where it is, as Herman's are).
//! So is where a binder starts, where no part is in its scope: the signature
//! says nothing of where it is, and the template places it. The world after
//! it is its own, as every use's binder's is.
//!
//! A template's own binder is made by `m-fresh`, rank 2: a world `fN` of its
//! own, which alone lies above the one before it, so code of that one placed
//! under it is weakened (`m-weaken`), and a use's binder never is (decision
//! A). Its names are found by a first pass, which elaborates, binding them,
//! and is thrown away; the second elaborates with them known.
//!
//! Not yet: uses of macros, ellipses, descriptions with parts, typed holes,
//! a description's own binders; each said "not elaborated" and why.

use super::worlds::{self, Built, Entry, Said, Tree};
use super::STy;
use crate::heap_syn::{Shape, Syn};
use fixpt_hash::HashMap;
use fixpt_read::Interner;

/// A world: one of the clause's, or one proposed, numbered.
#[derive(Clone, Debug, PartialEq)]
enum W {
    Rigid(String),
    Var(usize),
}

/// A type of the library, read from a translation's text.
#[derive(Clone, Debug)]
enum Ty {
    /// `code`, `binder`, … and its worlds.
    Sort(String, Vec<W>),
    /// A family, by its shape's text, and its worlds.
    Fam(String, Vec<W>),
    Datum,
    Other(String),
}

/// A term: a parameter, a quoted datum, or a constructor applied to its
/// worlds and its arguments.
enum Term {
    Var(String),
    Quote(String),
    App(String, Vec<W>, Vec<Term>),
    /// An own binder made, its name, the world it is from, and its own
    /// world, around what is in its scope.
    Fresh(String, W, String, Box<Term>),
}

/// The library, indexed: each constructor's entry, by the kernel form or
/// definition it builds (its members in order), or by its family.
pub(crate) struct Lib<'a> {
    entries: &'a [Entry],
    forms: HashMap<String, Vec<usize>>,
    definitions: HashMap<String, Vec<usize>>,
    members: HashMap<String, Vec<(usize, usize)>>,
    fam: Box<dyn Fn(&str) -> String + 'a>,
    families: &'a [(String, STy)],
}

impl<'a> Lib<'a> {
    pub(crate) fn new(entries: &'a [Entry], families: &'a [(String, STy)]) -> Lib<'a> {
        let mut forms: HashMap<String, Vec<usize>> = HashMap::default();
        let mut definitions: HashMap<String, Vec<usize>> = HashMap::default();
        let mut members: HashMap<String, Vec<(usize, usize)>> = HashMap::default();
        for (i, e) in entries.iter().enumerate() {
            match &e.built {
                Built::Form(n) => forms.entry(base(n)).or_default().push(i),
                Built::Definition(n) => definitions.entry(base(n)).or_default().push(i),
                Built::Member(t, j) => members.entry(t.clone()).or_default().push((*j, i)),
            }
        }
        for v in forms.values_mut().chain(definitions.values_mut()) {
            v.sort_by_key(|i| name_of(&entries[*i].built));
        }
        for v in members.values_mut() {
            v.sort_unstable();
        }
        Lib { entries, forms, definitions, members, fam: Box::new(worlds::fam_namer(families)), families }
    }

    /// Constructor `i`'s name in the library.
    fn ctor(&self, i: usize) -> String {
        match &self.entries[i].built {
            Built::Form(n) => format!("k-{n}"),
            Built::Definition(n) => format!("kd-{n}"),
            Built::Member(t, j) => format!("{}-{j}", (self.fam)(t)),
        }
    }
}

/// Syntax `s` written as the FX-26 expander's `show-syn` writes it: names
/// as they are, lists with their tails.
fn shown(s: Syn, interner: &Interner) -> String {
    match s.shape() {
        Shape::Symbol(n) => interner.name(n).to_string(),
        Shape::List | Shape::Dotted => {
            let (items, tail) = s.parts().expect("a list");
            let mut out: Vec<String> = items.map(|x| shown(x, interner)).collect();
            if let Some(t) = tail {
                out.push(".".into());
                out.push(shown(t, interner));
            }
            format!("({})", out.join(" "))
        }
        _ => s.written(interner),
    }
}

/// The name heading list `s`, proper or dotted, if a name does.
fn head_sym(s: Syn) -> Option<fixpt_read::Sym> {
    s.split().and_then(|(h, _)| h.sym())
}

fn base(n: &str) -> String {
    n.split('/').next().unwrap_or(n).to_string()
}

fn name_of(b: &Built) -> String {
    match b {
        Built::Form(n) | Built::Definition(n) => n.clone(),
        Built::Member(t, j) => format!("{t}/{j}"),
    }
}

/// Type text `t` read, its `shapeK`s of `families`, its worlds rigid.
fn ty(t: &str, families: &[(String, STy)]) -> Ty {
    match worlds::tree(t) {
        Tree::Word(w) if matches!(w.as_str(), "label" | "kind" | "datum") => Ty::Datum,
        Tree::Word(w) => Ty::Other(w),
        Tree::List(items) => {
            let Some(Tree::Word(h)) = items.first() else { return Ty::Other(t.to_string()) };
            let ws: Option<Vec<W>> = items[1..].iter().map(|a| match a {
                Tree::Word(w) => Some(W::Rigid(w.clone())),
                Tree::List(_) => None,
            }).collect();
            let Some(ws) = ws else { return Ty::Other(t.to_string()) };
            if let Some(k) = h.strip_prefix("shape").and_then(|k| k.parse::<usize>().ok()) {
                return match families.get(k) {
                    Some((text, _)) => Ty::Fam(text.clone(), ws),
                    None => Ty::Other(t.to_string()),
                };
            }
            if worlds::SORTS.iter().any(|(n, _, _)| n == h) {
                return Ty::Sort(h.clone(), ws);
            }
            Ty::Other(t.to_string())
        }
    }
}

/// An elaboration: the clause's parameters' types, the worlds proposed,
/// and whether a proposal failed (the checker then refuses).
struct Elab<'a, 'i> {
    lib: &'a Lib<'a>,
    is_macro: &'a dyn Fn(&str) -> bool,
    params: HashMap<String, Ty>,
    vars: Vec<Option<W>>,
    interner: &'i Interner,
    /// The template's own binders' names, by the first pass; and those
    /// bound so far, each with the world it is from and its own.
    own_names: Vec<String>,
    own: Vec<(String, W, String)>,
    /// Whether this is the first pass, which finds the own binders.
    finding: bool,
    /// The clause's result's type, which `m-fresh` makes.
    result_lib: String,
    /// Why it is not elaborated, found where no error is returned.
    not_yet: Option<String>,
}

impl Elab<'_, '_> {
    fn fresh(&mut self) -> W {
        self.vars.push(None);
        W::Var(self.vars.len() - 1)
    }

    fn find(&self, w: &W) -> W {
        let mut w = w.clone();
        while let W::Var(v) = w {
            match &self.vars[v] {
                Some(x) => w = x.clone(),
                None => return W::Var(v),
            }
        }
        w
    }

    /// Worlds `a` and `b` one, if they may be; else left as they are.
    fn unify(&mut self, a: &W, b: &W) {
        match (self.find(a), self.find(b)) {
            (W::Var(x), y) | (y, W::Var(x)) => {
                if y != W::Var(x) {
                    self.vars[x] = Some(y);
                }
            }
            (W::Rigid(_), W::Rigid(_)) => {}
        }
    }

    fn unify_all(&mut self, a: &[W], b: &[W]) {
        for (x, y) in a.iter().zip(b) {
            self.unify(x, y);
        }
    }

    /// Constructor `i`'s parameters' and result's types, its worlds made
    /// new; and those worlds.
    fn instance(&mut self, i: usize) -> (Vec<Ty>, Ty, Vec<W>) {
        let said: &Said = &self.lib.entries[i].said;
        let fresh: Vec<W> = said.worlds.iter().map(|_| self.fresh()).collect();
        let names = said.worlds.clone();
        let inst = |t: Ty| -> Ty {
            let map = |ws: Vec<W>| ws.into_iter().map(|w| match w {
                W::Rigid(n) => names.iter().position(|x| *x == n).map(|k| fresh[k].clone()).unwrap_or(W::Rigid(n)),
                v => v,
            }).collect();
            match t {
                Ty::Sort(h, ws) => Ty::Sort(h, map(ws)),
                Ty::Fam(f, ws) => Ty::Fam(f, map(ws)),
                t => t,
            }
        };
        let params = said.params.iter().map(|(_, t)| inst(ty(t, &said.families))).collect();
        let result = inst(ty(&said.result, &said.families));
        (params, result, fresh.clone())
    }

    /// Template part `s`, where a `want` is wanted.
    fn elab(&mut self, s: Syn, want: &Ty) -> Result<Term, String> {
        if let Some(n) = s.sym() {
            let name = self.interner.name(n).to_string();
            if name == "..." {
                return Err("an ellipsis: not yet".into());
            }
            if let Some(t) = self.params.get(&name).cloned() {
                return Ok(self.param(&name, &t, want));
            }
            if let Ty::Sort(h, ws) = want
                && h == "binder"
            {
                return self.own_bound(&name, ws);
            }
            if self.own_names.contains(&name)
                && let Ty::Sort(h, ws) = want
                && h == "code"
            {
                return self.own_ref(&name, &ws[0]);
            }
        }
        match want {
            Ty::Sort(h, ws) if h == "code" => self.code(s, &ws[0]),
            Ty::Sort(h, ws) if h == "lambda-code" => {
                if head_sym(s).is_some_and(|h| self.interner.name(h) == "lambda") {
                    let c = self.code(s, &ws[0])?;
                    Ok(Term::App("m-as-lambda".into(), vec![ws[0].clone()], vec![c]))
                } else {
                    Err("a part where a `lambda` is wanted, not one: not yet".into())
                }
            }
            Ty::Sort(h, ws) if h == "form" => self.form(s, ws),
            Ty::Sort(h, _) if h == "desc" && head_sym(s).is_some_and(|h| (self.is_macro)(self.interner.name(h))) => {
                Err(format!("a use of a macro, `{}`: not yet", self.interner.name(head_sym(s).expect("a head"))))
            }
            Ty::Sort(h, ws) if h == "desc" => match s.shape() {
                Shape::Symbol(_) => Ok(Term::App("m-free-desc".into(), vec![ws[0].clone()], vec![Term::Quote(shown(s, self.interner))])),
                _ if self.mentions_param(s) => Err("a description with parts: not yet".into()),
                _ => Ok(Term::App("m-free-desc".into(), vec![ws[0].clone()], vec![Term::Quote(shown(s, self.interner))])),
            },
            Ty::Sort(h, _) if h == "dbinder" => Err("a template's own description binder: not yet".into()),
            Ty::Sort(h, _) if h == "binder" => Err("a template's own binder not a name: not yet".into()),
            Ty::Sort(h, _) => Err(format!("a part of sort `{h}` written: not yet")),
            Ty::Fam(f, ws) => self.member(s, f, ws),
            Ty::Datum => Ok(Term::Quote(shown(s, self.interner))),
            Ty::Other(t) => Err(format!("a part of type `{t}`: not yet")),
        }
    }

    /// Own binder `name` bound, where a binder from `ws[0]` to `ws[1]` is
    /// wanted: a world of its own after it.
    fn own_bound(&mut self, name: &str, ws: &[W]) -> Result<Term, String> {
        if self.finding {
            if !self.own_names.iter().any(|n| n == name) {
                self.own_names.push(name.to_string());
            }
            return Ok(Term::Var(name.into()));
        }
        if self.own.iter().any(|(n, _, _)| n == name) {
            return Err(format!("a template's own binder, `{name}`, bound twice: not yet"));
        }
        // A form's name, which the template's heads are read by (Herman's
        // checker refuses it, a rule of names, not of types).
        if super::reserved(name) {
            return Err(format!("a template's own binder, `{name}`, is a form's name"));
        }
        let from = self.fresh();
        let own = format!("f{}", self.own.len());
        self.unify(&from, &ws[0]);
        self.unify(&W::Rigid(own.clone()), &ws[1]);
        self.own.push((name.to_string(), from.clone(), own.clone()));
        Ok(Term::App("m-own-binder".into(), vec![from, W::Rigid(own)], vec![Term::Var(name.into())]))
    }

    /// Own binder `name` referred to, code of `w` wanted.
    fn own_ref(&mut self, name: &str, w: &W) -> Result<Term, String> {
        let Some((_, from, own)) = self.own.iter().find(|(n, _, _)| n == name).cloned() else {
            return Err(format!("a template's own binder, `{name}`, referred to where it is not bound: not yet"));
        };
        let ws = vec![from, W::Rigid(own.clone())];
        let r = Term::App("m-ref".into(), ws.clone(), vec![Term::App("m-own-binder".into(), ws, vec![Term::Var(name.into())])]);
        Ok(self.weakened(r, &W::Rigid(own), w))
    }

    /// Code `t` of world `have`, where code of `want` is wanted: the same
    /// world; or, `want` a template's own world after it, weakened through
    /// each own binder between them. Else left, for the checker to refuse.
    fn weakened(&mut self, t: Term, have: &W, want: &W) -> Term {
        let (h, w) = (self.find(have), self.find(want));
        if h == w || matches!(w, W::Var(_)) || matches!(h, W::Var(_)) {
            self.unify(have, want);
            return t;
        }
        if let W::Rigid(n) = &w
            && let Some((name, from, own)) = self.own.iter().find(|(_, _, o)| o == n).cloned()
        {
            let inner = self.weakened(t, have, &from);
            return Term::App("m-weaken".into(), vec![from, W::Rigid(own)], vec![Term::Var(name), inner]);
        }
        t
    }

    /// Pattern variable `name`, of type `t`, where a `want` is wanted.
    fn param(&mut self, name: &str, t: &Ty, want: &Ty) -> Term {
        match (t, want) {
            // A use's binder referred to: code of the world after it.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "binder" && k == "code") => {
                let r = Term::App("m-ref".into(), ws.clone(), vec![Term::Var(name.into())]);
                self.weakened(r, &ws[1], &vs[0])
            }
            // An expression part, under the template's own binders.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "code" && k == "code") => self.weakened(Term::Var(name.into()), &ws[0], &vs[0]),
            // An identifier part, an expression (Herman's `id`).
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "ident" && k == "code") => {
                let c = Term::App("m-ident-code".into(), ws.clone(), vec![Term::Var(name.into())]);
                self.weakened(c, &ws[0], &vs[0])
            }
            // An expression part where a `lambda` is wanted: Herman's, its
            // use's checked where it is.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "code" && k == "lambda-code") => {
                let c = self.weakened(Term::Var(name.into()), &ws[0], &vs[0]);
                Term::App("m-as-lambda".into(), vs.clone(), vec![c])
            }
            (Ty::Sort(_, ws), Ty::Sort(_, vs)) | (Ty::Fam(_, ws), Ty::Fam(_, vs)) => {
                let (ws, vs) = (ws.clone(), vs.clone());
                // Only code is weakened yet: another part under the
                // template's own binders is not elaborated.
                if let (Some(h), Some(w)) = (ws.first(), vs.first())
                    && self.find(h) != self.find(w)
                    && let W::Rigid(n) = self.find(w)
                    && self.own.iter().any(|(_, _, o)| *o == n)
                    && self.not_yet.is_none()
                {
                    self.not_yet = Some(format!("`{name}`, a part not code, under the template's own binder: not yet"));
                }
                self.unify_all(&ws, &vs);
                Term::Var(name.into())
            }
            _ => Term::Var(name.into()),
        }
    }

    fn mentions_param(&self, s: Syn) -> bool {
        if let Some(n) = s.sym() {
            return self.params.contains_key(self.interner.name(n));
        }
        match s.split() {
            Some((a, d)) => self.mentions_param(a) || self.mentions_param(d),
            None => false,
        }
    }

    /// An expression the template writes, code of `w`.
    fn code(&mut self, s: Syn, w: &W) -> Result<Term, String> {
        match s.shape() {
            Shape::Symbol(_) | Shape::Atom | Shape::Keyword(_) => Ok(Term::App("m-free".into(), vec![w.clone()], vec![Term::Quote(shown(s, self.interner))])),
            Shape::List | Shape::Dotted => {
                let want = Ty::Sort("code".into(), vec![w.clone()]);
                let head = head_sym(s).map(|h| self.interner.name(h).to_string());
                if let Some(h) = head.as_deref()
                    && !self.params.contains_key(h)
                {
                    if let Some(is) = self.lib.forms.get(h).cloned() {
                        let (_, operands) = s.split().expect("a list");
                        return self.apply_first(&is, operands, &want, &format!("`({h} …)`"));
                    }
                    if (self.is_macro)(h) {
                        return Err(format!("a use of a macro, `{h}`: not yet"));
                    }
                    if super::reserved(h) {
                        return Err(format!("a form the kernel has no signature for, `{h}`: not yet"));
                    }
                }
                // A keyword's construction, its tag written or a label part.
                let (first, _) = s.split().expect("a list");
                let label = matches!(first.shape(), Shape::Keyword(_)) || head.as_deref().is_some_and(|h| matches!(self.params.get(h), Some(Ty::Datum)));
                if label && let Some(is) = self.lib.forms.get("%construct").cloned() {
                    return self.apply_first(&is, s, &want, "a construction");
                }
                let is = self.lib.forms.get("%app").cloned().unwrap_or_default();
                self.apply_first(&is, s, &Ty::Sort("code".into(), vec![w.clone()]), "an application")
            }
            Shape::Nil | Shape::Vector => Err("an expression of `()` or a vector: not yet".into()),
        }
    }

    /// Definitions the template writes, a form from `ws[0]` to `ws[1]`.
    fn form(&mut self, s: Syn, ws: &[W]) -> Result<Term, String> {
        let head = head_sym(s).map(|h| self.interner.name(h).to_string());
        match head.as_deref().and_then(|h| self.lib.definitions.get(h).cloned()) {
            Some(is) => {
                let (_, operands) = s.split().expect("a list");
                self.apply_first(&is, operands, &Ty::Sort("form".into(), ws.to_vec()), "a definition")
            }
            None => Err(format!("`{}` where a definition is wanted: not yet", shown(s, self.interner))),
        }
    }

    /// `s` as a member of family `f`, of worlds `ws`.
    fn member(&mut self, s: Syn, f: &str, ws: &[W]) -> Result<Term, String> {
        let Some(ms) = self.lib.members.get(f).cloned() else {
            return Err(format!("a family the kernel has not, `{f}`: not yet"));
        };
        let is: Vec<usize> = ms.into_iter().map(|(_, i)| i).collect();
        self.apply_first(&is, s, &Ty::Fam(f.to_string(), ws.to_vec()), "a part")
    }

    /// The first of constructors `is` whose signature `s` fits, applied to
    /// its parts, its result `want`.
    fn apply_first(&mut self, is: &[usize], s: Syn, want: &Ty, what: &str) -> Result<Term, String> {
        for &i in is {
            let mut parts = Vec::new();
            if !self.fits(&self.lib.entries[i].sig, s, &mut parts) {
                continue;
            }
            let (params, result, fresh) = self.instance(i);
            match (&result, want) {
                (Ty::Sort(_, a), Ty::Sort(_, b)) | (Ty::Fam(_, a), Ty::Fam(_, b)) => self.unify_all(a, b),
                _ => {}
            }
            let mut args = Vec::new();
            for (p, t) in parts.into_iter().zip(&params) {
                args.push(self.elab(p, t)?);
            }
            return Ok(Term::App(self.lib.ctor(i), fresh, args));
        }
        Err(format!("{what} the kernel's signatures do not fit: `{}`", shown(s, self.interner)))
    }

    /// Whether `s` has the structure of signature `t`: its pairs, `()` and
    /// words; each other part onto `parts`, in order.
    fn fits(&self, t: &STy, s: Syn, parts: &mut Vec<Syn>) -> bool {
        match t {
            STy::Pair(a, d) => match s.split() {
                Some((x, y)) if !matches!(s.shape(), Shape::Vector) => self.fits(a, x, parts) && self.fits(d, y, parts),
                _ => false,
            },
            STy::Import(t, _) | STy::Export(t, _) => self.fits(t, s, parts),
            STy::Nil => s.is_nil(),
            STy::Literal(w) => s.sym() == Some(*w),
            _ => {
                parts.push(s);
                true
            }
        }
    }

    /// A world of the clause's type: one proposed and left open is a world
    /// of its own, `vN`.
    fn type_world(&self, w: &W) -> String {
        match self.find(w) {
            W::Rigid(n) => n,
            W::Var(v) => format!("v{v}"),
        }
    }

    /// Type `t` as the library writes it, its worlds as proposed.
    fn lib_ty(&self, t: &Ty) -> String {
        let ws = |ws: &[W]| ws.iter().map(|w| self.type_world(w)).collect::<Vec<_>>().join(" ");
        match t {
            Ty::Sort(h, w) => format!("(m-{h} {})", ws(w)),
            Ty::Fam(f, w) => format!("({} {})", (self.lib.fam)(f), ws(w)),
            Ty::Datum => "datum".into(),
            Ty::Other(o) => o.clone(),
        }
    }

    /// Term `t` written, its worlds as proposed; each world left open onto
    /// `open`, a world of the clause's type's own.
    fn render(&self, t: &Term, open: &mut Vec<String>) -> String {
        match t {
            Term::Var(n) => n.clone(),
            Term::Quote(d) => format!("'{d}"),
            Term::Fresh(name, from, own, inner) => {
                let from = self.type_world(from);
                if from.starts_with('v') && !open.contains(&from) {
                    open.push(from.clone());
                }
                let inner = self.render(inner, open);
                format!("((proj m-fresh {from} {}) (plambda (({own} type)) (lambda (({name} (m-own {from} {own}))) {inner})))", self.result_lib)
            }
            Term::App(c, ws, args) => {
                let ws: Vec<String> = ws.iter().map(|w| self.type_world(w)).collect();
                for w in &ws {
                    if w.starts_with('v') && !open.contains(w) {
                        open.push(w.clone());
                    }
                }
                let f = if ws.is_empty() { c.clone() } else { format!("(proj {c} {})", ws.join(" ")) };
                let args: Vec<String> = args.iter().map(|a| self.render(a, open)).collect();
                format!("({f}{}{})", if args.is_empty() { "" } else { " " }, args.join(" "))
            }
        }
    }
}

/// Clause `said` (its parameters, of its pattern variables, and its
/// result) and its template elaborated: a definition named `name` of the
/// clause's type, for FX-26's checker; or why not.
pub(crate) fn clause(lib: &Lib, is_macro: &dyn Fn(&str) -> bool, said: &Said, name: &str, template: Syn, interner: &Interner) -> Result<String, String> {
    let fam = &lib.fam;
    for (_, t) in &said.params {
        worlds::lib_type(&worlds::tree(t), &said.families, &|x| fam(x))?;
    }
    for (text, _) in &said.families {
        if !lib.members.contains_key(text) {
            return Err(format!("a family the kernel has not, `{text}`: not yet"));
        }
    }
    let _ = lib.families;
    // The first pass finds the template's own binders; the second, them
    // known, elaborates.
    let mut own_names = Vec::new();
    let (e, term, order, result) = loop {
        let finding = own_names.is_empty();
        let mut e = Elab { lib, is_macro, params: HashMap::default(), vars: Vec::new(), interner, own_names: own_names.clone(), own: Vec::new(), finding, result_lib: String::new(), not_yet: None };
        let mut order = Vec::new();
        for (n, t) in &said.params {
            let mut t = ty(t, &said.families);
            // Where it starts the template says; the world after it is its own
            // (decision A: a use's binder makes a world related to no other).
            if said.loose.contains(n)
                && let Ty::Sort(_, ws) = &mut t
            {
                ws[0] = e.fresh();
            }
            order.push((n.clone(), t.clone()));
            e.params.insert(n.clone(), t);
        }
        let mut result = ty(&said.result, &said.families);
        // What a use defines, its signature not saying: proposed, as the rest.
        if said.open
            && let Ty::Sort(h, ws) = &mut result
            && h == "form"
        {
            ws[1] = e.fresh();
        }
        let term = e.elab(template, &result);
        if finding && !e.own_names.is_empty() {
            own_names = e.own_names;
            continue;
        }
        let term = term?;
        if let Some(why) = e.not_yet {
            return Err(why);
        }
        break (e, term, order, result);
    };
    // Each own binder made around its scope, the first outermost.
    let mut term = term;
    for (n, from, own) in e.own.iter().rev() {
        term = Term::Fresh(n.clone(), from.clone(), own.clone(), Box::new(term));
    }
    let mut e = e;
    e.result_lib = e.lib_ty(&result);
    let mut open = Vec::new();
    let body = e.render(&term, &mut open);
    let lib_params: Vec<String> = order.iter().map(|(_, t)| e.lib_ty(t)).collect();
    let result_lib = e.result_lib.clone();
    // An own binder's world in the clause's type: what a use defines, the
    // template's own name (renamed where it is expanded).
    for t in order.iter().map(|(_, t)| t).chain([&result]) {
        if let Ty::Sort(_, ws) | Ty::Fam(_, ws) = t
            && ws.iter().any(|w| matches!(e.find(w), W::Rigid(n) if e.own.iter().any(|(_, _, o)| *o == n)))
        {
            return Err("a template's own binder in what its uses define: not yet".into());
        }
    }
    // The clause's worlds, and those proposed and left open, `v0`, ….
    let mut all = said.worlds.clone();
    for t in order.iter().map(|(_, t)| t).chain([&result]) {
        if let Ty::Sort(_, ws) | Ty::Fam(_, ws) = t {
            for w in ws {
                let n = e.type_world(w);
                if !all.contains(&n) {
                    all.push(n);
                }
            }
        }
    }
    for n in open {
        if !all.contains(&n) {
            all.push(n);
        }
    }
    let ws = all.iter().map(|w| format!("({w} type)")).collect::<Vec<_>>().join(" ");
    let names = said.params.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>().join(" ");
    // Making an own binder's name is an effect.
    let effect = if e.own.is_empty() { "pure" } else { "(maxeff gensym spin)" };
    Ok(format!("(define* {name} (poly ({ws}) (subr {effect} ({}) {result_lib}))\n  (plambda ({ws}) (lambda ({names}) {body})))\n", lib_params.join(" ")))
}
