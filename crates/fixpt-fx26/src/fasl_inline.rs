//! A module file's members kept in its `.fasl` to be inlined where they are
//! called (`TODO.md` §326, stage 2): a load read from a `.fasl` has no
//! source, so the compilers would see no body to inline. Each member kept
//! is a definition, `(define f T (lambda …))`, its type and lambda as
//! checking left them, written as text; the load binds their module as
//! `§fasl-inlines` (`fasl::Checker::fasl_load`), which both checkers check
//! and the compiler written in FX-26 keeps by the load's hidden global
//! (`compile-note-loaded!`), as it keeps a module's members it compiled.
//!
//! Sound by construction: a member is kept only if its text, read back in
//! the standard scope as the load reads it, is the same tree, and its type
//! the same type. The text names no item of the module (only standard
//! operations, which the file sees as a load does), and its value is the
//! one the `.fasl` keeps, which its stamp ties to the source.

use crate::ast::{Exp, ExpId, ModItem, TyId};
use crate::check::Checker;
use fixpt_read::{FileId, Sym};

/// The most parser-tree nodes a lambda kept may have: the compilers'
/// `INLINE_LIMIT`, so no more are kept than they would inline.
const LIMIT: usize = 20;

impl Checker {
    /// The members of the module loaded file `name` is (its hidden global)
    /// that its `.fasl` keeps to be inlined, each `(define f T (lambda …))`
    /// on one line: a lambda as written, naming no item of the module and
    /// not itself, of no more than [`LIMIT`] nodes, of the forms
    /// [`Writer`] writes, its type naming no type of the file or of a file
    /// it loads; and read back to the same tree and type.
    pub(crate) fn fasl_inlines(&mut self, name: Sym) -> Vec<String> {
        let Some(f) = self.shared_files.get(&name) else { return Vec::new() };
        let (Some(exp), Some(ty), false) = (f.exp, f.ty, f.input) else { return Vec::new() };
        let Exp::Module(items) = self.arena.exp_at(exp).clone() else { return Vec::new() };
        let crate::ast::Ty::Module { vals, .. } = self.arena.get(self.arena.resolve(ty)).clone() else { return Vec::new() };
        let places: Vec<Sym> = Self::module_places(&items).into_iter().map(|(n, _)| n).collect();
        let mut out = Vec::new();
        for item in &items {
            let ModItem::Val { name: m, init, .. } = item else { continue };
            let Some(&(_, mty)) = vals.iter().find(|(n, _)| n == m) else { continue };
            let lam = self.peel_the(*init);
            if !matches!(self.arena.exp_at(lam), Exp::Lambda { .. }) {
                continue;
            }
            let mut w = Writer { c: self, bound: Vec::new(), nodes: 0, outside: &places, own: *m };
            let Some(text) = w.exp(lam) else { continue };
            let Some(shown) = self.fasl_inline_type(mty) else { continue };
            let Some(n) = symbol_text(self, *m) else { continue };
            let def = format!("(define {n} {shown} {text})");
            if self.reads_back(&def, *m, mty, lam) {
                out.push(def);
            }
        }
        out
    }

    /// `x` under its ascriptions.
    fn peel_the(&self, mut x: ExpId) -> ExpId {
        while let Exp::The { exp, .. } = self.arena.exp_at(x) {
            x = *exp;
        }
        x
    }

    /// Type `t` as a `.fasl` writes it, if it reads alone: no type
    /// variable free in it (a module's abstract type), on one line, naming
    /// no hidden global (another file's types, `select`ed from its load).
    fn fasl_inline_type(&self, t: TyId) -> Option<String> {
        if !self.free_in_shown(|c| vec![c.show_ty(t)]).is_empty() {
            return None;
        }
        *self.print_for_fasl.borrow_mut() = Some(Default::default());
        let shown = self.show_ty(t);
        *self.print_for_fasl.borrow_mut() = None;
        (!shown.contains('\n') && !shown.contains(fixpt_read::INTERNAL)).then_some(shown)
    }

    /// Whether definition text `def`, read in the standard scope as a
    /// `.fasl`'s load is (`fasl_load`), as a module's one item, defines `m`
    /// at a type the same as `ty` by a lambda the same tree as `lam`.
    fn reads_back(&mut self, def: &str, m: Sym, ty: TyId, lam: ExpId) -> bool {
        let text = format!("(module {def})");
        let (depth, standard) = (self.dscope.len(), self.standard_dscope);
        let outer = self.hidden.replace(((0, 0), (standard, depth)));
        let e = self.syn(|c| c.read_module_file_own(FileId(0), &text).and_then(|forms| c.parse_exp_syn(&forms[0])));
        self.dscope.truncate(depth);
        self.hidden = outer;
        let Ok(e) = e else { return false };
        let Exp::Module(items) = self.arena.exp_at(e).clone() else { return false };
        let [ModItem::Val { name, ty: Some(t), init, .. }] = &items[..] else { return false };
        *name == m && self.same_ty(*t, ty, &mut Vec::new()) && self.same_tree(self.peel_the(*init), lam)
    }

    /// Whether `a` and `b` are one tree of the forms [`Writer`] writes:
    /// each node the same, names the same symbols.
    fn same_tree(&self, a: ExpId, b: ExpId) -> bool {
        let all = |xs: &[ExpId], ys: &[ExpId]| xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.same_tree(*x, *y));
        let tys = |s: &Option<TyId>, t: &Option<TyId>| match (s, t) {
            (None, None) => true,
            (Some(s), Some(t)) => self.same_ty(*s, *t, &mut Vec::new()),
            _ => false,
        };
        match (self.arena.exp_at(a).clone(), self.arena.exp_at(b).clone()) {
            (Exp::Var(x), Exp::Var(y)) | (Exp::Symbol(x), Exp::Symbol(y)) => x == y,
            (Exp::Int(m), Exp::Int(n)) => m == n,
            (Exp::Bool(p), Exp::Bool(q)) => p == q,
            (Exp::Float(x), Exp::Float(y)) => x.to_bits() == y.to_bits(),
            (Exp::Unit, Exp::Unit) => true,
            (Exp::Str(s), Exp::Str(t)) => s == t,
            (Exp::Lambda { params: ps, body: x }, Exp::Lambda { params: qs, body: y }) => {
                ps.len() == qs.len() && ps.iter().zip(&qs).all(|((m, s), (n, t))| m == n && tys(s, t)) && self.same_tree(x, y)
            }
            (Exp::App { fun: f, args: xs }, Exp::App { fun: g, args: ys }) => self.same_tree(f, g) && all(&xs, &ys),
            (Exp::If { test: p, then: x, els: u }, Exp::If { test: q, then: y, els: v }) => self.same_tree(p, q) && self.same_tree(x, y) && self.same_tree(u, v),
            (Exp::Let { bindings: bs, body: x }, Exp::Let { bindings: cs, body: y }) => {
                bs.len() == cs.len() && bs.iter().zip(&cs).all(|((m, s), (n, t))| m == n && self.same_tree(*s, *t)) && self.same_tree(x, y)
            }
            (Exp::Begin(xs), Exp::Begin(ys)) => all(&xs, &ys),
            (Exp::Extract(x, l), Exp::Extract(y, m)) => l == m && self.same_tree(x, y),
            (Exp::The { ty: s, exp: x }, Exp::The { ty: t, exp: y }) => self.same_ty(s, t, &mut Vec::new()) && self.same_tree(x, y),
            _ => false,
        }
    }

    /// Whether the standard scope binds `s`.
    fn standard_binds(&self, s: Sym) -> bool {
        (0..self.standard_len).any(|i| self.env[i].0 == s)
    }
}

/// `s`'s name, if it reads back as the one symbol.
fn symbol_text(c: &Checker, s: Sym) -> Option<String> {
    let n = c.interner.name(s);
    let reads = !n.is_empty() && !n.chars().any(|c| c.is_whitespace() || matches!(c, '(' | ')' | '"' | ';' | '\'' | '`' | ',' | '|' | '#'));
    reads.then(|| n.to_string())
}

/// A member's lambda as text, if every node of it is of the forms written
/// here: a variable bound in it, or free and the standard scope's (not an
/// item of the module, `outside`, nor the member itself, `own`); a literal
/// number, boolean, symbol, unit or string (of no control character, so
/// on one line); an application, `if`, `let`, `begin`,
/// `extract` or `the`; the lambda itself, its parameters typed or not.
struct Writer<'a> {
    c: &'a Checker,
    bound: Vec<Sym>,
    nodes: usize,
    outside: &'a [Sym],
    own: Sym,
}

impl Writer<'_> {
    fn exp(&mut self, x: ExpId) -> Option<String> {
        self.nodes += 1;
        if self.nodes > LIMIT {
            return None;
        }
        let c = self.c;
        Some(match c.arena.exp_at(x).clone() {
            Exp::Var(s) => {
                let free = !self.bound.contains(&s);
                if free && (s == self.own || self.outside.contains(&s) || !c.standard_binds(s)) {
                    return None;
                }
                symbol_text(c, s)?
            }
            Exp::Symbol(s) => format!("'{}", symbol_text(c, s)?),
            Exp::Int(n) => n.to_string(),
            Exp::Bool(b) => (if b { "#t" } else { "#f" }).to_string(),
            Exp::Float(f) if f.is_finite() => fixpt_runtime::num::format_flonum(f),
            Exp::Unit => "#u".to_string(),
            Exp::Str(t) if !t.chars().any(char::is_control) => crate::fasl::string_literal(&t),
            // The member's own lambda only: a lambda inside would be a
            // closure made at each call of the copy.
            Exp::Lambda { params, body } if self.nodes == 1 => {
                let mut ps = Vec::new();
                for (n, t) in &params {
                    let n = symbol_text(c, *n)?;
                    ps.push(match t {
                        None => n,
                        Some(t) => format!("({n} {})", c.fasl_inline_type(*t)?),
                    });
                }
                self.bound.extend(params.iter().map(|(n, _)| *n));
                format!("(lambda ({}) {})", ps.join(" "), self.exp(body)?)
            }
            Exp::App { fun, args } => {
                let mut parts = vec![self.exp(fun)?];
                for a in &args {
                    parts.push(self.exp(*a)?);
                }
                format!("({})", parts.join(" "))
            }
            Exp::If { test, then, els } => format!("(if {} {} {})", self.exp(test)?, self.exp(then)?, self.exp(els)?),
            Exp::Let { bindings, body } => {
                let mut bs = Vec::new();
                for (n, init) in &bindings {
                    bs.push(format!("({} {})", symbol_text(c, *n)?, self.exp(*init)?));
                }
                let depth = self.bound.len();
                self.bound.extend(bindings.iter().map(|(n, _)| *n));
                let body = self.exp(body)?;
                self.bound.truncate(depth);
                format!("(let ({}) {body})", bs.join(" "))
            }
            Exp::Begin(xs) => {
                let mut parts = Vec::new();
                for y in &xs {
                    parts.push(self.exp(*y)?);
                }
                format!("(begin {})", parts.join(" "))
            }
            Exp::Extract(y, l) => format!("(extract {} {})", self.exp(y)?, c.show_label(l)),
            Exp::The { ty, exp } => format!("(the {} {})", c.fasl_inline_type(ty)?, self.exp(exp)?),
            _ => return None,
        })
    }
}
