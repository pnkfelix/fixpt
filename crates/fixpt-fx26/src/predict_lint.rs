//! Missing cost predictions, listed or refused (`docs/research/cost-predictions.md`
//! §3, step 3; `TODO.md` §366).
//!
//! A site is each collection constructor, at every level, in each formal
//! parameter's type of each procedure the program defines (§2.2), each loop
//! over a collection (§2.3), and each call of a standard operation that
//! walks one. A site with no `#:at-most` is missing, a `#:of-size` alone
//! included.
//!
//! The pass reads the program's text as written, with the Rust reader, and
//! takes its predictions out as the checker does (`crate::predict`). It
//! expands no macro: a loop a macro writes is not found, and a call of a
//! procedure by name inside a macro's use is (`and`, `cond`), as written.
//! A loop is a strongly connected part of the call graph of the program's
//! procedures, found from the calls written by name (§2.3); it is over a
//! collection when a call within it passes, where its callee takes a
//! collection, an argument that takes apart a collection parameter of the
//! caller (`(cdr l)`), or steps an index the caller uses into a collection
//! (`(+ i 1)` beside `(array-ref a i)`).

use fixpt_hash::HashMap;
use fixpt_read::{FileId, Span, Sym};

use crate::check::Checker;
use crate::error::{FxError, R};
use crate::heap_syn::Syn;
use crate::predict::{COLLECTION_CONSTRUCTORS, PredictionSite, WALKING_OPERATIONS};

/// What `--cost-predictions` asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LintMode {
    /// Each missing site listed, the program then run as usual.
    Lint,
    /// Each missing site an error, and the program refused.
    Strict,
}

impl LintMode {
    pub fn parse(s: &str) -> Option<LintMode> {
        match s {
            "lint" => Some(LintMode::Lint),
            "strict" => Some(LintMode::Strict),
            _ => None,
        }
    }
}

/// Operations that take a collection apart: an argument that applies one
/// to a collection parameter walks it.
const TAKING_APART: &[&str] = &["car", "cdr", "cadr", "cddr", "caar", "cdar", "caddr", "cdddr", "list-tail"];

/// Operations that index a collection by a natural, its second operand.
const INDEXING: &[&str] = &["array-ref", "narray-ref", "flatarray-ref", "string-ref", "bytevector-ref", "vector-ref", "bytes-ref", "str-ref"];

/// A procedure the program defines by a binding: a `define`, `define*`,
/// `define-rec` member or `letrec` binding of a `lambda`.
struct Node {
    name: Sym,
    /// Where its name is written, which a report on its loop gives.
    name_span: Span,
    /// The binding's span, as `PredictionSite::Binding` has it.
    form: Span,
    /// The type its binding declares, if it does.
    ty: Option<Syn>,
    /// Its parameters: name, if known, and type, if written.
    params: Vec<(Option<Sym>, Option<Syn>)>,
    /// Its `lambda`'s body forms.
    body: Vec<Syn>,
}

/// A call, by name, of a procedure the program defines.
struct Call {
    from: usize,
    to: usize,
    args: Vec<Syn>,
}

struct Lint<'c> {
    c: &'c Checker,
    /// Type abbreviations of collections: name, and what it stands for.
    aliases: HashMap<Sym, Syn>,
    nodes: Vec<Node>,
    by_form: HashMap<Span, usize>,
    calls: Vec<Call>,
    missing: Vec<FxError>,
    refused: Vec<FxError>,
    /// Every site listed, its prediction or not (`cost_prediction_sites`).
    every: bool,
}

impl Checker {
    /// The sites of `text`, read as file `file`, that take a cost prediction
    /// and have none, each an error saying which, in the order written; or
    /// the first error reading it, or a loop with two predictions.
    pub fn missing_cost_predictions(&mut self, file: FileId, text: &str) -> R<Vec<FxError>> {
        self.cost_prediction_lint(file, text, false)
    }

    /// Every site of `text` that takes a cost prediction, whether it has
    /// one or not, as `missing_cost_predictions` says each: what the lint
    /// would list of the program with its predictions left out.
    pub fn cost_prediction_sites(&mut self, file: FileId, text: &str) -> R<Vec<FxError>> {
        self.cost_prediction_lint(file, text, true)
    }

    fn cost_prediction_lint(&mut self, file: FileId, text: &str, every: bool) -> R<Vec<FxError>> {
        self.syn(|c| {
            let forms = crate::heap_syn::read_syn(text, file, &mut c.interner).map_err(|e| FxError::at(e.span, e.message))?;
            let before = c.predictions.all.len();
            let forms = c.take_cost_predictions(forms)?;
            let (mut missing, refused) = {
                let mut lint = Lint { c, aliases: HashMap::default(), nodes: Vec::new(), by_form: HashMap::default(), calls: Vec::new(), missing: Vec::new(), refused: Vec::new(), every };
                lint.run(&forms, before);
                (lint.missing, lint.refused)
            };
            c.predictions.all.truncate(before);
            if let Some(e) = refused.into_iter().next() {
                return Err(e);
            }
            missing.sort_by_key(|e| (e.span.file.0, e.span.start));
            Ok(missing)
        })
    }
}

impl Lint<'_> {
    fn name(&self, s: Sym) -> &str {
        self.c.name(s)
    }

    fn head(&self, s: &Syn) -> Option<String> {
        s.list().and_then(|l| l.first().and_then(|h| h.sym())).map(|h| self.name(h).to_owned())
    }

    fn written(&self, s: &Syn) -> String {
        s.written(&self.c.interner)
    }

    fn run(&mut self, forms: &[Syn], from: usize) {
        for f in forms {
            self.alias(f);
        }
        for f in forms {
            self.collect(f, true);
        }
        for f in forms {
            self.typed_lambdas(f, from);
        }
        let globals: Vec<(Sym, Option<usize>)> = self.top_nodes(forms);
        let mut scope = globals;
        for f in forms {
            self.walk_top(f, &mut scope, from);
        }
        for i in 0..self.nodes.len() {
            self.node_params(i, from);
        }
        self.loops(from);
    }

    // ------------------------------------------------------------ aliases
    /// `(define-type name T)`, `T` a collection: noted.
    fn alias(&mut self, f: &Syn) {
        let Some(items) = f.list() else { return };
        if self.head(f).as_deref() != Some("define-type") || items.len() != 3 {
            return;
        }
        let (Some(n), t) = (items[1].sym(), items[2]) else { return };
        if self.collection_head(&t).is_some() {
            self.aliases.insert(n, t);
        }
    }

    /// The constructor `t` is a collection by: its head, an alias's name
    /// (with what it stands for), or `string`.
    fn collection_head(&self, t: &Syn) -> Option<(String, Option<Syn>)> {
        if let Some(s) = t.sym() {
            if let Some(a) = self.aliases.get(&s) {
                return Some((self.head(a).unwrap_or_default(), Some(*a)));
            }
            return (self.name(s) == "string").then(|| ("string".to_owned(), None));
        }
        let h = self.head(t)?;
        COLLECTION_CONSTRUCTORS.contains(&h.as_str()).then_some((h, None))
    }

    // ------------------------------------------------------------ procedures
    /// `(name T clause… v)` or `(name v)`: a node if `v` is a `lambda`.
    fn binding_node(&mut self, name: &Syn, ty: Option<Syn>, value: &Syn, form: Span) {
        let Some(n) = name.sym() else { return };
        if !matches!(self.head(value).as_deref(), Some("lambda" | "rlambda")) {
            return;
        }
        let items = value.list().unwrap_or_default();
        let at = if self.head(value).as_deref() == Some("rlambda") { 2 } else { 1 };
        let Some(ps) = items.get(at).and_then(|p| p.list()) else { return };
        let declared = ty.as_ref().and_then(|t| self.subr_params(t));
        let params = ps
            .iter()
            .enumerate()
            .map(|(i, p)| {
                // `(x T)` in the `lambda`, or the declared type's.
                let (pn, pt) = match p.list().filter(|l| l.len() == 2) {
                    Some(l) => (l[0].sym(), Some(l[1])),
                    None => (p.sym(), None),
                };
                let pt = pt.or_else(|| declared.as_ref().and_then(|d| d.get(i)).map(|(_, t)| *t));
                (pn, pt)
            })
            .collect();
        let id = self.nodes.len();
        self.nodes.push(Node { name: n, name_span: name.span(), form, ty, params, body: items[at + 1..].to_vec() });
        self.by_form.insert(form, id);
    }

    /// A procedure type's parameters, each `(x : T)` or `T`: name and type.
    fn subr_params(&self, t: &Syn) -> Option<Vec<(Option<Sym>, Syn)>> {
        let items = t.list()?;
        let at = match self.head(t).as_deref() {
            Some("subr") if items.len() >= 5 && self.head(&items[1]).as_deref() == Some("conv") => 3,
            Some("subr") => 2,
            Some("->") => 1,
            _ => return None,
        };
        let ps = items.get(at)?.list()?;
        Some(
            ps.iter()
                .map(|p| match p.list().filter(|l| l.len() == 3 && l[1].sym().is_some_and(|c| self.name(c) == ":")) {
                    Some(l) => (l[0].sym(), l[2]),
                    None => (None, *p),
                })
                .collect(),
        )
    }

    /// Every binding of a `lambda` in `s`, a node.
    fn collect(&mut self, s: &Syn, top: bool) {
        let Some(items) = s.list() else { return };
        match self.head(s).as_deref() {
            Some("quote" | "quasiquote" | "define-syntax" | "let-syntax" | "letrec-syntax") => return,
            Some("define" | "define*") if items.len() >= 4 => self.binding_node(&items[1], Some(items[2]), &items[items.len() - 1], s.span()),
            Some("define") if items.len() == 3 => self.binding_node(&items[1], None, &items[2], s.span()),
            Some("define-rec") if top => {
                for b in &items[1..] {
                    self.member_node(b);
                }
            }
            Some("letrec") if items.len() >= 2 => {
                for b in items[1].list().unwrap_or_default() {
                    self.member_node(&b);
                }
            }
            _ => {}
        }
        for i in &items {
            self.collect(i, false);
        }
    }

    fn member_node(&mut self, b: &Syn) {
        let Some(parts) = b.list() else { return };
        match parts.len() {
            0 | 1 => {}
            2 => self.binding_node(&parts[0], None, &parts[1], b.span()),
            n => self.binding_node(&parts[0], Some(parts[1]), &parts[n - 1], b.span()),
        }
    }

    /// The nodes a top-level form binds, in scope everywhere.
    fn top_nodes(&self, forms: &[Syn]) -> Vec<(Sym, Option<usize>)> {
        let mut out = Vec::new();
        for f in forms {
            let Some(items) = f.list() else { continue };
            match self.head(f).as_deref() {
                Some("define" | "define*") => {
                    if let Some(n) = items.get(1).and_then(|n| n.sym()) {
                        out.push((n, self.by_form.get(&f.span()).copied()));
                    }
                }
                Some("define-rec") => {
                    for b in &items[1..] {
                        if let Some(n) = b.list().and_then(|p| p.first().and_then(|n| n.sym())) {
                            out.push((n, self.by_form.get(&b.span()).copied()));
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    // ------------------------------------------------------------ calls
    fn walk_top(&mut self, f: &Syn, scope: &mut Vec<(Sym, Option<usize>)>, from: usize) {
        let at = scope.len();
        let current = self.by_form.get(&f.span()).copied();
        if let Some(id) = current {
            self.walk_node(id, scope, from);
        } else if self.head(f).as_deref() == Some("define-rec") {
            for b in f.list().unwrap_or_default().iter().skip(1) {
                if let Some(&id) = self.by_form.get(&b.span()) {
                    self.walk_node(id, scope, from);
                }
            }
        } else {
            self.walk(f, scope, None, from);
        }
        scope.truncate(at);
    }

    /// Node `id`'s body walked, its parameters bound.
    fn walk_node(&mut self, id: usize, scope: &mut Vec<(Sym, Option<usize>)>, from: usize) {
        let at = scope.len();
        let params: Vec<Sym> = self.nodes[id].params.iter().filter_map(|(n, _)| *n).collect();
        scope.extend(params.into_iter().map(|n| (n, None)));
        for b in self.nodes[id].body.clone() {
            self.walk(&b, scope, Some(id), from);
        }
        scope.truncate(at);
    }

    fn walk(&mut self, s: &Syn, scope: &mut Vec<(Sym, Option<usize>)>, current: Option<usize>, from: usize) {
        let Some(items) = s.list() else { return };
        let head = self.head(s);
        match head.as_deref() {
            Some("quote" | "quasiquote" | "define-syntax" | "let-syntax" | "letrec-syntax") => return,
            Some("lambda" | "rlambda" | "plambda") => {
                let at = if head.as_deref() == Some("lambda") { 1 } else { 2 };
                let mark = scope.len();
                for p in items.get(at).and_then(|p| p.list()).unwrap_or_default() {
                    if let Some(n) = p.sym().or_else(|| p.list().and_then(|l| l.first().and_then(|n| n.sym()))) {
                        scope.push((n, None));
                    }
                }
                for b in items.iter().skip(at + 1) {
                    self.walk(b, scope, current, from);
                }
                scope.truncate(mark);
                return;
            }
            Some("let" | "let*") if items.len() >= 2 => {
                let mark = scope.len();
                let bs = items[1].list().unwrap_or_default();
                for b in &bs {
                    if let Some(l) = b.list() {
                        if let Some(v) = l.last() {
                            self.walk(v, scope, current, from);
                        }
                        if let Some(n) = l.first().and_then(|n| n.sym()) {
                            scope.push((n, None));
                        }
                    }
                }
                for b in items.iter().skip(2) {
                    self.walk(b, scope, current, from);
                }
                scope.truncate(mark);
                return;
            }
            Some("letrec") if items.len() >= 2 => {
                let mark = scope.len();
                let bs = items[1].list().unwrap_or_default();
                for b in &bs {
                    if let Some(n) = b.list().and_then(|l| l.first().and_then(|n| n.sym())) {
                        scope.push((n, self.by_form.get(&b.span()).copied()));
                    }
                }
                for b in &bs {
                    match self.by_form.get(&b.span()).copied() {
                        Some(id) => self.walk_node(id, scope, from),
                        None => self.walk(b, scope, current, from),
                    }
                }
                for b in items.iter().skip(2) {
                    self.walk(b, scope, current, from);
                }
                scope.truncate(mark);
                return;
            }
            _ => {}
        }
        if let Some(h) = items.first().and_then(|h| h.sym()) {
            match scope.iter().rev().find(|(n, _)| *n == h).map(|(_, id)| *id) {
                Some(Some(to)) => {
                    if let Some(from_node) = current {
                        self.calls.push(Call { from: from_node, to, args: items[1..].to_vec() });
                    }
                }
                Some(None) => {}
                None => {
                    if WALKING_OPERATIONS.contains(&self.name(h)) && !self.predicted(from, |site| matches!(site, PredictionSite::Call { call, .. } if *call == s.span())) {
                        let what = format!("call of `{}`, which walks a collection", self.name(h));
                        self.missing.push(FxError::at(s.span(), format!("no cost prediction: {what}")));
                    }
                }
            }
        }
        for i in &items {
            self.walk(i, scope, current, from);
        }
    }

    /// Whether a prediction read since `from`, at a site `at` accepts, bounds.
    fn predicted(&self, from: usize, at: impl Fn(&PredictionSite) -> bool) -> bool {
        !self.every
            && self.c.predictions.all[from..].iter().any(|p| p.at_most.is_some() && at(&p.site))
    }

    // ------------------------------------------------------------ parameters
    /// Each collection level of node `i`'s parameters' declared types.
    fn node_params(&mut self, i: usize, from: usize) {
        // The type a binding declares, whose span its predictions name.
        let Some(t) = self.nodes[i].ty else { return };
        let Some(ps) = self.subr_params(&t) else { return };
        let owner = self.name(self.nodes[i].name).to_owned();
        for (index, (pn, pt)) in ps.into_iter().enumerate() {
            let pn = pn.or_else(|| self.nodes[i].params.get(index).and_then(|(n, _)| *n));
            let who = match pn {
                Some(n) => format!("parameter `{}` of `{owner}`", self.name(n)),
                None => format!("parameter {} of `{owner}`", index + 1),
            };
            let subr = t.span();
            self.levels(&pt, &mut Vec::new(), &who, from, &|path| PredictionSite::Param { subr, index, path });
        }
    }

    /// The collection levels of type `t`, at `path` in its parameter, each
    /// missing a bound reported as `who`'s.
    fn levels(&mut self, t: &Syn, path: &mut Vec<usize>, who: &str, from: usize, site: &dyn Fn(Vec<usize>) -> PredictionSite) {
        if matches!(self.head(t).as_deref(), Some("subr" | "->")) {
            return;
        }
        if let Some((ctor, alias)) = self.collection_head(t) {
            let p = path.clone();
            if !self.predicted(from, |s| same_site(s, &site(p.clone()))) {
                let noun = noun(&ctor);
                let level = if path.is_empty() { String::new() } else { format!(", level {}", path.len() + 1) };
                let shown = match alias {
                    Some(a) => format!("{} = {}", self.written(t), self.written(&a)),
                    None => self.written(t),
                };
                self.missing.push(FxError::at(t.span(), format!("no cost prediction: {who}{level}, the {noun} {shown}")));
            }
            // An alias's inner levels take none (§9, Q3).
            if alias.is_some() {
                return;
            }
        }
        let Some(items) = t.list() else { return };
        for (i, part) in items.iter().enumerate().skip(1) {
            path.push(i);
            self.levels(part, path, who, from, site);
            path.pop();
        }
    }

    /// Each `lambda` written with typed parameters, its levels.
    fn typed_lambdas(&mut self, s: &Syn, from: usize) {
        let Some(items) = s.list() else { return };
        match self.head(s).as_deref() {
            Some("quote" | "quasiquote" | "define-syntax" | "let-syntax" | "letrec-syntax") => return,
            Some(h @ ("lambda" | "rlambda")) => {
                let at = if h == "lambda" { 1 } else { 2 };
                let lambda = s.span();
                for (index, p) in items.get(at).and_then(|p| p.list()).unwrap_or_default().iter().enumerate() {
                    if let Some(l) = p.list().filter(|l| l.len() == 2) {
                        let who = match l[0].sym() {
                            Some(n) => format!("parameter `{}` of a `lambda`", self.name(n)),
                            None => format!("parameter {} of a `lambda`", index + 1),
                        };
                        self.levels(&l[1], &mut Vec::new(), &who, from, &|path| PredictionSite::LambdaParam { lambda, index, path });
                    }
                }
            }
            _ => {}
        }
        for i in &items {
            self.typed_lambdas(i, from);
        }
    }

    // ------------------------------------------------------------ loops
    fn loops(&mut self, from: usize) {
        let n = self.nodes.len();
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
        for c in &self.calls {
            edges[c.from].push(c.to);
        }
        for group in strongly_connected(&edges) {
            let looping = group.len() > 1 || edges[group[0]].contains(&group[0]);
            if !looping {
                continue;
            }
            let Some(over) = self.over_collection(&group) else { continue };
            // Its predictions, one at most.
            let preds: Vec<(usize, String)> = self.c.predictions.all[from..]
                .iter()
                .filter_map(|p| match &p.site {
                    PredictionSite::Binding { form, .. } => group.iter().find(|&&g| self.nodes[g].form == *form).map(|&g| (g, p.at_most.as_ref().map(|e| self.written(&e.get())).unwrap_or_default())),
                    _ => None,
                })
                .collect();
            if let Some((g, _)) = preds.iter().find(|(_, e)| *e != preds[0].1) {
                self.refused.push(FxError::at(self.nodes[*g].name_span, "one loop, two predictions: the members of a loop that call each other are predicted once"));
                continue;
            }
            if !self.every && preds.iter().any(|(_, e)| !e.is_empty()) {
                continue;
            }
            let mut members: Vec<usize> = group.clone();
            members.sort_by_key(|&g| self.nodes[g].name_span.start);
            let names: Vec<String> = members.iter().map(|&g| format!("`{}`", self.name(self.nodes[g].name))).collect();
            let (by, coll) = over;
            let whose = if members.len() == 1 { "its".to_owned() } else { format!("`{}`'s", self.name(self.nodes[by].name)) };
            let what = format!("loop {}, over {whose} parameter `{}`", names.join(", "), self.name(coll));
            self.missing.push(FxError::at(self.nodes[members[0]].name_span, format!("no cost prediction: {what}")));
        }
    }

    /// Whether the loop of `group` walks a collection: the member and its
    /// parameter it walks.
    fn over_collection(&self, group: &[usize]) -> Option<(usize, Sym)> {
        for c in &self.calls {
            if !group.contains(&c.from) || !group.contains(&c.to) {
                continue;
            }
            let caller = &self.nodes[c.from];
            let callee = &self.nodes[c.to];
            for (j, arg) in c.args.iter().enumerate() {
                let takes_collection = callee.params.get(j).and_then(|(_, t)| t.as_ref()).is_none_or(|t| self.collection_head(t).is_some());
                if takes_collection {
                    if let Some(p) = self.taken_apart(arg, caller) {
                        return Some((c.from, p));
                    }
                }
                if let Some(coll) = self.stepped_index(arg, caller) {
                    return Some((c.from, coll));
                }
            }
        }
        None
    }

    /// A collection parameter of `caller` that `arg` takes apart.
    fn taken_apart(&self, arg: &Syn, caller: &Node) -> Option<Sym> {
        let items = arg.list()?;
        if let Some(h) = self.head(arg)
            && TAKING_APART.contains(&h.as_str())
            && let Some(p) = items.get(1).and_then(|p| p.sym())
            && let Some((_, t)) = caller.params.iter().find(|(n, _)| *n == Some(p))
            && t.as_ref().is_none_or(|t| self.collection_head(t).is_some())
        {
            return Some(p);
        }
        if self.head(arg).as_deref() == Some("quote") {
            return None;
        }
        items.iter().skip(1).find_map(|i| self.taken_apart(i, caller))
    }

    /// `(+ i 1)`, `(+ 1 i)` or `(- i 1)`, `i` a parameter of `caller` its
    /// body indexes a collection by: the collection's name.
    fn stepped_index(&self, arg: &Syn, caller: &Node) -> Option<Sym> {
        let items = arg.list()?;
        let h = self.head(arg)?;
        if items.len() != 3 || !matches!(h.as_str(), "+" | "-") {
            return None;
        }
        let one = |s: &Syn| matches!(s.view(), crate::heap_syn::V::Number(fixpt_read::Num::Int(1)));
        let i = match (items[1].sym(), items[2].sym()) {
            (Some(i), None) if one(&items[2]) => i,
            (None, Some(i)) if h == "+" && one(&items[1]) => i,
            _ => return None,
        };
        caller.params.iter().find(|(n, _)| *n == Some(i))?;
        caller.body.iter().find_map(|b| self.indexed_by(b, i))
    }

    /// The collection `s` indexes by `i`, somewhere in it.
    fn indexed_by(&self, s: &Syn, i: Sym) -> Option<Sym> {
        let items = s.list()?;
        if let Some(h) = self.head(s)
            && INDEXING.contains(&h.as_str())
            && items.len() >= 3
            && items[2].sym() == Some(i)
        {
            return items[1].sym();
        }
        items.iter().find_map(|x| self.indexed_by(x, i))
    }
}

/// Whether `a` and `b` are the same site.
fn same_site(a: &PredictionSite, b: &PredictionSite) -> bool {
    match (a, b) {
        (PredictionSite::Param { subr: s, index: i, path: p }, PredictionSite::Param { subr: t, index: j, path: q }) => s == t && i == j && p == q,
        (PredictionSite::LambdaParam { lambda: s, index: i, path: p }, PredictionSite::LambdaParam { lambda: t, index: j, path: q }) => s == t && i == j && p == q,
        _ => false,
    }
}

/// What a constructor's values are called in a report.
fn noun(ctor: &str) -> &'static str {
    match ctor {
        "listof" | "nlist" => "list",
        "arrayof" | "narrayof" | "flatarrayof" => "array",
        "stringof" | "string" | "str" | "utf8" => "string",
        "bytevectorof" | "bytes" => "bytevector",
        "mapping" => "mapping",
        "eqtable" => "table",
        _ => "collection",
    }
}

/// The strongly connected parts of the graph `edges`, by Tarjan's
/// algorithm, each a list of its nodes.
pub(crate) fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct T<'e> {
        edges: &'e [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    impl T<'_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on[v] = true;
            for &w in &self.edges[v] {
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(i) if self.on[w] => self.low[v] = self.low[v].min(i),
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                let mut group = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on[w] = false;
                    group.push(w);
                    if w == v {
                        break;
                    }
                }
                self.out.push(group);
            }
        }
    }
    let n = edges.len();
    let mut t = T { edges, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::new(), next: 0, out: Vec::new() };
    for v in 0..n {
        if t.index[v].is_none() {
            t.visit(v);
        }
    }
    t.out
}
