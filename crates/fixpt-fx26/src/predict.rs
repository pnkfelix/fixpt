//! Cost predictions, as read (`docs/research/cost-predictions.md`, step 1;
//! `TODO.md` §366).
//!
//! A prediction is an upper bound, `#:at-most E`, optionally naming a size,
//! `#:of-size n`, written last in the form it qualifies: on each collection
//! constructor in a parameter's type, one per level; after a recursive
//! binding's type, for the loop; and last in a call of a standard operation
//! that walks a collection. `#:at-least` is reserved and refused.
//!
//! A prediction is not part of the type (§2.6): each is taken out of the
//! syntax as soon as it is read, before macros are expanded, and kept here,
//! on the checker, with where it was written. Every later pass sees the
//! program as if it had none.
//!
//! Step 2: each bound is checked an `int`, and `pure`, over the program's
//! globals and the sizes named before it (`Prediction::scope`), as the
//! top-level form it is in is checked (`check_cost_predictions`).

use fixpt_read::{Span, Sym};

use crate::check::Checker;
use crate::error::{FxError, R};
use crate::heap_syn::{Form, Syn, V};

/// Where a prediction was written.
#[derive(Clone, Debug)]
pub enum PredictionSite {
    /// The `index`th parameter of the procedure type written at `subr`
    /// (`(subr E (param …) R)`, `(-> (param …) R)`), at the constructor
    /// reached from the parameter's type by `path`: each step the position
    /// of a part in the list it is in.
    Param { subr: Span, index: usize, path: Vec<usize> },
    /// The `index`th parameter `(x T)` of the `lambda` at `lambda`, by
    /// `path` as above.
    LambdaParam { lambda: Span, index: usize, path: Vec<usize> },
    /// A recursive binding's loop: a `define`, `define*`, `define-rec`
    /// member or `letrec` binding of `name`, the binding written at `form`.
    Binding { form: Span, name: Sym },
    /// A call of the walking standard operation `op`, at `call`.
    Call { call: Span, op: Sym },
}

/// One prediction: where, what it names, and its bound as written.
#[derive(Clone, Debug)]
pub struct Prediction {
    pub site: PredictionSite,
    /// The constructor, binding or call it qualifies.
    pub span: Span,
    /// `#:of-size n`.
    pub of_size: Option<Sym>,
    /// `#:at-most E`: `E` as written, held.
    pub at_most: Option<Form>,
    /// The names `E` may use besides the program's: those `#:of-size`
    /// named before it in its procedure's parameters, left to right and
    /// each level before the levels in it, and in each procedure it is in
    /// (§2.4).
    pub scope: Vec<Sym>,
    /// The top-level form it was written in, as read: `E` is checked as
    /// that form is, where its globals are (`check_cost_predictions`).
    pub top: Span,
    /// Whether `E` has been checked.
    pub checked: bool,
    /// `E`, parsed and checked, for check mode to lower (`lower_cost`).
    pub exp: Option<crate::ast::ExpId>,
    /// On a parameter's type, the constructor it is written on, as kept
    /// (its predictions and those within it taken out).
    pub ctor: Option<Form>,
    /// What the constructor's values are, found when `E` is checked: how
    /// check mode measures a value of the level (`LevelKind`).
    pub kind: Option<LevelKind>,
}

/// What a parameter level's values are, by its type: how check mode reads
/// a value's size, `None` where its type says none of these.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelKind {
    List,
    Array,
    String,
    Mapping,
}

/// A binding a prediction is written in: its name, its form, its type's
/// and its value's places, and whether it is a top-level one (a global).
#[derive(Clone, Debug)]
pub struct BindingPlaces {
    pub name: Sym,
    pub form: Span,
    pub ty: Span,
    pub value: Span,
    pub global: bool,
}

/// The cost predictions read, and the walk's state as it reads them.
#[derive(Clone, Debug, Default)]
pub struct CostPredictions {
    /// Each prediction read, in the order read.
    pub all: Vec<Prediction>,
    /// The names in scope where the walk is (`Prediction::scope`).
    scope: Vec<Sym>,
    /// The top-level form the walk is in.
    top: Option<Span>,
    /// Whether the walk is in a top-level `define-rec`'s bindings.
    in_top_rec: bool,
    /// Each binding a prediction is written in, by its places.
    pub bindings: Vec<BindingPlaces>,
    /// Check mode (`--check-cost-predictions`), and its `k`: the bits by
    /// which observed may pass predicted before it is reported (§4.4).
    pub check: Option<u32>,
    /// In check mode, check by fuel (`--cost-prediction-fuel N`): the steps
    /// allowed a predicted loop per unit of its bound; nothing else counted.
    pub fuel: Option<u64>,
    /// In check mode, each text read as the session's, where it starts in
    /// characters and its name: for the places reports give (`place`).
    pub places: Vec<(usize, String, std::sync::Arc<str>)>,
    /// In check mode, each procedure's walk summary, by its value's place:
    /// the positions of the parameters whose outer level it walks
    /// (`lower_cost`). Kept as definitions are lowered, so a later one
    /// finds an earlier one's.
    pub walks: std::sync::Arc<std::sync::Mutex<fixpt_hash::HashMap<Span, Vec<usize>>>>,
    /// In check mode, each global's value's place, as its definition was
    /// last lowered, to find its summary from a call by name.
    pub global_values: std::sync::Arc<std::sync::Mutex<fixpt_hash::HashMap<Sym, Span>>>,
}

impl CostPredictions {
    /// Where `span` is, `name:line:col`, as reports give it.
    pub fn place(&self, span: Span) -> String {
        let at = span.start as usize;
        match self.places.iter().rev().find(|(start, _, _)| *start <= at) {
            Some((start, name, text)) => {
                let (line, col) = crate::chars::line_col(text, at - start);
                format!("{name}:{line}:{col}")
            }
            None => format!("<fx26>:{at}"),
        }
    }
}

/// The constructors whose values are collections, which take a prediction
/// in a parameter's type (§2.2). A bare name (an alias, or `string`)
/// takes one too, written `(name #:at-most E)` (§9, Q2 and Q3).
pub const COLLECTION_CONSTRUCTORS: &[&str] =
    &["listof", "nlist", "arrayof", "narrayof", "flatarrayof", "stringof", "string", "bytevectorof", "utf8", "bytes", "str", "mapping", "eqtable"];

/// The standard operations that walk a collection, whose calls take a
/// prediction last (§2.3).
pub const WALKING_OPERATIONS: &[&str] =
    &["append", "reverse", "list-length", "length", "list->array", "array->list", "equal?", "mapping-for-each",
      "string-append", "substring", "string-copy", "string->list", "list->string"];

const WHERE: &str =
    "a cost prediction is written on a collection in a parameter's type, after a recursive binding's type, or last in a call of an operation that walks a collection";

/// A clause read: what it names and bounds, and where it starts.
struct Clause {
    at: Span,
    of_size: Option<Sym>,
    at_most: Option<Syn>,
}

impl Checker {
    /// `forms`, each with its cost predictions taken out and recorded
    /// (`Checker::predictions`).
    pub(crate) fn take_cost_predictions(&mut self, forms: Vec<Syn>) -> R<Vec<Syn>> {
        let mut out = Vec::with_capacity(forms.len());
        for f in forms {
            self.predictions.top = Some(f.span());
            self.predictions.scope.clear();
            let r = self.predictions_walk(f);
            self.predictions.top = None;
            out.push(r?);
        }
        Ok(out)
    }

    /// Each bound written in a top-level form read before the one at `at`,
    /// or in it, checked if not yet (`check_prediction`): called as each
    /// top-level form is checked, before it, so that a bound sees the
    /// globals defined before its form.
    pub(crate) fn check_cost_predictions(&mut self, at: Span) -> R<()> {
        for i in 0..self.predictions.all.len() {
            let p = &self.predictions.all[i];
            if p.checked || p.top.file != at.file || p.top.start >= at.end {
                continue;
            }
            self.predictions.all[i].checked = true;
            let p = self.predictions.all[i].clone();
            let exp = self.check_prediction(&p)?;
            self.predictions.all[i].exp = exp;
            self.predictions.all[i].kind = self.level_kind(&p);
        }
        Ok(())
    }

    /// What the values of `p`'s level are, by its constructor's type, an
    /// alias seen through: `None` if it is on no parameter's type, or its
    /// type is none of `LevelKind`'s, or does not parse here (a region of
    /// a `poly` around it, say). A level of no kind is counted by its walks
    /// alone.
    fn level_kind(&mut self, p: &Prediction) -> Option<LevelKind> {
        let s = p.ctor.as_ref()?.get();
        let mark = self.mark();
        let t = self.parse_type_syn(&s);
        let kind = t.ok().and_then(|t| self.kind_of(t));
        self.rollback(mark);
        kind
    }

    fn kind_of(&self, t: crate::ast::TyId) -> Option<LevelKind> {
        use crate::ast::Ty;
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Pair(..) | Ty::Nil | Ty::NList { .. } => Some(LevelKind::List),
            Ty::Union(ts) => ts.iter().all(|t| self.kind_of(*t) == Some(LevelKind::List)).then_some(LevelKind::List),
            Ty::Array(..) => Some(LevelKind::Array),
            Ty::Base(s) if matches!(self.name(*s), "string" | "str" | "utf8" | "bytes" | "bytevector") => Some(LevelKind::String),
            Ty::Named { which, .. } if matches!(self.name(self.generatives[*which as usize].name), "mapping" | "ordered-mapping" | "eqtable") => {
                Some(LevelKind::Mapping)
            }
            _ => None,
        }
    }

    /// `p`'s bound checked: an `int`, and `pure`, over the program's
    /// globals and the names in its scope, each an `int` (§2.4).
    fn check_prediction(&mut self, p: &Prediction) -> R<Option<crate::ast::ExpId>> {
        // A loop's own size has no meaning yet in check mode (§9, Q5).
        if self.predictions.check.is_some()
            && let (PredictionSite::Binding { .. }, Some(n)) = (&p.site, p.of_size)
        {
            let what = format!("`#:of-size {}` on a loop has no meaning yet in check mode (`--check-cost-predictions`)", self.name(n));
            return Err(FxError::at(p.span, what));
        }
        let Some(e) = &p.at_most else {
            return Ok(None);
        };
        let s = e.get();
        let span = s.span();
        let mark = self.mark();
        let int = self.int;
        for n in &p.scope {
            self.env.push((*n, int));
        }
        let r = self.parse_exp_syn(&s).and_then(|x| self.synth(x).map(|r| (x, r)));
        self.rollback(mark);
        let (x, (t, eff)) = r?;
        if !eff.is_pure() {
            return Err(FxError::at(span, format!("a cost prediction must be pure, and this one has {}", self.show_effect(&eff))));
        }
        if !self.subtype(t, int) {
            return Err(FxError::at(span, format!("a cost prediction is an `int`, and this one is {}", self.show_ty(t))));
        }
        Ok(Some(x))
    }

    fn prediction_keyword(&self, s: &Syn) -> Option<&'static str> {
        match s.view() {
            V::Keyword(w) => match self.name(w) {
                "of-size" => Some("of-size"),
                "at-most" => Some("at-most"),
                "at-least" => Some("at-least"),
                _ => None,
            },
            _ => None,
        }
    }

    /// `items[from..to]` read as a clause, if one starts there: every item
    /// from the first prediction keyword on must be one, with its value.
    /// The items before it, and the clause.
    fn take_clause(&self, items: &[Syn], from: usize, to: usize) -> R<(Vec<Syn>, Option<Clause>)> {
        let Some(start) = (from..to).find(|&i| self.prediction_keyword(&items[i]).is_some()) else {
            return Ok((items.to_vec(), None));
        };
        let mut clause = Clause { at: items[start].span(), of_size: None, at_most: None };
        let mut i = start;
        while i < to {
            let Some(k) = self.prediction_keyword(&items[i]) else {
                return Err(FxError::at(items[i].span(), "a cost prediction is written last: `#:of-size n` then `#:at-most E`, after the rest"));
            };
            let Some(v) = items.get(i + 1).filter(|_| i + 1 < to) else {
                return Err(FxError::at(items[i].span(), format!("`#:{k}` takes a value after it")));
            };
            match k {
                "of-size" => {
                    if clause.of_size.is_some() {
                        return Err(FxError::at(items[i].span(), "`#:of-size` once"));
                    }
                    if clause.at_most.is_some() {
                        return Err(FxError::at(items[i].span(), "`#:of-size n` comes before `#:at-most E`"));
                    }
                    clause.of_size = Some(v.sym().ok_or_else(|| FxError::at(v.span(), "`#:of-size` names a size: a name"))?);
                }
                "at-most" => {
                    if clause.at_most.is_some() {
                        return Err(FxError::at(items[i].span(), "`#:at-most` once"));
                    }
                    clause.at_most = Some(*v);
                }
                _ => return Err(FxError::at(items[i].span(), "`#:at-least`, a lower bound, is reserved and not yet implemented")),
            }
            i += 2;
        }
        let mut kept = items[..start].to_vec();
        kept.extend_from_slice(&items[to..]);
        Ok((kept, Some(clause)))
    }

    /// `clause`, at `site`, recorded with the names in scope; the name it
    /// gives, in scope after it.
    fn record_prediction(&mut self, site: PredictionSite, span: Span, clause: Clause) {
        let scope = self.predictions.scope.clone();
        let of_size = clause.of_size;
        self.record_prediction_in(site, span, clause, scope);
        if let Some(n) = of_size {
            self.predictions.scope.push(n);
        }
    }

    /// `clause`, at `site`, recorded with the names `scope`.
    fn record_prediction_in(&mut self, site: PredictionSite, span: Span, clause: Clause, scope: Vec<Sym>) {
        let _ = clause.at;
        let at_most = clause.at_most.map(Form::new);
        let top = self.predictions.top.unwrap_or(span);
        self.predictions.all.push(Prediction { site, span, of_size: clause.of_size, at_most, scope, top, checked: false, exp: None, ctor: None, kind: None });
    }

    fn head_name(&self, items: &[Syn]) -> Option<&str> {
        items.first().and_then(|h| h.sym()).map(|s| self.name(s))
    }

    /// Whether `s` has a prediction keyword anywhere in it.
    fn has_predictions(&self, s: &Syn) -> bool {
        match s.list() {
            Some(items) => items.iter().any(|i| self.prediction_keyword(i).is_some() || self.has_predictions(i)),
            None => false,
        }
    }

    /// `s` with its predictions taken out, walking every form in it; `s`
    /// itself, not rebuilt, if it has none.
    /// The names `s` gives (`#:of-size`) are in scope only in it.
    fn predictions_walk(&mut self, s: Syn) -> R<Syn> {
        let mark = self.predictions.scope.len();
        let r = self.predictions_walk_giving(s);
        self.predictions.scope.truncate(mark);
        r
    }

    /// `predictions_walk`, the names `s` gives left in scope after it: of a
    /// procedure type, its parameters', for the loop and body its binding
    /// qualifies.
    fn predictions_walk_giving(&mut self, s: Syn) -> R<Syn> {
        if !self.has_predictions(&s) {
            return Ok(s);
        }
        let Some(items) = s.list() else {
            return Ok(s);
        };
        let head = self.head_name(&items).map(str::to_owned);
        let items: Vec<Syn> = match head.as_deref() {
            // Data, and macros' own text, are not walked.
            Some("quote" | "quasiquote" | "syntax-rules" | "define-syntax" | "let-syntax" | "letrec-syntax" | "er-macro-transformer" | "ir-macro-transformer") => {
                return Ok(s);
            }
            Some("subr") => {
                let at = if items.len() >= 5 && items[1].list().as_deref().and_then(|l| self.head_name(l)) == Some("conv") { 3 } else { 2 };
                self.subr_params(&items, at, s.span())?
            }
            Some("->") => self.subr_params(&items, 1, s.span())?,
            Some("lambda") => self.lambda_params(&items, 1, s.span())?,
            Some("rlambda") => self.lambda_params(&items, 2, s.span())?,
            Some("define" | "define*") if items.len() >= 4 => {
                let out = self.binding(&items, 1, s.span())?;
                return Ok(Syn::lst(s.at(), out));
            }
            Some("define-rec") => {
                let mut out = vec![items[0]];
                let was = std::mem::replace(&mut self.predictions.in_top_rec, self.predictions.top == Some(s.span()));
                for b in &items[1..] {
                    match self.binding_list(b) {
                        Ok(b) => out.push(b),
                        Err(e) => {
                            self.predictions.in_top_rec = was;
                            return Err(e);
                        }
                    }
                }
                self.predictions.in_top_rec = was;
                return Ok(Syn::lst(s.at(), out));
            }
            Some("letrec") if items.len() >= 2 => {
                let mut out = items.clone();
                if let Some(bs) = items[1].list() {
                    let bs = bs.iter().map(|b| self.binding_list(b)).collect::<R<Vec<_>>>()?;
                    out[1] = Syn::lst(items[1].at(), bs);
                }
                for body in &mut out[2..] {
                    *body = self.predictions_walk(*body)?;
                }
                return Ok(Syn::lst(s.at(), out));
            }
            Some(op) if WALKING_OPERATIONS.contains(&op) => {
                let (kept, clause) = self.take_clause(&items, 1, items.len())?;
                if let Some(c) = clause {
                    let op = items[0].sym().expect("a name");
                    self.record_prediction(PredictionSite::Call { call: s.span(), op }, s.span(), c);
                }
                kept
            }
            _ => items,
        };
        if let Some(k) = items.iter().find(|i| self.prediction_keyword(i).is_some()) {
            return Err(FxError::at(k.span(), WHERE));
        }
        let walked = items.into_iter().map(|i| self.predictions_walk(i)).collect::<R<Vec<_>>>()?;
        Ok(Syn::lst(s.at(), walked))
    }

    /// A binding `(name type clause … init)`, as `define-rec` and `letrec`
    /// write each.
    fn binding_list(&mut self, b: &Syn) -> R<Syn> {
        let Some(parts) = b.list() else {
            return Ok(*b);
        };
        if parts.len() < 3 {
            return Ok(*b);
        }
        let mut whole = vec![*b];
        whole.extend(parts);
        let mark = self.predictions.scope.len();
        let out = self.binding(&whole, 1, b.span());
        self.predictions.scope.truncate(mark);
        Ok(Syn::lst(b.at(), out?[1..].to_vec()))
    }

    /// `items`, of which `items[name]` is a binding's name, the next its
    /// type, the last its value: a clause between the type and the value
    /// is the loop's. Walked: the type first, the names its parameters
    /// give left in scope for the loop's clause and the value.
    fn binding(&mut self, items: &[Syn], name: usize, form: Span) -> R<Vec<Syn>> {
        if items.len() > name + 1 && self.prediction_keyword(&items[name + 1]).is_some() {
            return Err(FxError::at(items[name + 1].span(), "a loop's cost prediction comes after its type"));
        }
        let (mut kept, clause) = self.take_clause(items, name + 2, items.len() - 1)?;
        if let Some(k) = kept[..name + 1].iter().find(|i| self.prediction_keyword(i).is_some()) {
            return Err(FxError::at(k.span(), WHERE));
        }
        kept[name + 1] = self.predictions_walk_giving(kept[name + 1])?;
        if let Some(n) = items[name].sym() {
            let global = self.predictions.top == Some(form) || self.predictions.in_top_rec;
            let value = kept[kept.len() - 1].span();
            self.predictions.bindings.push(BindingPlaces { name: n, form, ty: kept[name + 1].span(), value, global });
        }
        let was = std::mem::replace(&mut self.predictions.in_top_rec, false);
        if let Some(c) = clause {
            let n = items[name].sym().ok_or_else(|| FxError::at(items[name].span(), "a name"))?;
            self.record_prediction(PredictionSite::Binding { form, name: n }, form, c);
        }
        let r = kept[name + 2..].iter().map(|v| self.predictions_walk(*v)).collect::<R<Vec<_>>>();
        self.predictions.in_top_rec = was;
        kept.splice(name + 2.., r?);
        Ok(kept)
    }

    /// A procedure type's items, its parameter list at `items[at]`, each
    /// parameter's type's predictions taken out.
    fn subr_params(&mut self, items: &[Syn], at: usize, subr: Span) -> R<Vec<Syn>> {
        let mut out = items.to_vec();
        let Some(params) = items.get(at).and_then(|p| p.list()) else {
            return Ok(out);
        };
        let mut new = Vec::new();
        for (index, p) in params.iter().enumerate() {
            // `(name : type)`: the type is the third part.
            let named = p.list().filter(|l| l.len() == 3 && l[1].sym().is_some_and(|c| self.name(c) == ":"));
            new.push(match named {
                Some(l) => {
                    let t = self.type_predictions(&l[2], &mut |path| PredictionSite::Param { subr, index, path }, &mut Vec::new())?;
                    Syn::lst(p.at(), vec![l[0], l[1], t])
                }
                None => self.type_predictions(p, &mut |path| PredictionSite::Param { subr, index, path }, &mut Vec::new())?,
            });
        }
        out[at] = Syn::lst(items[at].at(), new);
        Ok(out)
    }

    /// A `lambda`'s items, its parameter list at `items[at]`.
    fn lambda_params(&mut self, items: &[Syn], at: usize, lambda: Span) -> R<Vec<Syn>> {
        let mut out = items.to_vec();
        let Some(params) = items.get(at).and_then(|p| p.list()) else {
            return Ok(out);
        };
        let mut new = Vec::new();
        for (index, p) in params.iter().enumerate() {
            new.push(match p.list().filter(|l| l.len() == 2) {
                Some(l) => {
                    let t = self.type_predictions(&l[1], &mut |path| PredictionSite::LambdaParam { lambda, index, path }, &mut Vec::new())?;
                    Syn::lst(p.at(), vec![l[0], t])
                }
                None => *p,
            });
        }
        out[at] = Syn::lst(items[at].at(), new);
        Ok(out)
    }

    /// Type `t`, its constructors' predictions taken out and recorded at the
    /// site `site` makes of each one's path. A procedure type in it is left
    /// to the walk, as its parameters are its own.
    fn type_predictions(&mut self, t: &Syn, site: &mut dyn FnMut(Vec<usize>) -> PredictionSite, path: &mut Vec<usize>) -> R<Syn> {
        let Some(items) = t.list() else {
            return Ok(*t);
        };
        if matches!(self.head_name(&items), Some("subr" | "->")) {
            return Ok(*t);
        }
        let (kept, clause) = self.take_clause(&items, 1, items.len())?;
        if let Some(c) = &clause {
            let head = self.head_name(&kept).map(str::to_owned);
            let alone = kept.len() == 1 && kept[0].sym().is_some();
            if !alone && !head.as_deref().is_some_and(|h| COLLECTION_CONSTRUCTORS.contains(&h)) {
                return Err(FxError::at(c.at, format!("a cost prediction is written on a collection's constructor ({}), or on a name for one", COLLECTION_CONSTRUCTORS.join(", "))));
            }
        }
        // Its own bound sees the names before it; the levels in it see its
        // name too, which is in scope from here on.
        let scope = self.predictions.scope.clone();
        if let Some(n) = clause.as_ref().and_then(|c| c.of_size) {
            self.predictions.scope.push(n);
        }
        let mut parts = Vec::new();
        for (i, part) in kept.iter().enumerate() {
            if i == 0 {
                parts.push(*part);
                continue;
            }
            path.push(i);
            parts.push(self.type_predictions(part, site, path)?);
            path.pop();
        }
        let kept = if parts.len() == 1 && clause.is_some() { parts[0] } else { Syn::lst(t.at(), parts) };
        if let Some(c) = clause {
            self.record_prediction_in(site(path.clone()), t.span(), c, scope);
            if let Some(p) = self.predictions.all.last_mut() {
                p.ctor = Some(Form::new(kept));
            }
        }
        Ok(kept)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fixpt_read::FileId;

    fn read(text: &str) -> (Checker, R<Vec<crate::heap_syn::Form>>) {
        let mut c = Checker::new();
        let r = c.read_in(FileId(0), text);
        (c, r)
    }

    #[test]
    fn a_parameters_levels_are_taken_out() {
        let (c, r) = read(
            "(define f (subr pure ((xs : (listof (listof int acyclic #:of-size m #:at-most 16) acyclic #:of-size n #:at-most 1000))) int)
               (lambda (xs) 0))",
        );
        r.expect("reads");
        assert_eq!(c.predictions.all.len(), 2);
        let paths: Vec<_> = c
            .predictions
            .all
            .iter()
            .map(|p| match &p.site {
                PredictionSite::Param { index, path, .. } => (*index, path.clone(), c.name(p.of_size.unwrap()).to_owned()),
                s => panic!("{s:?}"),
            })
            .collect();
        assert_eq!(paths, vec![(0, vec![1], "m".to_owned()), (0, vec![], "n".to_owned())]);
    }

    #[test]
    fn a_loop_and_a_call() {
        let (c, r) = read(
            "(define f (subr pure ((x : int) (l : (listof int acyclic))) bool) #:at-most 64
               (lambda (x l) (if (equal? l l #:at-most 8) #t #f)))",
        );
        r.expect("reads");
        assert!(matches!(c.predictions.all[0].site, PredictionSite::Binding { .. }));
        assert!(matches!(c.predictions.all[1].site, PredictionSite::Call { .. }));
    }

    #[test]
    fn an_alias_takes_one() {
        let (c, r) = read("(define-type ints (listof int acyclic)) (define f (subr pure ((l : (ints #:at-most 10))) int) (lambda (l) 0))");
        r.expect("reads");
        assert_eq!(c.predictions.all.len(), 1);
    }

    /// `text`, checked as a program.
    fn checked(text: &str) -> R<()> {
        let mut c = Checker::new();
        c.check_program(text).map(|_| ())
    }

    /// A program whose last loop's bound is `BOUND`, to be filled in.
    const PROBE: &str = include_str!("predict-bounds-probe.txt");

    #[test]
    fn bounds_see_the_names_before_them() {
        for bound in ["17", "n", "(min r 17)", "(+ r n)", "(* m n)", "(- (* 32 32) 1)"] {
            let text = PROBE.replace("BOUND", bound);
            checked(&text).unwrap_or_else(|e| panic!("{bound}: {}", e.message));
        }
    }

    #[test]
    fn bounds_refused() {
        for (bound, says) in [
            ("limit", "limit"),
            ("k", "k"),
            ("#t", "is an `int`"),
            ("(begin (display 1) 3)", "must be pure"),
            ("nowhere", "nowhere"),
        ] {
            let text = PROBE.replace("BOUND", bound);
            let e = checked(&text).expect_err(bound);
            assert!(e.message.contains(says), "{bound}: {}", e.message);
        }
        // A procedure's names are not another's.
        let text = "(define f (subr pure ((l : (listof int acyclic #:of-size n))) int) (lambda (l) 0))
                    (define g (subr pure ((x : int)) int) #:at-most n (lambda (x) x))
                    (g 1)";
        let e = checked(text).expect_err("n out of scope");
        assert!(e.message.contains('n'), "{}", e.message);
    }

    #[test]
    fn refusals() {
        for (text, says) in [
            ("(define-type t (listof int acyclic #:at-most 3))", "a cost prediction is written on"),
            ("(define f (subr pure ((l : (listof int acyclic #:at-least 1))) int) (lambda (l) 0))", "reserved"),
            ("(define f (subr pure ((l : (pairof int int @heap #:at-most 1))) int) (lambda (l) 0))", "collection's constructor"),
            ("(define f (subr pure ((l : (listof int acyclic #:at-most 1 #:of-size n))) int) (lambda (l) 0))", "comes before"),
            ("(define f #:at-most 3 (lambda (l) 0))", "after its type"),
        ] {
            let (_, r) = read(text);
            let e = r.expect_err(text);
            assert!(e.message.contains(says), "{text}: {}", e.message);
        }
    }
}
