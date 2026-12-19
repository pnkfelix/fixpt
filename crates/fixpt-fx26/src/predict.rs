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
}

/// The constructors whose values are collections, which take a prediction
/// in a parameter's type (§2.2). A bare name (an alias, or `string`)
/// takes one too, written `(name #:at-most E)` (§9, Q2 and Q3).
pub const COLLECTION_CONSTRUCTORS: &[&str] =
    &["listof", "nlist", "arrayof", "narrayof", "flatarrayof", "stringof", "string", "bytevectorof", "utf8", "bytes", "str", "mapping", "eqtable"];

/// The standard operations that walk a collection, whose calls take a
/// prediction last (§2.3).
pub const WALKING_OPERATIONS: &[&str] =
    &["append", "reverse", "list-length", "length", "member", "memq", "assoc", "assq", "list->array", "array->list", "equal?", "mapping-for-each"];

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
        forms.into_iter().map(|f| self.predictions_walk(f)).collect()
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

    fn record_prediction(&mut self, site: PredictionSite, span: Span, clause: Clause) {
        let _ = clause.at;
        let at_most = clause.at_most.map(Form::new);
        self.predictions.push(Prediction { site, span, of_size: clause.of_size, at_most });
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
    fn predictions_walk(&mut self, s: Syn) -> R<Syn> {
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
            Some("define" | "define*") if items.len() >= 4 => self.binding(&items, 1, s.span())?,
            Some("define-rec") => {
                let mut out = vec![items[0]];
                for b in &items[1..] {
                    out.push(self.binding_list(b)?);
                }
                out
            }
            Some("letrec") if items.len() >= 2 => {
                let mut out = items.clone();
                if let Some(bs) = items[1].list() {
                    let bs = bs.iter().map(|b| self.binding_list(b)).collect::<R<Vec<_>>>()?;
                    out[1] = Syn::lst(items[1].at(), bs);
                }
                out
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
        let out = self.binding(&whole, 1, b.span())?;
        Ok(Syn::lst(b.at(), out[1..].to_vec()))
    }

    /// `items`, of which `items[name]` is a binding's name, the next its
    /// type, the last its value: a clause between the type and the value
    /// is the loop's.
    fn binding(&mut self, items: &[Syn], name: usize, form: Span) -> R<Vec<Syn>> {
        if items.len() > name + 1 && self.prediction_keyword(&items[name + 1]).is_some() {
            return Err(FxError::at(items[name + 1].span(), "a loop's cost prediction comes after its type"));
        }
        let (kept, clause) = self.take_clause(items, name + 2, items.len() - 1)?;
        if let Some(c) = clause {
            let n = items[name].sym().ok_or_else(|| FxError::at(items[name].span(), "a name"))?;
            self.record_prediction(PredictionSite::Binding { form, name: n }, form, c);
        }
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
        if let Some(c) = clause {
            self.record_prediction(site(path.clone()), t.span(), c);
            if parts.len() == 1 {
                return Ok(parts[0]);
            }
        }
        Ok(Syn::lst(t.at(), parts))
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
        assert_eq!(c.predictions.len(), 2);
        let paths: Vec<_> = c
            .predictions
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
               (lambda (x l) (if (member x l #:at-most 8) #t #f)))",
        );
        r.expect("reads");
        assert!(matches!(c.predictions[0].site, PredictionSite::Binding { .. }));
        assert!(matches!(c.predictions[1].site, PredictionSite::Call { .. }));
    }

    #[test]
    fn an_alias_takes_one() {
        let (c, r) = read("(define-type ints (listof int acyclic)) (define f (subr pure ((l : (ints #:at-most 10))) int) (lambda (l) 0))");
        r.expect("reads");
        assert_eq!(c.predictions.len(), 1);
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
