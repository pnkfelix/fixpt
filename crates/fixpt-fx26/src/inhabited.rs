//! Whether a type has a value (`docs/research/verified-specs.md`, §4). The
//! cells' verifier takes an operation that fails to give some value of its
//! type, as ghost code, left out of a build, may fail and be passed over:
//! so of a type that has none it proves nothing.

use crate::ast::{DVar, Size, Ty, TyId, TySet};
use crate::check::Checker;

/// What is known as a type is asked of, a round at a time: in each, every
/// type is looked at once, and taken to have no value when met again, till
/// a round finds no more that have one. (The least answer, in time that a
/// type made of others many times over does not multiply.)
#[derive(Default)]
struct Asking {
    /// The types found to have a value.
    found: TySet,
    /// Those looked at this round.
    tried: TySet,
    /// The generative types being looked into, by which, and the abstract
    /// ones: one made of itself at other types is not followed further.
    named: Vec<u32>,
    vars: Vec<DVar>,
    /// Whether the answer rests on what is known here of sizes.
    sized: bool,
}

impl Checker {
    /// Whether `t` is known to have a value, made in finitely many steps,
    /// each type variable's type having one; and whether that is by what is
    /// known here of sizes. A procedure's type has one, which fails.
    pub(crate) fn inhabited(&mut self, t: TyId) -> (bool, bool) {
        let mut asking = Asking::default();
        loop {
            let known = asking.found.len();
            asking.tried.clear();
            if self.has_value(t, &mut asking) {
                return (true, asking.sized);
            }
            if asking.found.len() == known {
                return (false, asking.sized);
            }
        }
    }

    fn has_value(&mut self, t: TyId, asking: &mut Asking) -> bool {
        let t = self.arena.resolve(t);
        if asking.found.contains(&t) {
            return true;
        }
        if !asking.tried.insert(t) {
            return false;
        }
        let has = self.has_value_of(t, asking);
        if has {
            asking.found.insert(t);
        }
        has
    }

    fn has_value_of(&mut self, t: TyId, asking: &mut Asking) -> bool {
        match self.arena.get(t).clone() {
            Ty::Void => false,
            Ty::Union(ts) => ts.iter().any(|t| self.has_value(*t, asking)),
            Ty::Sum(arms, _) => arms.iter().any(|(_, t)| self.has_value(*t, asking)),
            Ty::Product(fields, _) => fields.iter().all(|(_, t)| self.has_value(*t, asking)),
            Ty::Module { vals, .. } => vals.iter().all(|(_, t)| self.has_value(*t, asking)),
            Ty::Bloblet { fields, .. } => fields.iter().all(|t| self.has_value(*t, asking)),
            Ty::Pair(a, b, _, or_nil) => or_nil || (self.has_value(a, asking) && self.has_value(b, asking)),
            Ty::Ref(t, _) => self.has_value(t, asking),
            Ty::Nat(n) => self.size_may_be(&n, asking),
            Ty::NList { elem, size, .. } => self.size_may_be(&size, asking) && (matches!(size, Size::Finite) || size.as_lit() == Some(0) || self.has_value(elem, asking)),
            Ty::Array(elem, size, _) => self.size_may_be(&size, asking) && (matches!(size, Size::Finite) || size.as_lit() == Some(0) || self.has_value(elem, asking)),
            Ty::Poly { body, .. } => self.has_value(body, asking),
            Ty::Named { which, args } => {
                let g = &self.generatives[which as usize];
                // The language's own, each with values of its own.
                if which <= crate::check::PROCESS_INDEX && !g.datatype {
                    return true;
                }
                if asking.named.contains(&which) {
                    return false;
                }
                // A datatype's variant with an invariant may have no value:
                // but the one its witness is of has, if its members have,
                // as whoever proves the witness shows (`TODO.md` §362).
                let unsure: Vec<_> = g.invariants.iter().map(|(tag, _)| *tag).filter(|tag| Some(*tag) != g.witness).collect();
                asking.named.push(which);
                let rep = self.unfold(which, &args);
                let has = match self.arena.get(self.arena.resolve(rep)).clone() {
                    Ty::Sum(arms, _) if !unsure.is_empty() => arms.iter().any(|(tag, t)| !unsure.contains(tag) && self.has_value(*t, asking)),
                    _ => self.has_value(rep, asking),
                };
                asking.named.pop();
                has
            }
            // A module's datatype, within the module; any other abstract
            // type, or a parameter: one that has a value.
            Ty::Var(v) => {
                if asking.vars.contains(&v) {
                    return false;
                }
                let Some(rep) = self.datatype_view(t) else { return true };
                asking.vars.push(v);
                let has = self.has_value(rep, asking);
                asking.vars.pop();
                has
            }
            Ty::App { fun, .. } => {
                let Ty::Var(v) = *self.arena.get(self.arena.resolve(fun)) else { return true };
                if asking.vars.contains(&v) {
                    return false;
                }
                let Some(rep) = self.datatype_view(t) else { return true };
                asking.vars.push(v);
                let has = self.has_value(rep, asking);
                asking.vars.pop();
                has
            }
            _ => true,
        }
    }

    /// Whether size `n` is one, 0 or more, by what is known here.
    fn size_may_be(&mut self, n: &Size, asking: &mut Asking) -> bool {
        if let Size::Lin { k, terms } = n
            && (*k < 0 || terms.iter().any(|(_, c)| *c < 0))
        {
            asking.sized = true;
            return self.size_nonneg(n);
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fixpt_read::FileId;

    /// Each type of these, by whether it has a value.
    #[test]
    fn types_with_a_value() {
        let text = include_str!("../tests/inhabited-types.fx");
        for (ty, has) in [
            ("int", true),
            ("void", false),
            ("u", false),
            ("a", false),
            ("t", true),
            ("(box int)", true),
            ("pos", true),
            ("odd", false),
            ("rest", false),
            ("ping", false),
            ("pong", false),
            ("(box u)", false),
            ("(listof u acyclic)", true),
            ("(pairof int u acyclic)", false),
            ("(oneof int (pairof int u acyclic))", true),
            ("(subr pure (int) u)", true),
            ("(dletrec ((l (pairof int l acyclic))) l)", false),
            ("(dletrec ((l (oneof nil (pairof int l acyclic)))) l)", true),
        ] {
            let mut c = Checker::new();
            let forms = c.read_in(FileId(0), &format!("{text} (define-type asked {ty}) (define g (subr pure (asked) unit) (lambda (x) #u))")).unwrap_or_else(|e| panic!("{ty}: {}", e.message));
            let done = c.declare_ahead(&forms).unwrap_or_else(|e| panic!("{ty}: {}", e.message));
            for (f, done) in forms.iter().zip(done) {
                if !done {
                    c.top_all(f).unwrap_or_else(|e| panic!("{ty}: {}", e.message));
                }
            }
            let g = c.interner.get("g").and_then(|g| c.global_type(g)).expect("defined");
            let (_, params, _) = c.arena.get(c.arena.resolve(g)).as_subr().expect("a procedure");
            assert_eq!(c.inhabited(params[0]), (has, false), "{ty}");
        }
    }
}
