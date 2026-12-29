//! What a type hidden behind a name could hide: a loop that says no `spin`
//! (`docs/research/hidden-loops.md`, `TODO.md` §375). As the FX-26
//! checker's, in `check-holds.fx`.

use crate::ast::*;
use crate::check::Checker;
use crate::error::{FxError, R};
use fixpt_hash::HashMap;
use fixpt_read::Sym;

/// Why a hidden type is refused, and the procedure in it that is why.
enum Hides {
    /// It reads what the atom names, or has an effect not known here.
    Reads(Atom, TyId),
    /// It could be given itself.
    Itself(TyId),
}

/// What an instantiation could hide.
enum Knot {
    /// A knot through this region.
    At(Region),
    /// The same, two of its regions being this one.
    Same(Region),
    /// One, or a self-application, behind an abstract type it gives.
    Hidden,
}

/// What of a `poly`'s type says how its body could tie a knot.
#[derive(Default)]
struct Interface {
    /// The regions its procedures allocate in.
    allocs: Vec<Region>,
    /// Those read by a procedure it takes or gives that says no `spin`.
    reads: Vec<Region>,
    /// The effect variables of such procedures.
    vars: Vec<DVar>,
    /// Whether it has a module type with an abstract type.
    hides: bool,
}

/// The region atom `a` reads or awaits, if not frozen.
fn read_of(a: &Atom) -> Option<Region> {
    match a {
        Atom::Read(r) | Atom::Await(r) if !r.is_frozen() => Some(*r),
        _ => None,
    }
}

impl Checker {
    /// The first procedure in `t`, looking in none that says `spin`, with
    /// an atom of its latent effect that is `bad`, and the atom. A
    /// generative type given an effect counts as a procedure of it; and one
    /// given a region, if its representation reads a region it is given
    /// (not asked, unless `deep`: then any).
    fn reader(&self, t: TyId, bad: &dyn Fn(&Atom) -> bool, deep: bool, seen: &mut TySet) -> Option<(Atom, TyId)> {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return None;
        }
        let of = |e: &Effect| if e.0.contains(&Atom::Spin) { None } else { e.0.iter().find(|a| bad(a)).map(|a| (*a, t)) };
        let mut kids = Vec::new();
        match self.arena.get(t) {
            Ty::Subr { effect, .. } | Ty::Composable { effect, .. } => {
                if effect.0.contains(&Atom::Spin) {
                    return None;
                }
                if let Some(found) = of(effect) {
                    return Some(found);
                }
            }
            Ty::Named { which, args } => {
                if let Some(found) = args.iter().flat_map(|d| self.d_effects(d)).find_map(|e| of(&e)) {
                    return Some(found);
                }
                let given = args.iter().find_map(|d| match d {
                    D::Region(r) if !r.is_frozen() && bad(&Atom::Read(*r)) => Some(Atom::Read(*r)),
                    _ => None,
                });
                if let Some(a) = given
                    && (!deep || self.reads_given(*which))
                {
                    return Some((a, t));
                }
                kids.push(self.generatives[*which as usize].rep);
            }
            Ty::App { args, .. } => {
                if let Some(found) = args.iter().flat_map(|d| self.d_effects(d)).find_map(|e| of(&e)) {
                    return Some(found);
                }
            }
            _ => {}
        }
        self.value_kids(t, &mut kids);
        kids.into_iter().find_map(|k| self.reader(k, bad, deep, seen))
    }

    /// Whether a procedure in generative type `which`'s representation that
    /// says no `spin` reads a region the type is given.
    pub(crate) fn reads_given(&self, which: u32) -> bool {
        let given = |a: &Atom| read_of(a).is_some_and(|r| self.is_generative_param(r));
        self.reader(self.generatives[which as usize].rep, &given, false, &mut Default::default()).is_some()
    }

    /// Whether module type `t` is part of its own values' types.
    pub(crate) fn within_itself(&self, t: TyId) -> bool {
        let (mut todo, mut seen) = (Vec::new(), TySet::default());
        self.value_kids(t, &mut todo);
        while let Some(x) = todo.pop() {
            let x = self.arena.resolve(x);
            if x == t {
                return true;
            }
            if seen.insert(x) {
                if let Ty::Named { which, .. } = self.arena.get(x) {
                    todo.push(self.generatives[*which as usize].rep);
                }
                self.value_kids(x, &mut todo);
            }
        }
        false
    }

    /// The parts of `t` a value of it may have, take or give, onto `out`: a
    /// module's values, not its types.
    fn value_kids(&self, t: TyId, out: &mut Vec<TyId>) {
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Module { vals, .. } => out.extend(vals.iter().map(|(_, x)| *x)),
            _ => self.each_ty_kid(t, |k| out.push(k)),
        }
    }

    /// What of `t` a procedure, or an application, is given; and all of its
    /// parts, `own` saying what the abstract types defined with it are.
    /// Nothing of a procedure that says `spin`: one that may loop by calling
    /// it says so too.
    fn taken_and_kids(&self, t: TyId, own: &[(DVar, TyId)]) -> (Vec<TyId>, Vec<TyId>) {
        let (mut taken, mut kids) = (Vec::new(), Vec::new());
        match self.arena.get(t) {
            Ty::Subr { effect, .. } | Ty::Composable { effect, .. } if effect.0.contains(&Atom::Spin) => return (taken, kids),
            Ty::Subr { params, .. } => taken.extend(params),
            Ty::Composable { arg, .. } => taken.push(*arg),
            Ty::Named { which, args } => {
                kids.push(self.generatives[*which as usize].rep);
                taken.extend(args.iter().flat_map(|d| self.d_types(d)));
            }
            Ty::App { args, .. } => taken.extend(args.iter().flat_map(|d| self.d_types(d))),
            Ty::Var(v) => kids.extend(own.iter().find(|(x, _)| x == v).map(|(_, r)| *r)),
            _ => {}
        }
        self.value_kids(t, &mut kids);
        (taken, kids)
    }

    /// Whether `p`, or a `select` of a module not yet bound, which could be
    /// anything, is part of `t`.
    fn reaches(&self, t: TyId, p: TyId, own: &[(DVar, TyId)], seen: &mut TySet) -> bool {
        let t = self.arena.resolve(t);
        if t == p || matches!(self.arena.get(t), Ty::Select(..)) {
            return true;
        }
        seen.insert(t) && self.taken_and_kids(t, own).1.into_iter().any(|k| self.reaches(k, p, own, seen))
    }

    /// A procedure in `t` that says no `spin` and could be given itself: a
    /// cycle through what it is given ([`Checker::cyclic`]).
    fn given_itself(&self, t: TyId, own: &[(DVar, TyId)], seen: &mut TySet) -> Option<TyId> {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return None;
        }
        let (taken, kids) = self.taken_and_kids(t, own);
        if taken.into_iter().any(|x| self.reaches(x, t, own, &mut Default::default())) {
            return Some(t);
        }
        kids.into_iter().find_map(|k| self.given_itself(k, own, seen))
    }

    /// What `rep`, hidden behind an abstract type, hides, of procedures that
    /// say no `spin`: one that reads (or awaits) what is not frozen, or has
    /// an effect not known here, so that kept where it reads it could reach
    /// itself; or one that could be given itself.
    fn hides_loop(&self, rep: TyId, own: &[(DVar, TyId)]) -> Option<Hides> {
        let bad = |a: &Atom| match a {
            Atom::Var(v) => !self.is_generative_param(Region::Var(*v)),
            Atom::App(_) => true,
            a => read_of(a).is_some_and(|r| !self.is_generative_param(r)),
        };
        self.reader(rep, &bad, true, &mut Default::default())
            .map(|(a, t)| Hides::Reads(a, t))
            .or_else(|| self.given_itself(rep, own, &mut Default::default()).map(Hides::Itself))
    }

    /// Why hiding `rep` as `name` is refused, if it is.
    pub(crate) fn hidden_message(&self, name: Sym, rep: TyId, own: &[(DVar, TyId)]) -> Option<String> {
        let name = self.interner.name(name);
        Some(match self.hides_loop(rep, own)? {
            Hides::Reads(a, p) => {
                let e = self.show_effect(&Effect::atom(a));
                format!("`{name}` would hide a procedure whose effect has `{e}`: kept where it reads, it could reach itself, unseen, so it must say `spin`, and it is a {}", self.show_ty(p))
            }
            Hides::Itself(p) => {
                format!("`{name}` would hide a procedure that could be given itself, unseen: it must say `spin`, and it is a {}", self.show_ty(p))
            }
        })
    }

    /// Whether module descriptions `descs`, one of them hidden as `n`, hide
    /// a loop so.
    pub(crate) fn hides_in(&self, descs: &[(Sym, TyId)], n: Sym) -> bool {
        descs.iter().find(|(m, _)| *m == n).is_some_and(|(_, d)| self.hides_loop(*d, &[]).is_some())
    }

    /// Where a module of type `got` is not one of type `want`, what it
    /// would hide, if that is why: a line for the message.
    pub(crate) fn hidden_delta(&self, got: TyId, want: TyId) -> String {
        let (Ty::Module { descs, .. }, Ty::Module { abs, .. }) = (self.arena.get(self.arena.resolve(got)), self.arena.get(self.arena.resolve(want))) else {
            return String::new();
        };
        let found = abs.iter().find_map(|(n, _)| {
            let (_, d) = descs.iter().find(|(m, _)| m == n)?;
            self.hidden_message(*n, *d, &[])
        });
        found.map(|m| format!("\n  {m}")).unwrap_or_default()
    }

    fn interface(&self, t: TyId, top: bool, out: &mut Interface, seen: &mut TySet) {
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return;
        }
        let mut kids = Vec::new();
        let mut noted = |e: &Effect, top: bool| {
            let told = top || e.0.contains(&Atom::Spin);
            for a in e.0.iter() {
                match a {
                    Atom::Alloc(r) => out.allocs.push(*r),
                    Atom::Var(v) if !told => out.vars.push(*v),
                    Atom::App(n) if !told => out.vars.push(self.arena.effect_apps.parts(*n).0),
                    a if !told => out.reads.extend(read_of(a)),
                    _ => {}
                }
            }
        };
        match self.arena.get(t) {
            Ty::Subr { effect, .. } => noted(effect, top),
            Ty::Composable { effect, .. } => noted(effect, false),
            Ty::Named { which, args } => {
                args.iter().flat_map(|d| self.d_effects(d)).for_each(|e| noted(&e, false));
                let given: Vec<Region> = args.iter().filter_map(|d| if let D::Region(r) = d { Some(*r) } else { None }).collect();
                out.allocs.extend(&given);
                if !given.is_empty() && self.reads_given(*which) {
                    out.reads.extend(given.iter().filter(|r| !r.is_frozen()));
                }
                kids.push(self.generatives[*which as usize].rep);
            }
            Ty::App { args, .. } => args.iter().flat_map(|d| self.d_effects(d)).for_each(|e| noted(&e, false)),
            Ty::Module { abs, .. } => out.hides |= !abs.is_empty(),
            _ => {}
        }
        let below = top && matches!(self.arena.get(t), Ty::Poly { .. });
        self.value_kids(t, &mut kids);
        kids.into_iter().for_each(|k| self.interface(k, below, out, seen));
    }

    /// What `inner`, instantiated by `map`, could tie that its body, checked
    /// with its binders unknown, does not show: the binder and how.
    fn hidden_knot(&self, inner: TyId, map: &HashMap<DVar, D>) -> Option<(DVar, Knot)> {
        let mut i = Interface::default();
        self.interface(inner, true, &mut i, &mut Default::default());
        let kept: Vec<Region> = i.reads.iter().copied().filter(|x| i.allocs.contains(x)).collect();
        if !i.hides && kept.is_empty() {
            return None;
        }
        // Each binder in the order they were made, as the FX-26 checker's.
        let mut given: Vec<(DVar, &D)> = map.iter().map(|(v, d)| (*v, d)).collect();
        given.sort_by_key(|(v, _)| v.0);
        let of = |v: &DVar, d: &D, bad: &dyn Fn(&Atom) -> bool| {
            self.d_types(d).into_iter().any(|t| self.reader(t, bad, true, &mut Default::default()).is_some())
                || i.vars.contains(v) && self.d_effects(d).iter().any(|e| !e.0.contains(&Atom::Spin) && e.0.iter().any(bad))
        };
        if i.hides {
            for (v, d) in &given {
                let any = |a: &Atom| read_of(a).is_some();
                if of(v, d, &any) || self.d_types(d).into_iter().any(|t| self.hides_loop(t, &[]).is_some()) {
                    return Some((*v, Knot::Hidden));
                }
            }
        }
        let to = |r: Region| match r {
            Region::Var(v) => match map.get(&v) {
                Some(D::Region(s)) => *s,
                _ => r,
            },
            r => r,
        };
        for x in kept {
            let r = to(x);
            if r.is_frozen() {
                continue;
            }
            for (v, d) in &given {
                // A description function's own parameters: given anything.
                let own: Vec<DVar> = self.fun_params(d);
                let bad = |a: &Atom| match a {
                    Atom::Var(e) => own.contains(e),
                    a => read_of(a).is_some_and(|s| s == r || matches!(s, Region::Var(p) if own.contains(&p))),
                };
                if of(v, d, &bad) {
                    return Some((*v, Knot::At(r)));
                }
            }
            let named = |x: Region| given.iter().map(|(v, _)| *v).find(|v| x == Region::Var(*v));
            if let Some(y) = i.reads.iter().find(|y| **y != x && to(**y) == r)
                && let Some(v) = named(x).or_else(|| named(*y))
            {
                return Some((v, Knot::Same(r)));
            }
        }
        None
    }

    /// The parameters of a description function, and of any it gives.
    fn fun_params(&self, d: &D) -> Vec<DVar> {
        match d {
            D::Fun(f) => match self.arena.get(self.arena.resolve(*f)) {
                Ty::Lam { params, body } => params.iter().map(|(v, _)| *v).chain(self.fun_params(body)).collect(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// An error where `inner`, instantiated by `map`, could tie a knot its
    /// body does not show.
    pub(crate) fn no_hidden_knot(&self, inner: TyId, map: &HashMap<DVar, D>, span: fixpt_read::Span) -> R<()> {
        let Some((v, why)) = self.hidden_knot(inner, map) else { return Ok(()) };
        let v = self.interner.name(self.arena.dvar_name(v));
        Err(FxError::at(
            span,
            match why {
                Knot::At(r) => {
                    let r = self.show_region(r);
                    format!("a procedure in what `{v}` is given here reads `{r}`, where this may keep it, so it could reach itself, unseen: it must say `spin`")
                }
                Knot::Same(r) => {
                    let r = self.show_region(r);
                    format!("`{v}` is `{r}` here, and so is another region: this may keep in it a procedure that reads it, which could reach itself, unseen, so it must say `spin`")
                }
                Knot::Hidden => format!("a procedure in what `{v}` is given here may loop, which a type this hides would not show: it must say `spin`"),
            },
        ))
    }
}
