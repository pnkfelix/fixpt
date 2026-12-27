//! Programs: the top level, above the kernel.
//!
//! The kernel is expressions. A program is a sequence of top-level forms, each
//! of which may add to the environment the rest of the program sees:
//!
//! * `(define name type expression)` — `name` is a `type`. When the
//!   expression is a lambda, `name` is in scope in it, so the procedure may
//!   call itself (a one-binding `define-rec`); otherwise it is not.
//! * `(define name expression)` — the type is the expression's own; not
//!   recursive (a top-level `let`).
//! * `(define-rec (name type lambda) …)` — procedures that may call each
//!   other, each name in scope in every lambda (a top-level `letrec`). They
//!   are lambdas, so nothing runs before every one of them exists.
//! * `(define-type name type)` — a type abbreviation, which may mention itself
//!   (a top-level one-binding `dletrec`). Without it, a recursive type such as
//!   a continuation that is its own argument has to be written out in full at
//!   every use.
//! * `(define-effect name effect)` — an effect abbreviation, for the effect
//!   a group of procedures share.
//! * anything else is an expression, checked in the environment so far.

use crate::ast::{Effect, Region, TyId};
use crate::check::{Checked, Checker};
use crate::error::{FxError, R};
use crate::heap_syn::{Form, Syn, V};
use fixpt_read::{FileId, Span, Sym};
use std::rc::Rc;

/// What one top-level form did.
#[derive(Clone, Debug)]
pub enum Top {
    /// `(define name …)`: `name` is bound to a value of this type, and
    /// computing it has this effect.
    /// `typed` when the type was written; `recursive` when the name is in
    /// scope in its expression, which is then a lambda.
    /// `inferred` when it is a `define*`, whose type's globals were found.
    /// `assigns` when it assigns the global the name has, a redefinition
    /// every use can take (`Checker::top_defining`); else it makes a new
    /// global.
    Define { name: Sym, ty: TyId, effect: Effect, exp: crate::ast::ExpId, typed: bool, inferred: bool, recursive: bool, assigns: bool },
    /// `(define-rec (name type lambda) …)`: each name bound to its lambda;
    /// `assigns` as for `Define`, for all of them.
    DefineRec { bindings: Vec<(Sym, TyId, crate::ast::ExpId)>, assigns: bool },
    /// `(define-type name …)`.
    DefineType { name: Sym, ty: TyId },
    /// `(define-type (name (param kind) …) …)`: a parametric abbreviation.
    DefineTypeFamily { name: Sym },
    /// `(define-generative name rep)`: a new type.
    /// Its conversions too, as its form names them (`generative_parts`).
    DefineGenerative { name: Sym, seal: Sym, unseal: Sym },
    /// `(define-effect name …)`: an abbreviation for an effect.
    DefineEffect { name: Sym, effect: Effect },
    /// `(define-convention name clause …)`: a name for the native
    /// convention, whose declaration the clauses are (`TODO.md` §97).
    DefineConvention { name: Sym },
    /// An expression.
    Exp(Checked),
}

/// A definition checked, as a redefinition finds it: the names it defines,
/// its form, and the globals it uses (its expressions' free variables).
#[derive(Clone, Debug)]
pub struct Definition {
    pub names: Vec<Sym>,
    pub form: Form,
    pub uses: Vec<Sym>,
}

/// The definitions checked so far, oldest first, each the latest of its
/// names, and the names they define: so that recording one looks for an
/// older definition of its names in the set, not along every definition
/// (TODO §303). A name is defined by one definition at most, so a
/// definition gone takes its names out of the set.
#[derive(Clone, Default)]
pub(crate) struct Defs {
    list: Vec<Definition>,
    names: fixpt_hash::HashSet<Sym>,
}

impl Defs {
    pub(crate) fn iter(&self) -> std::slice::Iter<'_, Definition> {
        self.list.iter()
    }

    pub(crate) fn len(&self) -> usize {
        self.list.len()
    }

    /// The first `n` alone kept, the names of the rest out of the set.
    pub(crate) fn truncate(&mut self, n: usize) {
        if n < self.list.len() {
            for d in self.list.drain(n..) {
                for x in &d.names {
                    self.names.remove(x);
                }
            }
        }
    }

    /// The definition of `name`, if any, its form and uses made `form`
    /// and `uses`, its names as they were.
    pub(crate) fn remade(&mut self, name: Sym, form: Form, uses: Vec<Sym>) {
        if let Some(d) = self.list.iter_mut().rev().find(|d| d.names.contains(&name)) {
            d.form = form;
            d.uses = uses;
        }
    }

    /// `d` recorded as the definition of its names now, any older one of
    /// them gone.
    fn record(&mut self, d: Definition) {
        if d.names.iter().any(|n| self.names.contains(n)) {
            let names = &mut self.names;
            self.list.retain(|o| {
                let gone = o.names.iter().any(|n| d.names.contains(n));
                if gone {
                    for x in &o.names {
                        names.remove(x);
                    }
                }
                !gone
            });
        }
        self.names.extend(d.names.iter().copied());
        self.list.push(d);
    }
}

/// A form checked at the top level, and what it makes run
/// (`Checker::top_defining`).
#[derive(Clone, Debug)]
pub struct Defining {
    /// What runs, in order: the form's own definition (or anything else it
    /// is), then, if it redefined a name with a type not every use of it can
    /// take, each earlier definition that uses the name and still checks,
    /// defined again. With each, whether it assigns the globals its names
    /// have (a redefinition every use can take) rather than making new ones.
    pub run: Vec<(Top, Form)>,
    /// What runs before all that: the hidden globals of the files the form
    /// loads for the first time (`parse_load`), each defined.
    pub hoisted: Vec<(Top, Form)>,
    /// The earlier definitions that no longer check, and why: broken, a use
    /// of one an error, until they are defined again.
    pub broken: Vec<(Vec<Sym>, String)>,
}

/// What [`Checker::keep`] saves.
struct Kept {
    env: usize,
    dscope: usize,
    shared: (fixpt_hash::HashMap<String, Sym>, fixpt_hash::HashSet<Sym>),
    defs: Option<(Defs, Vec<(Vec<Sym>, Vec<Sym>)>)>,
    defs_len: (usize, usize),
    hoisted: usize,
    files_read: u32,
    mark: crate::ast::ArenaMark,
    lens: [usize; 26],
    scoped: (u32, usize, usize, usize, usize),
    hidden: Option<((usize, usize), (usize, usize))>,
}

/// Every field of the checker, placed: so that a field added does not
/// compile until it is said whether a check thrown away or refused must
/// put it back (`Checker::keep`), for a check that changes it and leaves
/// it changed is seen by the next (`docs/research/speculation.md`).
#[allow(dead_code)]
fn every_field_placed(c: &Checker) {
    let Checker {
        // Put back by `keep` and `put_back`.
        env: _, dscope: _, lifetimes: _, freezing: _, recursive: _, closed_named: _, expanding: _, knots: _, spin_why: _,
        // Each read only for an error inside its span: one a check thrown
        // away left is what the same text did. Cleared by `scratch`.
        waits_spun: _,
        generatives: _, keyed: _, shown_quotes: _, told_materialize: _, transparent: _, inside: _, conversions: _, lemmas: _, pending_lemma: _, certified: _,
        certified_nats: _, certified_lengths: _, narrowed: _, path_narrowed: _, closure_depth: _, pending_unions: _,
        checked_call: _, skolems: _, to_end_sizes: _, module_vars: _, module_anchors: _, module_paths: _, anchored_vars: _, path_steps: _, path_members: _, abstract_funs: _, effect_selects: _,
        with_effect_fallback: _, subst_keep: _, select_map: _, param_map: _, member_map: _, size_facts: _, operator_at: _,
        hidden: _, form_began: _, opened: _, shared_loads: _, shared_files: _, reading_deps: _, loading: _, include_scope: _, run_items: _, with_depth: _, shared_globals: _, staged: _, hoisted: _,
        loaded: _, in_built_in: _, load_sites: _, files_read: _, load_defs: _, macro_files: _, ahead: _, ahead_filled: _, relied: _, hazard_modules: _,
        hazard_items: _, broken: _, defs: _, outdated: _, poly_chain: _, inst_for: _,
        // The macros defined, as the forms are read, before any is checked
        // (`expand_forms`): a form tried and thrown away has defined none.
        // With them, the heap their syntax is in (`Withs::world`): what a
        // check thrown away made there is garbage.
        macros: _,
        // Put back by `truncate_env`, with the environment.
        known: _, global_slots: _, fixed_slots: _,
        // The arena, reset by `scratch` (a refused check's ids are left
        // unused); the interner, by `scratch`'s caller; the facts, forgotten
        // by `scratch`; and what remembers them, cleared there.
        arena: _, interner: _, facts: _, regions_memo: _, fv_memo: _, fun_apps: _, regions_open: _, arrow_star_tys: _,
        // Printing's, set and cleared around each print.
        print_names: _, print_expanded: _, print_cycles: _, print_for_fasl: _, fasl_selects: _, print_abs: _, fasl_selects_key: _, fasl_digests: _, print_canon: _, print_shallow: _, print_subrs: _, print_params: _, print_tys: _, print_aliases: _, print_selects: _, print_self: _, show_marks: _,
        // Set around a single unification or check, and put back there.
        unify_exact: _, unify_upper: _, arrow_star: _, holes: _, hole_hint: _, dead_arms: _, splits_left: _, pinned: _,
        // The regions a form makes up, named by it and counted from one
        // as it begins (`top_here`), put back as it ends.
        fresh_regions: _, fresh_scope: _,
        // Each entry written by `note_termination` before any read of it,
        // and read only for a binding `recursive` holds: one left behind
        // by a check thrown away is never consulted.
        member_spins: _,
        // The standard environment, and the session's settings: no check
        // changes them.
        base: _, void: _, int: _, bool_: _, string: _, unit: _, char_: _, f64_: _, symbol: _, conv_default: _,
        standard_len: _, standard_dscope: _, base_dir: _, masking: _, defer_reruns: _, syscalls: _,
        globals_effects: _, record_operands: _, record_types: _, fasls: _, suspicious_fasl: _,
        // Said by the driver, which takes them.
        fasl_notes: _,
    } = c;
}

/// The effect `->*` finds for `name`, from its body's `latent`: with `spin`
/// if it reads `name` itself, or any global, as a procedure that may reach
/// itself through a global must say (`no_reaching_itself`).
fn arrow_star_spins(name: Sym, latent: Effect) -> Effect {
    use crate::ast::Atom;
    match latent.contains(Atom::Read(Region::Global(name))) || latent.contains(Atom::Read(Region::Globals)) {
        true => latent.union(&Effect::atom(Atom::Spin)),
        false => latent,
    }
}

fn set_assigns(top: &mut Top, to: bool) {
    if let Top::Define { assigns, .. } | Top::DefineRec { assigns, .. } = top {
        *assigns = to;
    }
}

impl Checker {
    /// `form`, checked as the next top-level form, under redefinition
    /// (`docs/fx26.md`, "Redefinition"), for files and the REPL alike:
    /// a global's uses always refer to what it is now. A definition of a
    /// name already a global, at a type every use can take (each a subtype
    /// of the old), assigns the global. At any other type it makes a new
    /// global, and every earlier definition that uses the name (and every
    /// one that uses those) is checked again, in order: each that checks is
    /// defined again, by the same rule; each that does not is broken. To
    /// keep a value as it was, bind it: `(define d (let ((g g)) …))`.
    ///
    /// A form refused leaves nothing behind: not the files it loaded for
    /// the first time, which another try would take as loaded, with their
    /// hidden globals never made (`put_back`).
    pub(crate) fn top_defining_syn(&mut self, form: &Syn) -> R<Defining> {
        // Its phase (`TODO.md` §252).
        let _phase = fixpt_memmgmt::phases::enter("rust-front");
        let kept = self.keep(false);
        let r = match self.include_forms_syn(form) {
            Ok(Some(forms)) => self.top_defining_each(&forms),
            Ok(None) => self.top_defining_kept(form),
            Err(e) => Err(e),
        };
        if r.is_err() {
            self.put_back(kept);
        }
        r
    }

    /// `top_defining` of each of `forms`, in order, as one.
    fn top_defining_each(&mut self, forms: &[Syn]) -> R<Defining> {
        let mut all = Defining { run: Vec::new(), hoisted: Vec::new(), broken: Vec::new() };
        for f in forms {
            let d = self.top_defining_kept(f)?;
            all.run.extend(d.run);
            all.hoisted.extend(d.hoisted);
            all.broken.extend(d.broken);
        }
        Ok(all)
    }

    /// A top-level `(include m)`, `m` a module bound here: what `m` gives,
    /// defined here by name, as `(import m x … (type t …) (effect e …))` of
    /// every name its type has would (the user's, 2026-10-27, Heist's
    /// problem F). The module's names are known only from its type, so it is
    /// made an `import` here, where that is known: for a program run, the
    /// forms it is made are what the front end written in FX-26 is given
    /// (`Fx26Session::run`). `None` if `form` is no `include`.
    pub(crate) fn include_forms_syn(&mut self, form: &Syn) -> R<Option<Vec<Syn>>> {
        let Some((name, vals, types, effects)) = self.include_names(form)? else { return Ok(None) };
        let span = form.span();
        let sym = |c: &Self, s: Sym| Syn::symbol(span, s, &c.interner);
        let word = |c: &mut Self, w: &str| Syn::named(span, w, &mut c.interner);
        let mut import = vec![word(self, "import"), sym(self, name)];
        import.extend(vals.into_iter().map(|v| sym(self, v)));
        for (group, names) in [("type", types), ("effect", effects)] {
            if !names.is_empty() {
                let mut g = vec![word(self, group)];
                g.extend(names.into_iter().map(|n| sym(self, n)));
                import.push(Syn::lst(span, g));
            }
        }
        let mut out = Vec::new();
        self.expand_import(&Syn::lst(span, import), &mut out)?;
        Ok(Some(out))
    }

    /// A top-level `(include m)`'s module, and the names of what it gives:
    /// its values, types and effects, none hidden; those of `(include m
    /// (only n …))` among the `n`s, of `(include m (except n …))` not
    /// (what `(import-with-syntax m (only n …))` gives of `m`'s module), each
    /// `n` a name it gives. `None` if `form` is no `include`.
    #[allow(clippy::type_complexity)]
    pub fn include_names(&mut self, form: &Syn) -> R<Option<(Sym, Vec<Sym>, Vec<Sym>, Vec<Sym>)>> {
        let listed = form.list();
        let Some(items) = listed.as_deref() else { return Ok(None) };
        if !items.first().and_then(|h| h.sym()).is_some_and(|h| self.interner.name(h) == "include") {
            return Ok(None);
        }
        let usage = "a top-level `include` names a module bound here: `(include m)`, or `(include m (only name …))` or `(except name …)`";
        let (m, filter) = match items {
            [_, m] => (m, None),
            [_, m, f] => (m, Some(self.name_filter(f, usage)?)),
            _ => return Err(FxError::at(form.span(), usage)),
        };
        let Some(name) = m.sym() else { return Err(FxError::at(m.span(), usage)) };
        let Some(t) = self.lookup(name) else {
            return Err(FxError::at(m.span(), format!("unbound variable `{}`", self.interner.name(name))));
        };
        let crate::ast::Ty::Module { abs, descs, vals } = self.arena.get(self.arena.resolve(t)).clone() else {
            return Err(FxError::at(m.span(), format!("`include` includes a module, and `{}` is a {}", self.interner.name(name), self.show_ty(t))));
        };
        let shown = |c: &Self, n: &Sym| !c.interner.name(*n).starts_with(['%', fixpt_read::INTERNAL]);
        let mut types: Vec<Sym> = abs.iter().map(|(n, _)| *n).filter(|n| shown(self, n)).collect();
        let mut effects = Vec::new();
        for (n, d) in &descs {
            if !shown(self, n) {
                continue;
            }
            if self.desc_effect(*d).is_some() { effects.push(*n) } else { types.push(*n) }
        }
        let mut vals: Vec<Sym> = vals.iter().map(|(n, _)| *n).filter(|n| shown(self, n)).collect();
        if let Some((only, names)) = filter {
            for (n, at) in &names {
                if ![&vals, &types, &effects].iter().any(|g| g.contains(n)) {
                    return Err(FxError::at(*at, format!("`{}` is nothing `{}` gives", self.interner.name(*n), self.interner.name(name))));
                }
            }
            for g in [&mut vals, &mut types, &mut effects] {
                g.retain(|n| names.iter().any(|(m, _)| m == n) == only);
            }
        }
        Ok(Some((name, vals, types, effects)))
    }

    /// `(only name …)`, true, or `(except name …)`, false, and the names,
    /// each with its place: which of what a module gives a top-level
    /// `include` or `import-with-syntax` takes.
    #[allow(clippy::type_complexity)]
    fn name_filter(&self, f: &Syn, usage: &str) -> R<(bool, Vec<(Sym, Span)>)> {
        let listed = f.list();
        let items = listed.as_deref().unwrap_or_default();
        let only = match items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h)) {
            Some("only") => true,
            Some("except") => false,
            _ => return Err(FxError::at(f.span(), usage)),
        };
        let names = items[1..].iter().map(|n| n.sym().map(|s| (s, n.span())).ok_or_else(|| FxError::at(n.span(), usage))).collect::<R<_>>()?;
        Ok((only, names))
    }

    fn top_defining_kept(&mut self, form: &Syn) -> R<Defining> {
        let names = self.defined_names_syn(form);
        // A macro's name defined, however (an `import`'s or `include`'s
        // definitions are made after expansion): refused, as a `define` of
        // one is as it is expanded. A macro of a name defined before it, in
        // a program expanded before it is checked: refused where it is (as
        // in the REPL, where it is defined after this is checked).
        for n in &names {
            match self.macros.defined_before(*n, form.span()) {
                Some(Ok(())) => return Err(FxError::at(form.span(), format!("`{}` is a macro's name, which is not defined again", self.interner.name(*n)))),
                Some(Err(at)) => return Err(Self::macro_over_global(&self.interner, *n, at)),
                None => {}
            }
        }
        let olds: Vec<(Sym, TyId)> = names.iter().filter_map(|n| Some((*n, self.global_type(*n)?))).collect();
        let users = if olds.is_empty() || self.defer_reruns { Vec::new() } else { self.users_of(&names) };
        let direct = if olds.is_empty() || !self.defer_reruns { Vec::new() } else { self.direct_users_of(&names) };
        let before = std::mem::take(&mut self.hoisted);
        let top = self.top_syn(form);
        // The hidden globals of the files it loads first, for the first time
        // (`parse_load`).
        let hoisted = std::mem::replace(&mut self.hoisted, before);
        let mut top = top?;
        let assigns = !olds.is_empty() && self.fits_old(&top, &olds);
        set_assigns(&mut top, assigns);
        // One copy of the form, for both what runs and the definition kept.
        let form = Form::new(*form);
        self.record(&form, &top);
        let mut done = Defining { run: vec![(top, form)], hoisted, broken: Vec::new() };
        if olds.is_empty() || assigns {
            return Ok(done);
        }
        if self.defer_reruns {
            for d in direct {
                self.note_outdated(d.names, &names);
            }
            return Ok(done);
        }
        let shown = |c: &Checker, ns: &[Sym]| ns.iter().map(|n| format!("`{}`", c.interner.name(*n))).collect::<Vec<_>>().join(", ");
        for u in users {
            let olds: Vec<(Sym, TyId)> = u.names.iter().filter_map(|n| Some((*n, self.global_type(*n)?))).collect();
            let checked = self.top_syn(&u.form.get());
            match checked {
                Ok(mut top) => {
                    let assigns = self.fits_old(&top, &olds);
                    set_assigns(&mut top, assigns);
                    self.record(&u.form, &top);
                    done.run.push((top, u.form));
                }
                Err(e) => {
                    let why = format!("since {} was redefined ({})", shown(self, &names), e.message);
                    for n in &u.names {
                        self.break_global(*n, why.clone());
                    }
                    done.broken.push((u.names, e.message.into()));
                }
            }
        }
        Ok(done)
    }

    /// Every top-level form `form` runs under redefinition, in order
    /// (`top_defining`): itself, and the definitions it runs again.
    pub(crate) fn top_all_syn(&mut self, form: &Syn) -> R<Vec<Top>> {
        let done = self.top_defining_syn(form)?;
        Ok(done.hoisted.into_iter().chain(done.run).map(|(t, _)| t).collect())
    }

    /// What `top_defining` would do with `form`, with nothing changed: for
    /// a driver to decide whether a redefinition that would break
    /// definitions goes ahead.
    pub(crate) fn try_defining_syn(&mut self, form: &Syn) -> R<Defining> {
        let (mark, broken, defs, outdated) = (self.mark(), self.broken.clone(), self.defs.clone(), self.outdated.clone());
        let shared = (self.shared_loads.clone(), self.shared_globals.clone());
        let r = self.top_defining_syn(form);
        self.rollback(mark);
        (self.broken, self.defs, self.outdated) = (broken, defs, outdated);
        (self.shared_loads, self.shared_globals) = shared;
        r
    }

    /// Defining a global writes it: a procedure stored in global `f` whose
    /// calls read `f` may reach itself through the global, which the
    /// checker's termination reasoning, trusting every procedure of a type
    /// without `spin` to end, has not seen. So it must say `spin`, as a
    /// procedure kept in a ref must (`no_knot`), however it reads `f`: by
    /// calling itself, or something that calls it, or a procedure kept as
    /// it was, `(let ((h h)) …)`. One that stays `pure` binds itself with a
    /// local `letrec`. A `define-rec`'s members read each other so. Reading
    /// `@globals` reads `f` too, at its first definition as at any other
    /// (the user's, 2026-10-31: an exemption for a first definition held
    /// only while every write that could tie a knot to it was checked, and
    /// one was not, `kept_reading`'s).
    /// Each global `top` defines that a procedure found transmissible reads
    /// (`relied`), holding what may cross into a process; else an error at
    /// the definition. So a check that read a global not yet defined (a
    /// knot of cells, `run/icells.fx`) is finished where it is, and one
    /// defined is held to it if defined again (the user's, 2026-12-02:
    /// "Deferring the static check to the end of the definitions that form
    /// the cycle"; `k-relied-defined`).
    fn relied_defined(&self, top: &Top, span: fixpt_read::Span) -> R<()> {
        let group: Vec<(Sym, TyId)> = match top {
            Top::Define { name, ty, .. } => vec![(*name, *ty)],
            Top::DefineRec { bindings, .. } => bindings.iter().map(|(n, t, _)| (*n, *t)).collect(),
            _ => return Ok(()),
        };
        for (n, t) in group {
            if self.relied.borrow().contains(&n) && let Some(why) = self.untransmissible(t) {
                let n = self.interner.name(n);
                return Err(FxError::at(span, format!("`{n}` is read by a procedure that may cross into a process, so it must hold what may cross, and a {} is not: {why}", self.show_ty(t))));
            }
        }
        Ok(())
    }

    fn no_reaching_itself(&self, top: &Top, span: fixpt_read::Span) -> R<()> {
        let group: Vec<(Sym, TyId)> = match top {
            Top::Define { name, ty, .. } => vec![(*name, *ty)],
            Top::DefineRec { bindings, .. } => bindings.iter().map(|(n, t, _)| (*n, *t)).collect(),
            _ => return Ok(()),
        };
        for (n, t) in &group {
            if self.spins(*t) {
                continue;
            }
            let reads = self.latent_globals(*t);
            let name = self.interner.name(*n);
            if let Some((m, _)) = group.iter().find(|(m, _)| reads.contains(&Region::Global(*m))) {
                let m = self.interner.name(*m);
                return Err(FxError::at(
                    span,
                    format!("calling `{name}` reads `{m}`, so `{name}` may reach itself through a global: its type must say `spin` (or, to call itself directly, it binds itself with a local `letrec`)"),
                ));
            }
            if reads.contains(&Region::Globals) {
                return Err(FxError::at(
                    span,
                    format!("calling `{name}` may read any global, `{name}` too, so `{name}` may reach itself through a global: its type must say `spin`"),
                ));
            }
        }
        // What a global holds, not being a procedure: a procedure kept in
        // it (a product's field, say) that reads it, or any global, is a
        // knot tied by defining the global again to hold one that calls
        // through it, which no read shows, as a procedure kept in a ref
        // that reads the ref's region is (`no_knot`).
        let names: Vec<Sym> = group.iter().map(|(n, _)| *n).collect();
        for (n, t) in &group {
            if !self.is_procedure(*t) {
                if let Some((p, read)) = self.kept_reading(*t, &names, &mut Default::default()) {
                    let name = self.interner.name(*n);
                    return Err(FxError::at(
                        span,
                        format!("`{name}` keeps a procedure that reads `{read}`, so it could reach itself through a global: it must say `spin`, and it is a {}", self.show_ty(p)),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Whether `t` is a procedure, under any `poly`: what `no_reaching_itself`
    /// checks itself, not what it keeps.
    fn is_procedure(&self, t: TyId) -> bool {
        let mut t = self.arena.resolve(t);
        while let crate::ast::Ty::Poly { body, .. } = self.arena.get(t) {
            t = self.arena.resolve(*body);
        }
        self.arena.get(t).as_subr().is_some() || matches!(self.arena.get(t), crate::ast::Ty::AllOf(_))
    }

    /// A procedure a value of type `t` keeps, kept in a global (a product's
    /// field, a list's element, a module's value, what a ref holds, …),
    /// whose calls read one of `names`, or `@globals`, and that
    /// does not say `spin`: its type and what it reads. Not what a procedure
    /// takes or gives, which is kept nowhere yet.
    fn kept_reading(&self, t: TyId, names: &[Sym], seen: &mut crate::ast::TySet) -> Option<(TyId, String)> {
        use crate::ast::{Atom, Ty};
        let t = self.arena.resolve(t);
        if !seen.insert(t) {
            return None;
        }
        let each = |ts: Vec<TyId>, seen: &mut crate::ast::TySet| ts.into_iter().find_map(|x| self.kept_reading(x, names, seen));
        match self.arena.get(t).clone() {
            Ty::Subr { effect, .. } => {
                if effect.contains(Atom::Spin) {
                    return None;
                }
                // The first of `names` it reads, as `k-kept-read` finds it.
                let read = names.iter().find(|g| effect.contains(Atom::Read(Region::Global(**g)))).map(|g| self.interner.name(*g).to_string());
                read.or_else(|| effect.contains(Atom::Read(Region::Globals)).then(|| "@globals".to_string())).map(|r| (t, r))
            }
            Ty::Poly { body, .. } => each(vec![body], seen),
            Ty::Ref(a, _) | Ty::Array(a, _, _) | Ty::ICell(a, _) | Ty::MarkKey(a, _) | Ty::NList { elem: a, .. } => each(vec![a], seen),
            Ty::Pair(a, b, _, _) => each(vec![a, b], seen),
            Ty::Bloblet { fields, .. } => each(fields, seen),
            Ty::Product(ps, _) | Ty::Sum(ps, _) => each(ps.iter().map(|(_, x)| *x).collect(), seen),
            Ty::Union(ms) | Ty::AllOf(ms) => each(ms, seen),
            Ty::Module { vals, .. } => each(vals.iter().map(|(_, x)| *x).collect(), seen),
            Ty::Named { which, args } => {
                let rep = self.generatives[which as usize].rep;
                each(std::iter::once(rep).chain(args.iter().flat_map(|d| self.d_types(d))).collect(), seen)
            }
            Ty::App { args, .. } => each(args.iter().flat_map(|d| self.d_types(d)).collect(), seen),
            _ => None,
        }
    }

    /// The globals calling a value of type `t` reads: its latent effect's,
    /// under any `poly`; none, if it is not a procedure.
    fn latent_globals(&self, t: TyId) -> Vec<Region> {
        let mut t = self.arena.resolve(t);
        while let crate::ast::Ty::Poly { body, .. } = self.arena.get(t) {
            t = self.arena.resolve(*body);
        }
        // An `allof`'s: those of its members that do not say `spin`.
        if let crate::ast::Ty::AllOf(ms) = self.arena.get(t) {
            return ms.iter().filter(|m| !self.spins(**m)).flat_map(|m| self.latent_globals(*m)).collect();
        }
        self.arena.get(t).as_subr().map_or(Vec::new(), |(e, _, _)| e.0.iter().filter_map(|a| a.region().filter(|r| r.is_globals())).collect())
    }

    /// Whether `t` is a procedure whose calls may not end: `spin` in its
    /// latent effect, under any `poly`.
    fn spins(&self, t: TyId) -> bool {
        let mut t = self.arena.resolve(t);
        while let crate::ast::Ty::Poly { body, .. } = self.arena.get(t) {
            t = self.arena.resolve(*body);
        }
        if let crate::ast::Ty::AllOf(ms) = self.arena.get(t) {
            return ms.iter().all(|m| self.spins(*m));
        }
        self.arena.get(t).as_subr().is_some_and(|(e, _, _)| e.0.contains(&crate::ast::Atom::Spin))
    }

    /// Whether every name `top` defines has a type the old one's uses can
    /// take.
    fn fits_old(&mut self, top: &Top, olds: &[(Sym, TyId)]) -> bool {
        let news: Vec<(Sym, TyId)> = match top {
            Top::Define { name, ty, .. } => vec![(*name, *ty)],
            Top::DefineRec { bindings, .. } => bindings.iter().map(|(n, t, _)| (*n, *t)).collect(),
            _ => return false,
        };
        // A global whose module has abstract types names them for its
        // binding, and its uses read them so (`m..t`, `m.a..t`): another
        // module's are other types, however its type is written, so it is
        // a new global, and what used the old is checked again.
        olds.iter().all(|(n, t)| !self.binds_abstract(*t) && news.iter().any(|(m, u)| m == n && self.subtype(*u, *t)))
    }

    /// Each name top-level `form` defines, a value's (`defined_names_syn`)
    /// or a description's (`define-type`, `define-generative`,
    /// `define-effect`, `define-convention`, `define-datatype`), one that may
    /// be bound: no `#%` name (`Checker::bindable`; `TODO.md` §218).
    fn top_names_bindable(&self, form: &Syn) -> R<()> {
        for n in self.defined_names_syn(form) {
            self.bindable(n, form.span())?;
        }
        let listed = form.list();
        let Some(items) = listed.as_deref() else { return Ok(()) };
        let head = items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h));
        if let Some("define-type" | "define-generative" | "define-effect" | "define-convention" | "define-datatype") = head.map(|n| crate::macros::kernel_path(n).unwrap_or(n))
            && let Some(named) = items.get(1)
        {
            let name = named.sym().or_else(|| named.list().as_deref()?.first()?.sym());
            if let Some(n) = name {
                self.bindable(n, named.span())?;
            }
        }
        Ok(())
    }

    /// The names a form defines: `(define name …)`'s, and each of
    /// `(define-rec (name type lambda) …)`'s.
    pub(crate) fn defined_names_syn(&self, form: &Syn) -> Vec<Sym> {
        let listed = form.list();
        let Some(items) = listed.as_deref() else { return Vec::new() };
        // `#%fx::define`'s too, the kernel's form (`TODO.md` §341, 2).
        let head = items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h));
        match head.map(|n| crate::macros::kernel_path(n).unwrap_or(n)) {
            Some("define" | "define*" | "define-syscall" | "define-optional-syscall") => {
                items.get(1).and_then(|n| n.sym()).into_iter().collect()
            }
            Some("define-rec") => items[1..].iter().filter_map(|b| b.list().as_deref()?.first()?.sym()).collect(),
            _ => Vec::new(),
        }
    }

    /// The definitions that use `names`, and those that use them, and so
    /// on, oldest first.
    fn users_of(&self, names: &[Sym]) -> Vec<Definition> {
        let mut used: Vec<Sym> = names.to_vec();
        let mut out = Vec::new();
        for d in self.defs.iter() {
            if d.names.iter().any(|n| names.contains(n)) {
                continue;
            }
            if d.uses.iter().any(|u| used.contains(u)) {
                used.extend(d.names.iter().copied());
                out.push(d.clone());
            }
        }
        out
    }

    /// The definitions that use `names` themselves, oldest first: what a
    /// redefinition of them leaves out of date, when re-runs wait
    /// (`defer_reruns`). Those that use these see them as they are.
    fn direct_users_of(&self, names: &[Sym]) -> Vec<Definition> {
        self.defs.iter().filter(|d| !d.names.iter().any(|n| names.contains(n)) && d.uses.iter().any(|u| names.contains(u))).cloned().collect()
    }

    /// The definition of `names` out of date, since `redefined`, which it
    /// uses, were defined again at new globals.
    fn note_outdated(&mut self, names: Vec<Sym>, redefined: &[Sym]) {
        match self.outdated.iter_mut().find(|(ns, _)| *ns == names) {
            Some((_, since)) => since.extend(redefined.iter().filter(|r| !since.contains(r)).collect::<Vec<_>>()),
            None => self.outdated.push((names, redefined.to_vec())),
        }
    }

    /// The definitions out of date (`defer_reruns`), oldest first: each
    /// one's names, the names it uses that were defined again since, and
    /// its form, to run again.
    pub fn outdated(&self) -> Vec<(Vec<Sym>, Vec<Sym>, Form)> {
        self.defs
            .iter()
            .filter_map(|d| {
                let (_, since) = self.outdated.iter().find(|(ns, _)| *ns == d.names)?;
                Some((d.names.clone(), since.clone(), d.form.clone()))
            })
            .collect()
    }

    /// `form`, checked as `top`, recorded as the definition of its names now.
    fn record(&mut self, form: &Form, top: &Top) {
        let (names, exps): (Vec<Sym>, Vec<crate::ast::ExpId>) = match top {
            Top::Define { name, exp, .. } => (vec![*name], vec![*exp]),
            Top::DefineRec { bindings, .. } => bindings.iter().map(|(n, _, e)| (*n, *e)).unzip(),
            _ => return,
        };
        // Defined again, so up to date.
        self.outdated.retain(|(ns, _)| !ns.iter().any(|n| names.contains(n)));
        let mut uses = Vec::new();
        for e in exps {
            self.free_into(e, &mut Vec::new(), &mut uses);
        }
        uses.retain(|u| !names.contains(u));
        self.defs.record(Definition { names, form: form.clone(), uses });
    }

    /// Read `text` in FX-26's lexical syntax (`SyntaxProfile::FX26`),
    /// recording spans against `file`.
    pub(crate) fn read_in_syn(&mut self, file: FileId, text: &str) -> R<Vec<Syn>> {
        self.read_in_from_syn(file, text, 0)
    }

    /// Program `text`, expanded (`read_in`), each local value binder and
    /// the references to it renamed as the expander's walk finds their
    /// scopes (`Macros::alpha_renamed`; `binding-shapes.md`, step 1): its
    /// forms, written, to be read again; so without the conversions a
    /// `define-generative` makes, which reading it makes again.
    pub fn alpha_renamed(&mut self, text: &str) -> R<Vec<String>> {
        self.syn(|c| c.alpha_renamed_syn(text))
    }

    fn alpha_renamed_syn(&mut self, text: &str) -> R<Vec<String>> {
        let forms = self.read_in_syn(FileId(0), text)?;
        let mut out = Vec::new();
        let mut made = 0;
        // Each form walked with the words those before it define bound.
        let mut before: Vec<Syn> = Vec::new();
        for f in forms {
            self.macros.withs.top_words = self.top_words_of(&f, &before);
            before.push(f);
            if made > 0 {
                made -= 1;
                continue;
            }
            if f.list().as_deref().and_then(|l| l.first()).and_then(|h| h.sym()).is_some_and(|h| self.interner.name(h) == "define-generative") {
                made = 2;
            }
            let r = self.syn(|c| {
                let mut macros = std::mem::take(&mut c.macros);
                let mut interner = std::mem::take(&mut c.interner);
                let r = macros.alpha_renamed(&f, &mut interner).map(|s| s.written(&interner));
                c.macros = macros;
                c.interner = interner;
                r
            });
            out.push(r?);
        }
        Ok(out)
    }

    /// Program `text`, expanded (`read_in`), each form written as
    /// `alpha_renamed` walks it, without the conversions a
    /// `define-generative` makes: for giving the expander written in FX-26
    /// the forms this one walked (`tests/scopes.rs`).
    pub fn expanded_written(&mut self, text: &str) -> R<Vec<String>> {
        self.syn(|c| c.expanded_written_syn(text))
    }

    fn expanded_written_syn(&mut self, text: &str) -> R<Vec<String>> {
        let forms = self.read_in_syn(FileId(0), text)?;
        let mut out = Vec::new();
        let mut made = 0;
        for f in forms {
            if made > 0 {
                made -= 1;
                continue;
            }
            if f.list().as_deref().and_then(|l| l.first()).and_then(|h| h.sym()).is_some_and(|h| self.interner.name(h) == "define-generative") {
                made = 2;
            }
            out.push(f.written(&self.interner));
        }
        Ok(out)
    }

    /// The forms of `text` from byte `start` on, their places in all of
    /// `text`: a REPL's entry, in the session's text
    /// (`Fx26Session::read_entry`).
    pub(crate) fn read_in_from_syn(&mut self, file: FileId, text: &str, start: usize) -> R<Vec<Syn>> {
        self.read_in_as_syn(file, text, start, false)
    }

    /// [`read_in_from_syn`](Self::read_in_from_syn), `text` read as the
    /// front end's own if `own` (`heap_syn::own_texts`, `TODO.md` §366): a
    /// stage's or a session's wrapping, the code in it written out from its
    /// datum (`stage::stage_wrapped`). Its expansion not: what it loads, and
    /// the files whose macros it imports, read as it reads them, a
    /// program's.
    fn read_in_as_syn(&mut self, file: FileId, text: &str, start: usize, own: bool) -> R<Vec<Syn>> {
        // Its phase (`TODO.md` §252).
        let _phase = fixpt_memmgmt::phases::enter("rust-front");
        // Where its spans are, for what is said of the checks when the stack
        // runs low (`debug_stack`).
        #[cfg(debug_assertions)]
        fixpt_read::note_source(file, if file.0 == 0 { "<program>" } else { "<text>" }, text.into());
        let mut read = || crate::heap_syn::read_syn_from(text, file, start, &mut self.interner);
        let r = if own { crate::heap_syn::own_texts(read) } else { read() };
        let forms = r.map_err(|e| FxError::at(e.span, e.message))?;
        // The text, for the macros defined in it (their templates' places).
        self.macros.reading = Some(std::sync::Arc::from(text));
        let r = self.expand_forms_syn(forms);
        self.macros.reading = None;
        r
    }

    /// A module's file (`load-module`) read: its own macros' uses expanded
    /// (`file_own_expanded`), its `define-datatype`s expanded, its
    /// `define-generative`s left as they are, a module's own. Its macros,
    /// `define-syntax`es (hidden or not), are no items: what
    /// `import-with-syntax` brings (`import_file_macros`); a use of one
    /// left, before its definition, is refused.
    pub(crate) fn read_module_file(&mut self, file: FileId, text: &str) -> R<Vec<Syn>> {
        self.read_module_file_at(file, text, None)
    }

    /// [`read_module_file`](Self::read_module_file) of a text the front end
    /// wrote (a `.fasl`'s, `TODO.md` §366): read as its own, made a module's
    /// forms as any; what it loads read where it is parsed, as a program's.
    pub(crate) fn read_module_file_own(&mut self, file: FileId, text: &str) -> R<Vec<Syn>> {
        let r = crate::heap_syn::own_texts(|| crate::heap_syn::read_syn(text, file, &mut self.interner));
        let forms = r.map_err(|e| FxError::at(e.span, e.message))?;
        self.module_file_forms_of(forms, text, None)
    }

    /// `read_module_file`, of the file at `at` (an `input`'s, or not): its
    /// forms with the shapes of what they open written in, before anything
    /// else is made of them (`Macros::file_forms_shaped`).
    pub(crate) fn read_module_file_at(&mut self, file: FileId, text: &str, at: Option<(&std::path::Path, bool)>) -> R<Vec<Syn>> {
        // As read for its shape, if it was: its places made this file's.
        let kept = at.and_then(|(at, _)| self.macros.forms_read(&at.display().to_string(), text));
        let mut forms = match kept {
            Some(forms) => forms.iter().map(|f| placed_in(f, file)).collect(),
            None => self.module_file_forms(file, text, at.map(|(at, _)| at))?,
        };
        if let Some((at, input)) = at {
            let params = forms.first().is_some_and(|f| crate::parse::module_parameters_of(f, &self.interner).is_some());
            let key = format!("{}{}", if input && !params { "input:" } else { "" }, at.display());
            let dir = at.parent().map(|d| d.to_path_buf());
            self.file_shapes_for(&forms, dir.clone());
            forms = self.framed(at, text, forms, Some(file));
            let mut macros = std::mem::take(&mut self.macros);
            let mut interner = std::mem::take(&mut self.interner);
            forms = macros.file_forms_shaped(&key, forms, input, dir, &mut interner);
            self.macros = macros;
            self.interner = interner;
        }
        let kept = self.without_own_macros(forms)?;
        let mut out = Vec::new();
        for f in kept {
            self.expand_datatype(f, &mut out)?;
        }
        Ok(out)
    }

    /// The frame of the module file of text `text` whose forms are `forms`,
    /// its own macros' uses expanded, read from directory `dir` (`TODO.md`
    /// §300), as the text of one more item after its own, if any of its
    /// forms defines a macro and its macros may reach hidden values:
    /// `(define §frame:F (let ((%fr:x x) …) (module (define x %fr:x) …)))`,
    /// a shown member of a name of the file's own (`shapes::frame_name`),
    /// holding the values its expansions may reach that the file does not
    /// show. Every one if a macro of it is procedural, whose transformer may
    /// rename any name and pass `rename` to code no reader sees; else those
    /// its macros' text names. A hidden value is every one the file binds
    /// in a `hide` (each form as the parser reads it, a `define-datatype`'s
    /// and an `import`'s expanded: a `define`, `define*`, `define-rec`, a
    /// `define-generative`'s conversions), or that a module parameter not
    /// `qualified` brings: what its `load-moduleof` file's module gives, by
    /// its shape, or what its `moduleof` names. Made here alone, and handed
    /// to the parser written in FX-26 as text (`syn::frame_made`), so both
    /// checkers read the same.
    fn frame_text(&mut self, text: &str, forms: &[Syn], dir: Option<&std::path::Path>) -> Option<String> {
        let name = |c: &Self, s: &Syn| s.sym().map(|n| c.interner.name(n).to_string());
        let head = |c: &Self, s: &Syn| s.head_sym().map(|n| c.interner.name(n).to_string());
        fn symbols(s: &Syn, interner: &fixpt_read::Interner, out: &mut fixpt_hash::HashSet<String>) {
            match s.view() {
                crate::heap_syn::V::Symbol(n) => _ = out.insert(interner.name(n).to_string()),
                crate::heap_syn::V::List { items, tail } => items.iter().chain(tail.as_ref()).for_each(|i| symbols(i, interner, out)),
                crate::heap_syn::V::Vector(items) => items.iter().for_each(|i| symbols(i, interner, out)),
                _ => {}
            }
        }
        let (mut any, mut procedural, mut written) = (false, false, fixpt_hash::HashSet::default());
        let mut hidden: Vec<Syn> = Vec::new();
        for f in forms {
            let listed = f.list();
            let is_hide = head(self, f).as_deref() == Some("hide");
            let xs: Vec<Syn> = if is_hide { listed.as_deref().unwrap_or_default()[1..].to_vec() } else { vec![*f] };
            for x in xs {
                if syntax_names(&x, &self.interner).is_some() {
                    any = true;
                    let parts = x.list().unwrap_or_default();
                    procedural |= parts.last().and_then(|t| head(self, t)).is_none_or(|h| h != "syntax-rules");
                    symbols(&x, &self.interner, &mut written);
                } else if is_hide {
                    if self.expand_datatype(x, &mut hidden).is_err() {
                        return None;
                    }
                }
            }
        }
        if !any {
            return None;
        }
        // Each description it hides, and what its parameters bring, with
        // the item that aliases it in the frame (`desc_alias`).
        let mut descs: Vec<(String, String)> = hidden.iter().flat_map(|x| self.desc_alias(x)).collect();
        let mut bound: Vec<String> = Vec::new();
        for x in &hidden {
            let parts = x.list().unwrap_or_default();
            match head(self, x).as_deref() {
                Some("define" | "define*") => bound.extend(parts.get(1).and_then(|n| name(self, n))),
                Some("define-rec") => bound.extend(parts[1..].iter().filter_map(|b| b.list().and_then(|l| l.first().and_then(|n| name(self, n))))),
                Some("define-generative") => {
                    for w in parts.windows(2) {
                        if matches!(w[0].view(), crate::heap_syn::V::Keyword(k) if matches!(self.interner.name(k), "seal" | "unseal")) {
                            bound.extend(name(self, &w[1]));
                        }
                    }
                }
                _ => {}
            }
        }
        // What each module parameter included brings (`parse::binder_included`).
        for b in forms.first().and_then(|f| crate::parse::module_parameters_of(f, &self.interner)).unwrap_or_default() {
            if crate::parse::binder_is_kind(&b, &self.interner) || !crate::parse::binder_included(&b, &self.interner) {
                continue;
            }
            let listed = b.list();
            let Some([_, t, ..]) = listed.as_deref() else { continue };
            let parts = t.list().unwrap_or_default();
            match (head(self, t).as_deref(), parts.get(1).map(|p| p.view())) {
                (Some("load-moduleof" | "load-input-moduleof"), Some(crate::heap_syn::V::Str(p))) => {
                    let input = head(self, t).as_deref() == Some("load-input-moduleof");
                    let key = crate::macros::shapes::load_key(dir, &p, input).1;
                    let vals = self.macros.file_module_values(&key)?;
                    bound.extend(vals.into_iter().map(|n| self.interner.name(n).to_string()));
                    descs.extend(self.macros.desc_aliases(&key)?.iter().cloned());
                }
                (Some("moduleof"), _) => {
                    for e in &parts[1..] {
                        let el = e.list().unwrap_or_default();
                        if head(self, e).as_deref() == Some("val") {
                            bound.extend(el.get(1).and_then(|n| name(self, n)));
                        }
                    }
                }
                _ => {}
            }
        }
        // What each hidden `include` of a module parameter, or of a path
        // from one, `(include env::m)`, brings: what its file's module
        // gives, the path's file found as `import-with-syntax` finds it.
        let params: fixpt_hash::HashMap<Sym, (String, bool)> = forms
            .first()
            .and_then(|f| crate::parse::module_parameters_of(f, &self.interner))
            .unwrap_or_default()
            .iter()
            .filter_map(|b| {
                let listed = b.list();
                let [m, t, ..] = listed.as_deref()? else { return None };
                let h = head(self, t)?;
                if !matches!(h.as_str(), "load-moduleof" | "load-input-moduleof") {
                    return None;
                }
                let V::Str(p) = t.list()?.get(1)?.view() else { return None };
                Some((m.sym()?, (p, h == "load-input-moduleof")))
            })
            .collect();
        for x in &hidden {
            let parts = x.list().unwrap_or_default();
            if head(self, x).as_deref() != Some("include") || parts.len() != 2 {
                continue;
            }
            let Some(m) = self.import_named(&parts[1]) else { continue };
            let root = crate::macros::path_root(m, &self.interner);
            let Some((p, input)) = params.get(&root).cloned() else { continue };
            let (path, from, input) = if root == m {
                (p, dir.map(|d| d.to_path_buf()), input)
            } else {
                let Ok((path, from)) = self.path_file(x.span(), m, &p, dir.map(|d| d.to_path_buf())) else { continue };
                (path, from, false)
            };
            let key = crate::macros::shapes::load_key(from.as_deref(), &path, input).1;
            if let Some(vals) = self.macros.file_module_values(&key) {
                bound.extend(vals.into_iter().map(|n| self.interner.name(n).to_string()));
            }
            if let Some(ds) = self.macros.desc_aliases(&key) {
                descs.extend(ds.iter().cloned());
            }
        }
        let mut kept: Vec<String> = Vec::new();
        for n in bound {
            if !n.starts_with(['%', fixpt_read::INTERNAL]) && (procedural || written.contains(&n)) && !kept.contains(&n) {
                kept.push(n);
            }
        }
        let mut aliases: Vec<String> = Vec::new();
        let mut seen: Vec<String> = Vec::new();
        for (n, alias) in descs {
            if !n.starts_with(['%', fixpt_read::INTERNAL]) && (procedural || written.contains(&n)) && !seen.contains(&n) {
                seen.push(n);
                aliases.push(alias);
            }
        }
        if kept.is_empty() && aliases.is_empty() {
            return None;
        }
        let binds: Vec<String> = kept.iter().map(|n| format!("(%fr:{n} {n})")).collect();
        let defs: Vec<String> = kept.iter().map(|n| format!("(define {n} %fr:{n})")).chain(aliases).collect();
        Some(format!("(define {} (let ({}) (module {})))", crate::macros::shapes::frame_name(text), binds.join(" "), defs.join(" ")))
    }

    /// The descriptions module file forms `forms` show (each form as the
    /// parser reads it, a `define-datatype`'s and an `import`'s expanded),
    /// each with its alias in a frame (`desc_alias`).
    fn desc_aliases_shown(&mut self, forms: &[Syn]) -> Vec<(String, String)> {
        let mut shown = Vec::new();
        for f in forms {
            let h = f.head_sym().map(|h| self.interner.name(h).to_string());
            if !matches!(h.as_deref(), Some("hide" | "module-parameters")) && syntax_names(f, &self.interner).is_none() {
                let _ = self.expand_datatype(*f, &mut shown);
            }
        }
        shown.iter().flat_map(|x| self.desc_alias(x)).collect()
    }

    /// The description definition `x` defines, if it is one, with the item
    /// that aliases it in a frame (`TODO.md` §300), named `%ft:name` (a
    /// module's `define-type` names itself): `(define-type %ft:t t)`, of a
    /// type; `(define-effect %ft:e e)`, of an effect; and of a function of
    /// descriptions, `(define-type (%ft:f (p k) …) (f p …))`. An
    /// `import`'s `(type t)` is taken for a type's.
    fn desc_alias(&self, x: &Syn) -> Option<(String, String)> {
        let parts = x.list()?;
        let head = parts.first()?.sym().map(|h| self.interner.name(h).to_string())?;
        let (define, target) = match head.as_str() {
            "define-type" | "define-generative" => ("define-type", parts.get(1)?),
            "define-effect" => ("define-effect", parts.get(1)?),
            _ => return None,
        };
        // Its parameters: `(name (p k) …)`'s, or a `dlambda`'s.
        let (n, params): (Sym, Vec<Syn>) = match (target.sym(), target.list()) {
            (Some(n), _) => {
                let dl = parts.get(2).and_then(|d| d.list()).filter(|l| l.first().and_then(|h| h.sym()).is_some_and(|h| self.interner.name(h) == "dlambda"));
                (n, dl.and_then(|l| l.get(1).and_then(|ps| ps.list())).unwrap_or_default())
            }
            (None, Some(l)) => (l.first()?.sym()?, l[1..].to_vec()),
            _ => return None,
        };
        let n = self.interner.name(n).to_string();
        if params.is_empty() {
            return Some((n.clone(), format!("({define} %ft:{n} {n})")));
        }
        let mut names = Vec::new();
        for p in &params {
            names.push(self.interner.name(p.list()?.first()?.sym()?).to_string());
        }
        let ps: Vec<String> = params.iter().map(|p| p.written(&self.interner)).collect();
        Some((n.clone(), format!("({define} (%ft:{n} {}) ({n} {}))", ps.join(" "), names.join(" "))))
    }

    /// Module file `at`'s forms, `forms`, of text `text`, with its frame
    /// last, if it has one (`Checker::frame_text`, `TODO.md` §300) and
    /// they have it not yet: read as if after its text, at the places the
    /// parser written in FX-26 reads it at, which is handed the file's text
    /// with it (`syn::file_text`), and placed in `file` if given.
    fn framed(&mut self, at: &std::path::Path, text: &str, mut forms: Vec<Syn>, file: Option<FileId>) -> Vec<Syn> {
        let name = crate::macros::shapes::frame_name(text);
        let has = forms.last().and_then(|f| f.list()).is_some_and(|l| l.len() == 3 && l[1].sym().is_some_and(|n| self.interner.name(n) == name));
        if has {
            return forms;
        }
        let Some(frame) = self.frame_text(text, &forms, at.parent()) else { return forms };
        crate::syn::frame_made(at, text, frame.clone());
        let whole = format!("{text}\n{frame}");
        let start = text.len() + 1;
        // The frame the front end wrote: its own text, its names with `§`.
        let read = crate::heap_syn::own_texts(|| self.syn(|c| crate::heap_syn::read_syn_side_from(&whole, start, &mut c.interner)));
        if let Ok(frame) = read {
            forms.extend(frame.iter().map(|f| match file {
                Some(file) => placed_in(f, file),
                None => *f,
            }));
        }
        forms
    }

    /// A module file's forms, `forms`, its own macros' uses expanded, without
    /// their definitions (`define-syntax`es, hidden or not), which are no
    /// items; refused if a use of one is left, which comes before it.
    fn without_own_macros(&mut self, forms: Vec<Syn>) -> R<Vec<Syn>> {
        let defines_syntax = |c: &Self, s: &Syn| syntax_names(s, &c.interner).is_some();
        let names_of = |c: &Self, s: &Syn| syntax_names(s, &c.interner).unwrap_or_default().into_iter().map(|(n, _)| n);
        let mut macros = Vec::new();
        let mut kept = Vec::new();
        for f in forms {
            if defines_syntax(self, &f) {
                macros.extend(names_of(self, &f));
                continue;
            }
            // Phase 1's: no item of the module's.
            if f.head_sym().is_some_and(|h| self.interner.name(h) == "begin-for-syntax") {
                continue;
            }
            match f.list().as_deref() {
                Some([h, items @ ..]) if h.sym().is_some_and(|h| self.interner.name(h) == "hide") && items.iter().any(|i| defines_syntax(self, i)) => {
                    macros.extend(items.iter().filter(|i| defines_syntax(self, i)).flat_map(|i| names_of(self, i)));
                    let rest: Vec<Syn> = std::iter::once(h.clone()).chain(items.iter().filter(|i| !defines_syntax(self, i)).cloned()).collect();
                    if rest.len() > 1 {
                        kept.push(Syn::lst(f.span(), rest));
                    }
                }
                _ => kept.push(f),
            }
        }
        // Each use after its macro's definition is expanded: what is left
        // comes before it.
        // What the shapes wrote of a module (`#:relied`) no use.
        if let Some(at) = kept.iter().find_map(|f| uses_one_of(&crate::macros::shapes::unshaped(f, &self.interner), &macros)) {
            let shown = self.interner.name(at.1);
            return Err(FxError::at(at.0, format!("`{shown}` is a macro of this file used before the file defines it")));
        }
        Ok(kept)
    }

    /// A built-in module file's items, `text`, as a module file is read
    /// (`module_file_forms`, `without_own_macros`), if it defines macros of
    /// its own; none if it does not, when its text is its items as written.
    /// Read on the side (`read_syn_side`), not as file 0: its text is not
    /// the program's, whose places file 0's text says while it is checked.
    pub(crate) fn built_in_items(&mut self, text: &str) -> R<Option<Vec<Syn>>> {
        let read = crate::heap_syn::read_syn_side(text, &mut self.interner);
        let forms = read.map_err(|e| FxError::at(e.span, e.message))?;
        let defines = |s: &Syn| syntax_names(s, &self.interner).is_some();
        let own = forms.iter().any(|f| {
            defines(f)
                || matches!(f.list().as_deref(), Some([h, items @ ..]) if h.sym().is_some_and(|h| self.interner.name(h) == "hide") && items.iter().any(defines))
        });
        if !own {
            return Ok(None);
        }
        let forms = self.module_file_forms_of(forms, text, None)?;
        self.without_own_macros(forms).map(Some)
    }

    /// `form`, a top-level form or (not `top`) a file's module or one
    /// expression, with the shapes of the modules its `with`s, `extend`s
    /// and `include`s open written in (`Macros::shaped`;
    /// `binding-shapes.md`, step 2), the files it loads read for theirs
    /// first. A form the walk does not take is left as it is, for the
    /// checkers to say why.
    #[cfg(test)]
    pub(crate) fn shapes_written(&mut self, form: &Form, top: bool) -> Form {
        self.syn(|c| Form::new(c.shapes_written_syn(form.get(), top)))
    }

    /// [`shapes_written`](Self::shapes_written) of syntax in the heap: with
    /// the heap lent (`syn`).
    fn shapes_written_syn(&mut self, form: Syn, top: bool) -> Syn {
        let dir = self.base_dir.clone();
        let mut loads = Vec::new();
        crate::macros::shapes::loads_in(&form, &self.interner, &mut loads);
        self.file_shapes_of(loads, dir.clone());
        // Each list's head read as expansion read it, a name a module
        // opened gives bound (`Withs::given`, `TODO.md` §341, 5).
        let given = top.then(|| self.given_globals(&form));
        self.kind_words();
        let mut macros = std::mem::take(&mut self.macros);
        let was = std::mem::replace(&mut macros.withs.given, given);
        let prepared = macros.shapes_prepared(&mut self.interner);
        let c = &*self;
        let r = prepared.and_then(|()| {
            let global = |n: Sym, ns: crate::macros::Ns, k: Option<usize>| match (ns, k) {
                (crate::macros::Ns::Value, _) => c.lookup(n).and_then(|t| c.type_shape(t, 0)),
                (crate::macros::Ns::Desc, None) => c.type_named(n).and_then(|t| c.type_shape(t, 0)),
                (crate::macros::Ns::Desc, Some(k)) => c.type_named(n).and_then(|t| c.param_shape(t, k)),
            };
            macros.shaped(&form, top, dir, Some(&global), &c.interner)
        });
        macros.withs.given = was;
        self.macros = macros;
        r.unwrap_or(form)
    }

    /// The shape a module of type `t` has, as the type says it: its values'
    /// names, each with its own if it is a module's (or a procedure's that
    /// makes one), and its descriptions'. The checkers' own names are
    /// kept, for the walk to leave out (`Shaper::own`).
    fn type_shape(&self, t: TyId, depth: usize) -> Option<std::rc::Rc<crate::macros::shapes::Shape>> {
        use crate::macros::shapes::Shape;
        if depth > 8 {
            return None;
        }
        match self.arena.get(self.arena.resolve(t)) {
            crate::ast::Ty::Module { abs, descs, vals } => Some(std::rc::Rc::new(Shape::Module {
                vals: vals.iter().map(|(n, t)| (*n, self.type_shape(*t, depth + 1))).collect(),
                // Each description's kind (`shapes::DescKind`): an abstract
                // one's variable's, a `type` or a constructor `(=> (k …)
                // type)`; a defined one's, its type's, a function's
                // parameters its `Lam`'s.
                descs: abs
                    .iter()
                    .map(|(n, v)| (*n, None, self.abs_kind(*v)))
                    .chain(descs.iter().map(|(n, t)| (*n, None, self.desc_kind(*t))))
                    .collect(),
                macros: Vec::new(),
            })),
            crate::ast::Ty::Subr { params, result, .. } => {
                let params: Vec<_> = params.iter().map(|p| self.type_shape(*p, depth + 1)).collect();
                let result = self.type_shape(*result, depth + 1);
                (result.is_some() || params.iter().any(Option::is_some)).then(|| std::rc::Rc::new(Shape::Fun { params, result }))
            }
            crate::ast::Ty::Poly { body, .. } => self.type_shape(*body, depth + 1),
            // A cell of a known shape; a product's fields of known shapes
            // (`Shape::Cell`, `Shape::Product`).
            crate::ast::Ty::Ref(x, _) => self.type_shape(*x, depth + 1).map(|x| std::rc::Rc::new(Shape::Cell(x))),
            crate::ast::Ty::Product(fs, _) => {
                let known: Vec<_> = fs.iter().filter_map(|(f, t)| Some((*f, self.type_shape(*t, depth + 1)?))).collect();
                (!known.is_empty()).then(|| std::rc::Rc::new(Shape::Product(known)))
            }
            _ => None,
        }
    }

    /// The names a description's kind is written with (`kind_form`), and
    /// those a constructor's parameters are given (`abs_kind`), interned for
    /// the shapes, which see the checker unchanging, to find.
    fn kind_words(&mut self) {
        for w in ["region", "place", "effect", "type", "data", "sendable", "flat", "size", "conv", "=>"] {
            self.interner.intern(w);
        }
        for k in 0..self.arena.arrow_arity() {
            self.interner.intern(&format!("%p{k}"));
        }
    }

    /// Kind `k` as written, `type` or `(=> (type) type)`: of names
    /// `kind_words` interned.
    fn kind_form(&self, k: crate::ast::Kind) -> Option<crate::macros::shapes::KindForm> {
        use crate::macros::shapes::KindForm;
        if let Some((params, result)) = self.arena.arrow_parts(k) {
            let ps = params.iter().map(|p| self.kind_form(*p)).collect::<Option<_>>()?;
            let arrow = KindForm::Word(self.interner.get("=>")?);
            return Some(KindForm::List(vec![arrow, KindForm::List(ps), self.kind_form(result)?].into()));
        }
        Some(KindForm::Word(self.interner.get(&self.show_kind(k))?))
    }

    /// The kind of an abstract description, of variable `v`: a type's, an
    /// effect's, or a constructor's, its parameters named `%p0`, … (an
    /// alias's own); none of a region's, a place's, a size's.
    fn abs_kind(&self, v: crate::ast::DVar) -> Option<crate::macros::shapes::DescKind> {
        use crate::ast::Kind;
        let k = self.arena.dvar_kind_known(v)?;
        let (params, result) = match self.arena.arrow_parts(k) {
            Some((ps, r)) => (ps.to_vec(), r),
            None => (Vec::new(), k),
        };
        let effect = match result {
            Kind::Effect => true,
            Kind::Type | Kind::Data | Kind::Sendable | Kind::Flat => false,
            _ => return None,
        };
        let named = params.iter().enumerate().map(|(i, p)| Some((self.interner.get(&format!("%p{i}"))?, self.kind_form(*p)?)));
        Some(crate::macros::shapes::DescKind { effect, params: named.collect::<Option<_>>()? })
    }

    /// The kind of a defined description, of type `t`: an effect's (a `Lam`
    /// of none to an effect), a function's (a `Lam`'s, its parameters by
    /// its own names), else a type's.
    fn desc_kind(&self, t: TyId) -> Option<crate::macros::shapes::DescKind> {
        use crate::ast::{Ty, D};
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Lam { params, body } => {
                let named = params.iter().map(|(v, k)| Some((self.arena.dvar_name(*v), self.kind_form(*k)?)));
                let effect = matches!(body, D::Effect(_));
                Some(crate::macros::shapes::DescKind { effect, params: named.collect::<Option<_>>()? })
            }
            _ => Some(crate::macros::shapes::DescKind { effect: false, params: std::rc::Rc::from([]) }),
        }
    }

    /// The shape of parameter `k` of procedure type `t`, under its `poly`s.
    fn param_shape(&self, t: TyId, k: usize) -> Option<std::rc::Rc<crate::macros::shapes::Shape>> {
        match self.arena.get(self.arena.resolve(t)) {
            crate::ast::Ty::Poly { body, .. } => self.param_shape(*body, k),
            crate::ast::Ty::Subr { params, .. } => self.type_shape(*params.get(k)?, 0),
            _ => None,
        }
    }

    /// Forms `before`, a program's expanded before the one read now, shaped
    /// ahead of their check, those not yet (`Macros::shaped_ahead`).
    fn shapes_ahead(&mut self, before: &[Syn]) {
        let from = self.macros.ahead_from(before);
        for f in &before[from..] {
            let mut loads = Vec::new();
            crate::macros::shapes::loads_in(f, &self.interner, &mut loads);
            self.file_shapes_of(loads, self.base_dir.clone());
            let globals = self.globals_shaped(f, false);
            self.syn(|c| {
                let mut macros = std::mem::take(&mut c.macros);
                let mut interner = std::mem::take(&mut c.interner);
                let global = |n: Sym, ns: crate::macros::Ns, k: Option<usize>| match k {
                    None => globals.get(&(n, ns)).cloned(),
                    Some(k) => globals.get(&(n, ns)).and_then(|s| s.param(k)),
                };
                let was = macros.shapes_dir_set(c.base_dir.clone());
                macros.shaped_ahead(f, Some(&global), &mut interner);
                macros.shapes_dir_set(was);
                c.macros = macros;
                c.interner = interner;
            });
        }
    }

    /// The shapes of the globals form `s` writes, values and descriptions,
    /// as their checked types say (`type_shape`): what a walk of it reads
    /// of the modules it opens (`Withs::given`, `TODO.md` §341, 5).
    fn given_globals(&mut self, s: &Syn) -> std::rc::Rc<fixpt_hash::HashMap<(Sym, crate::macros::Ns), std::rc::Rc<crate::macros::shapes::Shape>>> {
        self.globals_shaped(s, true)
    }

    /// `given_globals`, of any form if not `opening`, else only of one that
    /// opens a module.
    fn globals_shaped(&mut self, s: &Syn, opening: bool) -> std::rc::Rc<fixpt_hash::HashMap<(Sym, crate::macros::Ns), std::rc::Rc<crate::macros::shapes::Shape>>> {
        self.kind_words();
        fn names(s: &Syn, out: &mut fixpt_hash::HashSet<Sym>) {
            match s.view() {
                crate::heap_syn::V::Symbol(n) => _ = out.insert(n),
                crate::heap_syn::V::List { items, tail } => {
                    items.iter().for_each(|i| names(i, out));
                    if let Some(t) = tail {
                        names(&t, out);
                    }
                }
                _ => {}
            }
        }
        let mut written = fixpt_hash::HashSet::default();
        names(s, &mut written);
        let mut out = fixpt_hash::HashMap::default();
        // A form that opens no module asks none.
        if opening && !written.iter().any(|n| matches!(self.interner.name(*n), "with" | "extend" | "include")) {
            return std::rc::Rc::new(out);
        }
        for n in written {
            if let Some(sh) = self.lookup(n).and_then(|t| self.type_shape(t, 0)) {
                out.insert((n, crate::macros::Ns::Value), sh);
            }
            if let Some(sh) = self.type_named(n).and_then(|t| self.type_shape(t, 0)) {
                out.insert((n, crate::macros::Ns::Desc), sh);
            }
        }
        std::rc::Rc::new(out)
    }

    /// The shapes of the files `forms` load, read from directory `dir`, and
    /// of those they load, each read once (`Macros::file_shaped`). A file
    /// not read has none, which the checkers will say why of where it is
    /// loaded.
    fn file_shapes_for(&mut self, forms: &[Syn], dir: Option<std::path::PathBuf>) {
        let mut loads = Vec::new();
        for f in forms {
            crate::macros::shapes::loads_in(f, &self.interner, &mut loads);
        }
        self.file_shapes_of(loads, dir);
    }

    /// The frame of the module file at `at` made, by a checker of its own
    /// reading it as a load of it is read (`file_shapes_of`, `framed`), for a
    /// reading that needs it before any checker read the file: the parser
    /// written in FX-26 handed it (`syn::file_text`) with no Rust checker
    /// before it, as a test may run it.
    pub(crate) fn frame_made_for(at: &std::path::Path) {
        let mut c = Checker::new();
        let dir = at.parent().map(|d| d.to_path_buf());
        c.base_dir = dir.clone();
        c.file_shapes_of(vec![(at.display().to_string(), false)], dir);
    }

    /// [`file_shapes_for`](Self::file_shapes_for) of the files `loads`
    /// names (`loads_in`).
    fn file_shapes_of(&mut self, loads: Vec<(String, bool)>, dir: Option<std::path::PathBuf>) {
        for (path, input) in loads {
            let (at, key) = crate::macros::shapes::load_key(dir.as_deref(), &path, input);
            if self.macros.file_shape_known(&key) {
                continue;
            }
            self.macros.file_shape_begun(key.clone());
            let text = match crate::built_in_module(&path) {
                Some(t) => t.to_string(),
                None => match crate::reads::read_file(&at) {
                    Ok(t) => t,
                    Err(_) => continue,
                },
            };
            let sub = at.parent().map(|d| d.to_path_buf());
            // Read, sealed, its own macros expanded, and the files it loads
            // shaped first, all on the syntax the expander reads.
            self.syn(|c| {
                let mut interner = std::mem::take(&mut c.interner);
                let read = crate::heap_syn::read_syn_side(&text, &mut interner);
                let sealed = read.ok().map(|forms| forms.iter().map(|f| c.macros.sealed_written(f, &mut interner)).collect::<R<Vec<_>>>());
                c.interner = interner;
                let Some(Ok(forms)) = sealed else { return };
                let Ok(forms) = c.file_own_expanded_syn(forms, &text, Some(&at)) else { return };
                let mut loads = Vec::new();
                for f in &forms {
                    crate::macros::shapes::loads_in(f, &c.interner, &mut loads);
                }
                c.file_shapes_of(loads, sub.clone());
                let forms = c.framed(&at, &text, forms, None);
                let aliases = c.desc_aliases_shown(&forms);
                c.macros.keep_desc_aliases(key.clone(), aliases);
                let mut macros = std::mem::take(&mut c.macros);
                let mut interner = std::mem::take(&mut c.interner);
                let _ = macros.file_shaped(key.clone(), &forms, input, sub, &mut interner);
                macros.keep_forms_read(at.display().to_string(), text.clone(), forms);
                c.macros = macros;
                c.interner = interner;
            });
            // Its macros, members of its module's shape, each by the name
            // the expander has it by, defined so (`TODO.md` §341, 5, C):
            // what `with` and `include` of a load of it bring. Of a file of
            // no module parameters, for now: an instance's macros name its
            // values through the instance a use reaches them by.
            if !input && (text.contains("define-syntax") || text.contains("import-with-syntax")) && !crate::parse::takes_parameters_at(&at, &path) {
                self.file_macros_shaped(&key, &path, dir.clone());
            }
        }
    }

    /// The macros the file at `path`, from `dir`, of key `key`, gives,
    /// defined by the names the expander has them by, none by their own,
    /// and its shape's macro members (`Macros::file_macros_given`). A file
    /// whose macros are refused gives none here; `import-with-syntax` of it
    /// says why.
    fn file_macros_shaped(&mut self, key: &str, path: &str, dir: Option<std::path::PathBuf>) {
        let site = Span::new(fixpt_read::FileId(0), 0, 0);
        let given = self.syn(|c| {
            let file = c.file_macros_at(site, path, dir, false)?;
            // Its members: each shown `define-syntax`'s name, not a shape's,
            // as the expander written in FX-26 reads them from its forms
            // (`macros-shapes.fx`'s `file-macro-members`).
            let shown: fixpt_hash::HashSet<Sym> = file
                .entries
                .iter()
                .filter_map(|e| match e {
                    crate::macros::FileEntry::Syntax(f, false) => Some(f),
                    _ => None,
                })
                .filter(|f| !matches!(f.list().as_deref(), Some([_, _, m]) if m.head_sym().is_some_and(|h| c.interner.name(h) == "modnames")))
                .flat_map(|f| syntax_names(f, &c.interner).unwrap_or_default().into_iter().map(|(n, _)| n))
                .collect();
            let mut macros = std::mem::take(&mut c.macros);
            let mut interner = std::mem::take(&mut c.interner);
            let r = {
                let is_standard = |s: Sym| c.standard_type(s).is_some();
                macros.define_file(&file, None, &is_standard, &|_| false, crate::heap_syn::at_of(site), &mut interner)
            };
            c.macros = macros;
            c.interner = interner;
            r.map(|g| g.into_iter().filter(|(n, _)| shown.contains(n)).collect::<Vec<_>>())
        });
        if let Ok(given) = given {
            self.macros.file_macros_given(key, given);
        }
    }

    /// A module file's forms, `text` read as file `file`: the shapes named
    /// written in (`sealed_written`), and its own macros' uses expanded
    /// (`file_own_expanded`). Apart from `read_module_file_at`, whose frame
    /// it would grow.
    fn module_file_forms(&mut self, file: FileId, text: &str, at: Option<&std::path::Path>) -> R<Vec<Syn>> {
        let r = crate::heap_syn::read_syn(text, file, &mut self.interner);
        let forms = r.map_err(|e| FxError::at(e.span, e.message))?;
        self.module_file_forms_of(forms, text, at)
    }

    /// [`module_file_forms`](Self::module_file_forms) of `forms`, `text`
    /// read already, the file's at `at` if known.
    fn module_file_forms_of(&mut self, forms: Vec<Syn>, text: &str, at: Option<&std::path::Path>) -> R<Vec<Syn>> {
        let forms = forms.iter().map(|f| self.sealed_written(f)).collect::<R<Vec<_>>>()?;
        self.file_own_expanded_syn(forms, text, at)
    }

    /// Whether a list in what a module one of module file `forms`, at
    /// `at`, opens gives may be a macro's use, a name a module may give as
    /// a macro heading it: the files it loads shaped first (`TODO.md`
    /// §341, 5, C).
    fn opens_given_macros(&mut self, forms: &[Syn], at: Option<&std::path::Path>) -> bool {
        if !forms.iter().any(|f| crate::macros::names_opener(f, &self.interner)) {
            return false;
        }
        let dir = at.and_then(|a| a.parent()).map(|d| d.to_path_buf()).or_else(|| self.base_dir.clone());
        self.file_shapes_for(forms, dir);
        forms.iter().any(|f| crate::macros::opens_macro_heads(&self.macros, f, &self.interner, false))
    }

    /// A module file's forms, `forms`, of `text`, the file's at `at` if
    /// known, with its own macros' uses expanded (`binding-shapes.md`, step
    /// 3; Heist's (a)): each `define-syntax`, hidden or not, defined in order
    /// where the file's items are (`Macros::in_file_scope`), and the items
    /// after it expanded by them, each name a template leaves free the
    /// file's item or standard binding of that name, a binder at the use
    /// that would capture it renamed (`hygiene::DefEnv::Within`). Each
    /// `import-with-syntax`, hidden or not, of a name the file defines
    /// before it as `(define lib (load-module "path"))`, defines the
    /// macros of `lib`'s file it takes there, each as that file means it,
    /// and is the `include` of the rest (step 4; Heist's (b)). Its
    /// `define-syntax`es kept, which `import-with-syntax` reads; a shape's,
    /// `(define-syntax s (modnames …))`, no macro. Itself if it defines or
    /// imports no macro and writes no path.
    pub(crate) fn file_own_expanded_syn(&mut self, forms: Vec<Syn>, text: &str, at: Option<&std::path::Path>) -> R<Vec<Syn>> {
        // Where its phase-1 forms' loads are from: its own directory.
        let own_dir = at.map(|a| crate::phase1::dir_of_key(&a.display().to_string())).unwrap_or_default();
        let given = self.opens_given_macros(&forms, at);
        let interner = &self.interner;
        let head = |s: &Syn| s.list().and_then(|l| l.first().copied()).and_then(|h| h.sym()).map(|h| interner.name(h).to_string());
        let shape = |s: &Syn| matches!(s.list().as_deref(), Some([_, _, m]) if head(m).as_deref() == Some("modnames"));
        let macro_of = |s: &Syn| syn_names(s, interner).is_some() && !shape(s);
        let imports = |s: &Syn| head(s).as_deref() == Some("import-with-syntax");
        let hidden = |s: &Syn| head(s).as_deref() == Some("hide") && s.list().is_some_and(|l| l[1..].iter().any(|i| macro_of(i) || imports(i)));
        // Nor a path, `a::b` (`TODO.md` §296), which the expander writes
        // as the `with`s it is.
        let paths = |s: &Syn| crate::macros::names_path(s, interner);
        if !forms.iter().any(|f| macro_of(f) || imports(f) || hidden(f) || paths(f)) && !given {
            return Ok(forms);
        }
        let kinds: Vec<u8> = forms
            .iter()
            .map(|f| match head(f).as_deref() {
                Some("module-parameters") => 0,
                _ if shape(f) => 0,
                _ if macro_of(f) => 1,
                Some("hide") => 2,
                // Phase 1's forms, in force for the file's macros after them.
                Some("begin-for-syntax") => 4,
                Some("import-with-syntax") => 5,
                _ => 3,
            })
            .collect();
        let marks: Vec<Vec<bool>> = forms.iter().map(|f| f.list().map(|l| l.iter().map(macro_of).collect()).unwrap_or_default()).collect();
        // The files its `import-with-syntax`es read, each by where it is,
        // `(form, item)` (an item of a `hide`, else 0), read first: each of a
        // name the file defines before it by `load-module`, from its
        // directory.
        let dir = at.and_then(|a| a.parent()).map(|d| d.to_path_buf()).or_else(|| self.base_dir.clone());
        let mut loads: fixpt_hash::HashMap<Sym, (String, bool)> = fixpt_hash::HashMap::default();
        let mut read: fixpt_hash::HashMap<(usize, usize), Imported> = fixpt_hash::HashMap::default();
        // Its module parameters an instance of a file is given as, `(m
        // (load-moduleof "path" …))`, by name: whose macros a `(hide
        // (import-with-syntax m))` imports, as that instance has them.
        let params: fixpt_hash::HashMap<Sym, String> = forms
            .first()
            .and_then(|f| crate::parse::module_parameters_of(f, &self.interner))
            .unwrap_or_default()
            .iter()
            .filter_map(|b| {
                let listed = b.list();
                let [m, t, ..] = listed.as_deref()? else { return None };
                let parts = t.list()?;
                (parts.first()?.sym().map(|h| self.interner.name(h)) == Some("load-moduleof")).then_some(())?;
                let V::Str(p) = parts.get(1)?.view() else { return None };
                Some((m.sym()?, p))
            })
            .collect();
        for (i, f) in forms.iter().enumerate() {
            let items: Vec<(usize, Syn)> = if kinds[i] == 2 { f.list().unwrap_or_default()[1..].iter().enumerate().map(|(j, x)| (j + 1, *x)).collect() } else { vec![(0, *f)] };
            for (j, x) in items {
                if let Some((n, path)) = self.load_def_of(&x) {
                    match path {
                        Some(p) => loads.insert(n, p),
                        None => loads.remove(&n),
                    };
                }
                if let Some((lib, filter)) = self.import_with_syntax(&x)? {
                    // A path, `env::m`, from a module parameter: its file
                    // found through the parameter's file's definitions, its
                    // macros as the instance the path names has them.
                    let root = crate::macros::path_root(lib, &self.interner);
                    if root != lib {
                        let whole = self.interner.name(lib).to_string();
                        let Some(path) = params.get(&root).filter(|_| !loads.contains_key(&root)) else {
                            return Err(FxError::at(x.span(), format!("`{whole}`: `import-with-syntax` of a path in a module file takes one from a module parameter, `(m (load-moduleof \"path\"))`, and `{}` is not one", self.interner.name(root))));
                        };
                        if j == 0 {
                            return Err(FxError::at(x.span(), format!("`{whole}` is of a module parameter of this file, which no importer of it sees: import its macros in a `hide`, `(hide (import-with-syntax {whole}))`")));
                        }
                        let (path, at) = self.path_file(x.span(), lib, &path.clone(), dir.clone())?;
                        let file = self.file_macros_at(x.span(), &path, at, true)?;
                        read.insert((i, j), Imported { file, filter, instance: Some(lib) });
                        continue;
                    }
                    if let Some(path) = params.get(&lib).filter(|_| !loads.contains_key(&lib)) {
                        // Not given on: the parameter is this file's, which
                        // no importer of it sees (§291's re-export).
                        if j == 0 {
                            let m = self.interner.name(lib);
                            return Err(FxError::at(x.span(), format!("`{m}` is a module parameter of this file, which no importer of it sees: import its macros in a `hide`, `(hide (import-with-syntax {m}))`")));
                        }
                        let file = self.file_macros_at(x.span(), path, dir.clone(), true)?;
                        read.insert((i, j), Imported { file, filter, instance: Some(lib) });
                        continue;
                    }
                    let path = self.load_in_file(&x, lib, &loads)?;
                    let file = self.file_macros_at(x.span(), &path, dir.clone(), false)?;
                    read.insert((i, j), Imported { file, filter, instance: None });
                }
            }
        }
        // The files it loads shaped first, where an item opens a module:
        // what one gives is read as its items are expanded (`TODO.md` §341, 5).
        if forms.iter().any(|f| crate::macros::names_opener(f, &self.interner)) {
            self.file_shapes_for(&forms, dir.clone());
        }
        let prefix = crate::macros::file_prefix(&at.map(|a| a.display().to_string()).unwrap_or_default(), false);
        let mut macros = std::mem::take(&mut self.macros);
        let mut interner = std::mem::take(&mut self.interner);
        let is_standard = |s: Sym| self.standard_type(s).is_some();
        let r = macros.in_file_scope(text, prefix, |m| {
            // Each item expanded with what a module it opens gives read from
            // the items before it, then shaped for those after (`TODO.md`
            // §341, 5; `Macros::items_given_begun`).
            let expanded = |m: &mut crate::macros::Macros, f: &Syn, out: &mut Vec<Syn>, interner: &mut fixpt_read::Interner| -> R<()> {
                for f in m.items_expanded(f, interner)? {
                    let f = m.sealed_written(&f, interner)?;
                    let f = m.aliases_resolved(&f, interner)?;
                    m.item_shaped(&f, interner);
                    out.push(f);
                }
                Ok(())
            };
            // An `import-with-syntax`'s macros defined, and the `include` of
            // the rest, if any.
            let imported = |m: &mut crate::macros::Macros, f: &Syn, i: &Imported, out: &mut Vec<Syn>, interner: &mut fixpt_read::Interner| -> R<()> {
                let taken = |n: Sym| i.filter.as_ref().is_none_or(|(only, names)| names.iter().any(|(x, _)| *x == n) == *only);
                let given = m.define_file(&i.file, i.instance, &is_standard, &taken, crate::heap_syn::at_of(f.span()), interner)?;
                // A module parameter's: its macros alone, its values seen
                // as the parameter's declaration says.
                if i.instance.is_some() {
                    return Ok(());
                }
                let given: fixpt_hash::HashSet<Sym> = given.into_iter().map(|(n, _)| n).collect();
                // A module's `include` is made before its items, so of the
                // hidden global every load of `lib`'s file is, which `lib`
                // is too, by its name, its abstract types `lib`'s.
                let shared = Syn::symbol(f.span(), i.file.shared, interner);
                out.extend(include_of(f.span(), shared, i.filter.as_ref(), &given, interner));
                Ok(())
            };
            let mut out = Vec::new();
            let opens = forms.iter().any(|f| crate::macros::names_opener(f, &interner));
            let was = m.items_given_begun(opens, dir.clone());
            let r = (|| -> R<()> {
            for (n, ((f, kind), marks)) in forms.into_iter().zip(kinds).zip(marks).enumerate() {
                // As the program's forms (`expand_forms_syn`), a `hide`'s
                // and each of its forms'.
                m.form_begin(&f, &interner);
                match kind {
                    0 => out.push(f),
                    1 => {
                        m.define(&f, &mut interner)?;
                        out.push(f);
                    }
                    2 => {
                        let items = f.list().expect("a `hide`");
                        let mut kept = vec![items[0]];
                        for (j, (i, is_macro)) in items.iter().zip(marks).enumerate().skip(1) {
                            m.form_begin(i, &interner);
                            if is_macro {
                                m.define(i, &mut interner)?;
                                kept.push(*i);
                            } else if let Some(imp) = read.get(&(n, j)) {
                                imported(m, i, imp, &mut kept, &mut interner)?;
                            } else {
                                expanded(m, i, &mut kept, &mut interner)?;
                            }
                        }
                        out.push(Syn::lst(f.at(), kept));
                    }
                    4 => {
                        m.for_syntax(&f, &mut interner, &own_dir)?;
                        out.push(f);
                    }
                    5 => imported(m, &f, &read[&(n, 0)], &mut out, &mut interner)?,
                    _ => expanded(m, &f, &mut out, &mut interner)?,
                }
            }
            Ok(())
            })();
            m.items_given_ended(was);
            r.map(|()| out)
        });
        self.macros = macros;
        self.interner = interner;
        r.map_err(|e| self.in_any_loaded(e))
    }

    /// What is expanded as it is read (`define-datatype`), for forms read
    /// some other way: by the reader written in FX-26 (`crate::syn`).
    pub(crate) fn expand_forms_syn(&mut self, forms: Vec<Syn>) -> R<Vec<Syn>> {
        let mut out = Vec::new();
        for f in forms {
            // Its key, which the names its expansion makes carry
            // (`Macros::form_begin`), a `hide`'s and each of its forms'.
            self.macros.form_begin(&f, &self.interner);
            // `(hide form …)`: its forms, as if written there, a program
            // exporting nothing to hide them from.
            if let Some([h, items @ ..]) = f.list().as_deref()
                && h.sym().is_some_and(|h| self.interner.name(h) == "hide")
            {
                out.extend(self.expand_forms_syn(items.to_vec())?);
                continue;
            }
            // `(begin-for-syntax form …)`: phase 1's, its forms in force for
            // the transformers defined after it; nothing of the program's.
            if f.head_sym().is_some_and(|h| self.interner.name(h) == "begin-for-syntax") {
                self.syn(|c| {
                    let mut macros = std::mem::take(&mut c.macros);
                    let mut interner = std::mem::take(&mut c.interner);
                    // The program's: its loads from its directory, the
                    // checker's, as the parser written in FX-26 has it.
                    let outer = crate::syn::load_base();
                    crate::syn::set_load_base(c.base_dir.clone().or_else(|| outer.clone()));
                    let r = macros.for_syntax(&f, &mut interner, "");
                    crate::syn::set_load_base(outer);
                    c.macros = macros;
                    c.interner = interner;
                    r
                })?;
                continue;
            }
            // `(include lib)` of a load of a file that gives macros: they
            // too, by their names, as `import-with-syntax` brings them
            // (`TODO.md` §341, 5, C); the rest as `include` gives it.
            if let Some([h, lib]) = f.list().as_deref()
                && h.sym().is_some_and(|h| self.interner.name(h) == "include")
                && let Some(lib) = lib.sym()
                && let Some((path, false)) = self.load_defs.get(&lib).cloned()
                && self.macros.file_gives_macros(&crate::macros::shapes::load_key(self.base_dir.as_deref(), &path, false).1)
            {
                self.import_file_macros(&f, lib, None)?;
            } else if let Some([h, lib]) = f.list().as_deref()
                && h.sym().is_some_and(|h| self.interner.name(h) == "include")
                && let Some(lib) = lib.sym()
                && !self.load_defs.contains_key(&lib)
                && !self.macros.withs.shapes.macro_names.is_empty()
            {
                // Of a module of the program's that gives macros, by the
                // shapes of the forms before.
                self.shapes_ahead(&out);
                self.macros.module_macros_included(lib);
            }
            // `(import-with-syntax lib)`: the file's macros defined, and the
            // rest of what it gives as `(include lib)` gives it.
            // `only` and `except` name macros and the rest alike: the
            // `include`'s are the names not the file's macros.
            if let Some((lib, filter)) = self.import_with_syntax(&f)? {
                let macros = self.import_file_macros(&f, lib, filter.as_ref())?;
                let lib = crate::macros::module_named(crate::heap_syn::at_of(f.span()), lib, &mut self.interner);
                out.extend(include_of(f.span(), lib, filter.as_ref(), &macros, &mut self.interner));
                continue;
            }
            // A macro defined, or each use of one expanded
            // (`crate::macros`): before anything else sees the form.
            for f in self.macro_expanded(f, &out)? {
                self.note_load_def(&f);
                // A file it loads shaped now, its macros known to the forms
                // after it, which are expanded before any is checked
                // (`TODO.md` §341, 5, C).
                if let Some((_, Some((path, false)))) = self.load_def_of(&f) {
                    self.file_shapes_of(vec![(path, false)], self.base_dir.clone());
                }
                if self.expand_generative(&f, &mut out)? {
                    continue;
                }
                self.expand_datatype(f, &mut out)?;
            }
        }
        Ok(out)
    }

    /// `(import-with-syntax lib)`'s `lib`, if `form` is one, and its
    /// `(only name …)` or `(except name …)`, if it has one.
    #[allow(clippy::type_complexity)]
    fn import_with_syntax(&mut self, form: &Syn) -> R<Option<(Sym, Option<(bool, Vec<(Sym, Span)>)>)>> {
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default();
        if items.first().and_then(|h| h.sym()).is_none_or(|h| self.interner.name(h) != "import-with-syntax") {
            return Ok(None);
        }
        let usage = "`(import-with-syntax name)`, the name a module loaded by `load-module`, or a path to one, `env::name`, or `(import-with-syntax name (only name …))` or `(except name …)`";
        match items {
            [_, lib] => Ok(Some((self.import_named(lib).ok_or_else(|| FxError::at(form.span(), usage))?, None))),
            [_, lib, f] => Ok(Some((self.import_named(lib).ok_or_else(|| FxError::at(form.span(), usage))?, Some(self.name_filter(f, usage)?)))),
            _ => Err(FxError::at(form.span(), usage)),
        }
    }

    /// The instance an `import-with-syntax` names, `lib`: a name, or a path
    /// to one, `env::m` or `(with env m)`, as one name, `env::m`, which the
    /// expander writes as its `with`s where a macro of it names it
    /// (`crate::macros::module_named`).
    fn import_named(&mut self, lib: &Syn) -> Option<Sym> {
        if let Some(n) = lib.sym() {
            return Some(n);
        }
        let listed = lib.list();
        let [h, m, x] = listed.as_deref()? else { return None };
        (h.sym().map(|h| self.interner.name(h)) == Some("with")).then_some(())?;
        let m = self.import_named(m)?;
        let x = x.sym()?;
        let joined = format!("{}::{}", self.interner.name(m), self.interner.name(x));
        Some(self.interner.intern(&joined))
    }

    /// The file whose instance path `lib`, `env::m::…`, names, its first
    /// name's file at `path`, from `dir`: each name after the first a
    /// `define` of the file before, not hidden, of `(load-module "path")` or
    /// an instance of one, `((load-module "path") arg …)`, its path from that
    /// file's directory, as written: the expander reads it before the
    /// checkers, and so from the files' forms, not their types. The last
    /// file's path, and its directory.
    fn path_file(&mut self, site: Span, lib: Sym, path: &str, dir: Option<std::path::PathBuf>) -> R<(String, Option<std::path::PathBuf>)> {
        let whole = self.interner.name(lib).to_string();
        let (mut path, mut dir) = (path.to_string(), dir);
        for step in whole.split("::").skip(1) {
            let (at, _) = crate::macros::shapes::load_key(dir.as_deref(), &path, false);
            let text = module_text(&path, &at, site)?;
            use crate::heap_syn::{numbered, MACRO_FILES, SESSION_TEXTS};
            let file = numbered(MACRO_FILES, self.macro_files as usize + 1, SESSION_TEXTS).map_err(|why| FxError::at(site, why))?;
            self.macro_files += 1;
            self.load_sites.insert(file, (site, path.clone(), text.as_str().into()));
            #[cfg(debug_assertions)]
            fixpt_read::note_source(file, &path, text.as_str().into());
            let forms = crate::heap_syn::read_syn(&text, file, &mut self.interner).map_err(|e| self.in_loaded(FxError::at(e.span, e.message), file))?;
            let mut found = None;
            for f in &forms {
                if let Some((n, p)) = self.load_def_of(f)
                    && self.interner.name(n) == step
                {
                    found = p;
                }
            }
            let Some((p, _)) = found else {
                return Err(FxError::at(site, format!("`{whole}`: `{path}` defines no `{step}` as `(load-module \"path\")` or an instance of one, `((load-module \"path\") arg …)`, which `import-with-syntax` of a path reads the macros of")));
            };
            dir = at.parent().map(|d| d.to_path_buf());
            path = p;
        }
        Ok((path, dir))
    }

    /// Notes a top-level `(define name (load-module "path"))`, the file
    /// `import-with-syntax` of `name` reads; any other definition of `name`
    /// forgets it.
    fn note_load_def(&mut self, form: &Syn) {
        match self.load_def_of(form) {
            Some((name, Some(p))) => {
                self.load_defs.insert(name, p);
            }
            Some((name, None)) => {
                self.load_defs.remove(&name);
            }
            None => {}
        }
    }

    /// The file `lib` names in a module file, of its loads `loads`, so
    /// far, for its `import-with-syntax`, `form`: one it loads, not an
    /// instance of one with module parameters, whose macros a module file
    /// cannot import (step 4 (c): its values' `include` would be of an
    /// item, which a module's `include` is made before).
    fn load_in_file(&self, form: &Syn, lib: Sym, loads: &fixpt_hash::HashMap<Sym, (String, bool)>) -> R<String> {
        match loads.get(&lib) {
            Some((p, false)) => Ok(p.clone()),
            Some((_, true)) => Err(FxError::at(form.span(), format!("`{}` is an instance of a file with module parameters: a module file cannot import its macros, not yet", self.interner.name(lib)))),
            None => Err(FxError::at(form.span(), format!("`import-with-syntax` takes a name defined as `(load-module \"path\")`, and `{}` is not one", self.interner.name(lib)))),
        }
    }

    /// The name a `define` defines, if `form` is one, with its file's path
    /// if it is `(define name (load-module "path"))`, or an instance of
    /// the file, `(define name ((load-module "path") arg …))` or `(define
    /// name ((proj (load-module "path") arg …)))`
    /// (`binding-shapes.md`, step 4 (c)), with whether it is.
    fn load_def_of(&self, form: &Syn) -> Option<(Sym, Option<(String, bool)>)> {
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default();
        if items.first().and_then(|h| h.sym()).is_none_or(|h| self.interner.name(h) != "define") {
            return None;
        }
        let name = items.get(1).and_then(|n| n.sym())?;
        let loaded = |init: &Syn| match init.list().as_deref() {
            Some([h, p]) if h.sym().is_some_and(|h| self.interner.name(h) == "load-module") => match &p.view() {
                V::Str(s) => Some(s.clone()),
                _ => None,
            },
            _ => None,
        };
        let path = items.last().and_then(|init| match loaded(init) {
            Some(p) => Some((p, false)),
            None => match init.list().as_deref() {
                Some([applied]) if let Some([h, m, ..]) = applied.list().as_deref()
                    && h.sym().is_some_and(|h| self.interner.name(h) == "proj") => loaded(m).map(|p| (p, true)),
                // `((load-module "path") arg …)`, the file applied.
                Some([m, ..]) => loaded(m).map(|p| (p, true)),
                _ => None,
            },
        });
        Some((name, path.filter(|_| items.len() <= 4)))
    }

    /// The macros of the file `lib` names (`(define lib (load-module
    /// "path"))`) defined, each as the file means it (`Macros::define_file`;
    /// `typed-macros.md`, "Decided: macros come with a file").
    /// Of the macros it gives, those `filter` takes (`(only name …)` or
    /// `(except name …)`) are defined by their names; the names of all
    /// those it gives are returned.
    #[allow(clippy::type_complexity)]
    fn import_file_macros(&mut self, form: &Syn, lib: Sym, filter: Option<&(bool, Vec<(Sym, Span)>)>) -> R<fixpt_hash::HashSet<Sym>> {
        let usage = "`import-with-syntax` takes a name defined as `(load-module \"path\")`";
        // A path, `env::m`: its file found through the definitions of the
        // file its first name loads, an instance's macros.
        let root = crate::macros::path_root(lib, &self.interner);
        let Some((path, instance)) = self.load_defs.get(&root).cloned() else {
            return Err(FxError::at(form.span(), format!("{usage}, and `{}` is not one", self.interner.name(root))));
        };
        let (path, dir, instance) = if root != lib {
            let (p, d) = self.path_file(form.span(), lib, &path, self.base_dir.clone())?;
            (p, d, true)
        } else {
            (path, self.base_dir.clone(), instance)
        };
        let file = self.file_macros_at(form.span(), &path, dir, instance)?;
        let instance = instance.then_some(lib);
        let taken = |n: Sym| filter.is_none_or(|(only, names)| names.iter().any(|(m, _)| *m == n) == *only);
        let r = self.syn(|c| {
            let mut defined = std::mem::take(&mut c.macros);
            let mut interner = std::mem::take(&mut c.interner);
            let r = {
                let is_standard = |s: Sym| c.standard_type(s).is_some();
                defined.define_file(&file, instance, &is_standard, &taken, crate::heap_syn::at_of(form.span()), &mut interner)
            };
            c.macros = defined;
            c.interner = interner;
            r
        });
        let given = r.map_err(|e| self.in_any_loaded(e))?;
        Ok(given.into_iter().map(|(n, _)| n).collect())
    }

    /// Error `e`, said where the file it is in is loaded, if it is in one
    /// (`in_loaded`).
    fn in_any_loaded(&self, e: FxError) -> FxError {
        let file = e.span.file;
        if self.load_sites.contains_key(&file) { self.in_loaded(e, file) } else { e }
    }

    /// What `import-with-syntax` reads of the file at `path`, from `dir`,
    /// a load of it at `site` (`crate::macros::FileMacros`): its macros,
    /// hidden or not, its phase-1 forms, the files its own
    /// `import-with-syntax`es read (of names it defines by `load-module`
    /// before them, from its directory), and its top-level uses, which may
    /// make macros (`TODO.md` §287), in order; and what its module shows,
    /// its definitions not hidden, as a module file's are read.
    fn file_macros_at(&mut self, site: Span, path: &str, dir: Option<std::path::PathBuf>, instance: bool) -> R<Rc<crate::macros::FileMacros>> {
        use crate::macros::FileEntry;
        let (at, key) = crate::macros::shapes::load_key(dir.as_deref(), path, false);
        if !instance && crate::parse::takes_parameters_at(&at, path) {
            return Err(FxError::at(site, format!("`{path}` takes module parameters: import the macros of an instance of it, `(define name ((proj (load-module \"{path}\") arg …)))`")));
        }
        let text = module_text(path, &at, site)?;
        use crate::heap_syn::{numbered, MACRO_FILES, SESSION_TEXTS};
        let file = numbered(MACRO_FILES, self.macro_files as usize + 1, SESSION_TEXTS).map_err(|why| FxError::at(site, why))?;
        self.macro_files += 1;
        self.load_sites.insert(file, (site, path.to_string(), text.as_str().into()));
        #[cfg(debug_assertions)]
        fixpt_read::note_source(file, path, text.as_str().into());
        let read = crate::heap_syn::read_syn(&text, file, &mut self.interner);
        let forms = read.map_err(|e| self.in_loaded(FxError::at(e.span, e.message), file))?;
        let sub = at.parent().map(|d| d.to_path_buf());
        let (mut entries, mut shown) = (Vec::new(), Vec::new());
        let mut loads: fixpt_hash::HashMap<Sym, (String, bool)> = fixpt_hash::HashMap::default();
        let r = (|| -> R<()> {
            for f in forms {
                let listed = f.list();
                let head = listed.as_deref().and_then(|l| l.first()).and_then(|h| h.sym()).map(|h| self.interner.name(h).to_string());
                let hidden = head.as_deref() == Some("hide");
                let items: Vec<Syn> = if hidden { listed.as_deref().unwrap_or_default()[1..].to_vec() } else { vec![f] };
                for x in items {
                    let h = x.head_sym().map(|h| self.interner.name(h).to_string());
                    if let Some((n, p)) = self.load_def_of(&x) {
                        match p {
                            Some(p) => loads.insert(n, p),
                            None => loads.remove(&n),
                        };
                    }
                    if let Some((lib, filter)) = self.import_with_syntax(&x)? {
                        let p = self.load_in_file(&x, lib, &loads)?;
                        let lib = self.file_macros_at(x.span(), &p, sub.clone(), false)?;
                        let filter = filter.map(|(only, names)| (only, names.into_iter().map(|(n, _)| n).collect()));
                        entries.push(FileEntry::Import(lib, filter, hidden));
                        continue;
                    }
                    // Its phase-1 forms too, in order among them, for its macros.
                    if h.as_deref() == Some("begin-for-syntax") || syntax_names(&x, &self.interner).is_some() {
                        entries.push(FileEntry::Syntax(x, hidden));
                        continue;
                    }
                    entries.push(FileEntry::Use(x, hidden));
                    if !hidden {
                        if self.expand_generative(&x, &mut shown)? {
                            continue;
                        }
                        self.expand_datatype(x, &mut shown)?;
                    }
                }
            }
            Ok(())
        })();
        r.map_err(|e| self.in_loaded(e, file))?;
        let (values, types) = self.names_shown(&shown);
        // Its frame, as the checker made it where the file's shape was found.
        self.file_shapes_of(vec![(path.to_string(), false)], dir);
        let frame = crate::syn::frame_of(&at, &text).and_then(|f| crate::macros::shapes::frame_names(&f)).map(|(n, vals, descs)| {
            let mut set = |xs: Vec<String>| xs.iter().map(|k| self.interner.intern(k)).collect::<fixpt_hash::HashSet<Sym>>();
            let (values, descs) = (set(vals), set(descs));
            Rc::new(crate::macros::FrameOf { name: self.interner.intern(&n), values, descs })
        });
        let shared = self.interner.intern(&format!("§shared:{key}"));
        let text: std::sync::Arc<str> = text.as_str().into();
        Ok(Rc::new(crate::macros::FileMacros { shared, values, types, frame, prefix: crate::macros::file_prefix(&key, true), key, text, entries }))
    }

    /// The values and the types and effects `forms` define, a module
    /// file's top-level forms expanded as they are read: what its module
    /// shows. An `include`'s are known only once it is checked: none.
    fn names_shown(&self, forms: &[Syn]) -> (fixpt_hash::HashSet<Sym>, fixpt_hash::HashSet<Sym>) {
        let (mut values, mut types) = (fixpt_hash::HashSet::default(), fixpt_hash::HashSet::default());
        let named = |s: &Syn| s.sym().or_else(|| s.list().as_deref().and_then(|l| l.first()).and_then(|h| h.sym()));
        for f in forms {
            let listed = f.list();
            let items = listed.as_deref().unwrap_or_default();
            let head = items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h));
            match head {
                Some("define" | "define*") => values.extend(items.get(1).and_then(named)),
                Some("define-rec") => values.extend(items.iter().skip(1).filter_map(|b| b.list().as_deref().and_then(|l| l.first()).and_then(|n| n.sym()))),
                Some("define-type" | "define-effect" | "define-generative") => types.extend(items.get(1).and_then(named)),
                _ => {}
            }
        }
        (values, types)
    }

    /// The macros defined now, to put back (`macros_put_back`) after reading
    /// what must leave none defined: the REPL's reading as one types.
    pub fn macros_kept(&self) -> crate::macros::Macros {
        self.macros.clone()
    }

    /// No macros, in this checker's syntax's heap: what is read under them
    /// is that heap's, as what is read under the macros put back after.
    pub fn macros_none(&self) -> crate::macros::Macros {
        let mut none = crate::macros::Macros::default();
        none.withs.world = self.macros.withs.world.clone();
        none
    }

    pub fn macros_put_back(&mut self, kept: crate::macros::Macros) {
        self.macros = kept;
    }

    /// A macro, defined at `at`, of `n`, a global's name: refused.
    fn macro_over_global(interner: &fixpt_read::Interner, n: Sym, at: Span) -> FxError {
        FxError::at(at, format!("`{}` is defined already: a macro may not take its name", interner.name(n)))
    }

    /// The kernel's words `form` writes that its top level defines before
    /// it: the program's globals (not the standard environment's), or a
    /// form of `before`, those read before it and not checked yet
    /// (`Withs::top_words`, `TODO.md` §341, 2).
    /// The files forms `syns` load, each form as the checker reads it, its
    /// kernel's words and the standard names files built in give written as
    /// `top_syn` writes them (`Macros::kernel_heads_written`), the forms
    /// before it and the session's globals defining: a free `send` loads
    /// the scheduler, a bound one nothing (`TODO.md` §341, 3).
    pub(crate) fn loads_scanned(&mut self, syns: &[Syn], out: &mut Vec<crate::syn::Load>) {
        for (k, s) in syns.iter().enumerate() {
            let words = self.top_words_of(s, &syns[..k]);
            let was = std::mem::replace(&mut self.macros.withs.top_words, words);
            let read = self.macros.kernel_heads_written(s, &mut self.interner).unwrap_or(*s);
            self.macros.withs.top_words = was;
            crate::syn::load_modules_in(&[read], &self.interner, out);
        }
    }

    pub(crate) fn top_words_of(&self, form: &Syn, before: &[Syn]) -> fixpt_hash::HashSet<Sym> {
        let mut seen = crate::macros::words_written(form, &self.interner).0;
        seen.extend(crate::macros::bound_standards_written(form, &self.interner));
        if seen.is_empty() {
            return seen;
        }
        let earlier = |w: Sym| before.iter().any(|f| self.defined_names_syn(f).contains(&w));
        seen.into_iter().filter(|w| self.global_type(*w).is_some() || earlier(*w)).collect()
    }

    /// `form`, a `(define-syntax …)`, defined, and the checks of its
    /// templates, once, there, expanded (`Macros::template_checks`); or
    /// `form` with the uses of the macros defined in it expanded
    /// (`crate::macros`).
    fn macro_expanded(&mut self, form: Syn, before: &[Syn]) -> R<Vec<Syn>> {
        let names = syntax_names(&form, &self.interner);
        let defines = names.is_some();
        for (n, _) in names.unwrap_or_default() {
            if self.global_type(n).is_some() {
                return Err(Self::macro_over_global(&self.interner, n, form.span()));
            }
        }
        self.macros.withs.top_words = self.top_words_of(&form, before);
        let given = self.given_globals(&form);
        // A use in what a module opens gives: the forms before it shaped,
        // as their check will shape them (`TODO.md` §341, 5).
        let ahead = crate::macros::opens_macro_heads(&self.macros, &form, &self.interner, false);
        if ahead {
            self.shapes_ahead(before);
        }
        self.syn(|c| {
        let mut macros = std::mem::take(&mut c.macros);
        // What the modules it opens give, read where a use's head is.
        let was = macros.withs.given.replace(given);
        let dir = macros.shapes_dir_set(c.base_dir.clone());
        if ahead {
            macros.ahead_swapped();
        }
        let mut interner = std::mem::take(&mut c.interner);
        let r = if defines && macros.shape_defined(&form, &interner).is_some() {
            Ok(Vec::new())
        } else if defines {
            macros.define(&form, &mut interner).and_then(|ns| {
                let mut out = Vec::new();
                for n in ns {
                    for t in macros.template_checks(n, &mut interner)? {
                        let e = macros.expand(&t, &mut interner)?;
                        out.push(macros.aliases_resolved(&e, &mut interner)?);
                    }
                }
                Ok(out)
            })
        } else {
            // Each shape a name stands for written in where a value supplies
            // its types (`Macros::sealed_written`): what is expanded is
            // what a driver hands the checker written in FX-26.
            // And each alias it leaves free the name it stands for
            // (`Macros::aliases_resolved`).
            macros.expand_top(&form, &mut interner).and_then(|fs| {
                fs.iter().map(|f| macros.sealed_written(f, &mut interner).and_then(|f| macros.aliases_resolved(&f, &mut interner))).collect()
            })
        };
        // A macro its expansion defined, of a global's name, one before or
        // one the forms before it in the program define: refused there, as
        // the expander written in FX-26 refuses it, which expands a form
        // only once those before it are read.
        let made = std::mem::take(&mut macros.withs.made_syntax);
        macros.withs.given = was;
        macros.shapes_dir_set(dir);
        if ahead {
            macros.ahead_swapped();
        }
        c.macros = macros;
        c.interner = interner;
        let earlier = |c: &Self, n: Sym| before.iter().any(|f| c.defined_names_syn(f).contains(&n));
        let r = r.and_then(|out| match made.iter().find(|(n, ..)| c.global_type(*n).is_some() || earlier(c, *n)) {
            Some((n, ..)) => Err(Self::macro_over_global(&c.interner, *n, form.span())),
            None => Ok(out),
        });
        if r.is_err() {
            c.macros.made_undone(made);
        }
        r
        })
    }

    /// `(import m item …)`: what module `m` gives, by name, defined here,
    /// each as it is there (as R7RS's `(import (only m …))`, but of a module
    /// bound to a variable, wherever a definition may be): a value `x`,
    /// `(define x (with m x))`; each of `(type t …)`, `(define-type t
    /// (select m t))`; each of `(effect e …)`, `(define-effect e (select m
    /// e))`. Types and effects marked, as it is expanded as it is read,
    /// as `define-datatype` is, before any type is known; each form at its
    /// name. As `parser.fx`'s `expand-import`.
    fn expand_import(&mut self, form: &Syn, out: &mut Vec<Syn>) -> R<()> {
        let usage = "`(import module name … (type name …) (effect name …))`";
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default();
        let Some((m, names)) = items.get(1..).and_then(|r| r.split_first()) else {
            return Err(FxError::at(form.span(), usage));
        };
        if m.sym().is_none() {
            return Err(FxError::at(m.span(), format!("{usage}: the module, named by a variable")));
        }
        let mut one = |c: &mut Self, define: &str, wrap: &str, n: &Syn| -> R<()> {
            if n.sym().is_none() {
                return Err(FxError::at(n.span(), format!("{usage}: a name")));
            }
            let sp = n.span();
            let sym = |c: &mut Self, s: &str| Syn::named(sp, s, &mut c.interner);
            let got = Syn::lst(sp, vec![sym(c, wrap), m.clone(), n.clone()]);
            out.push(Syn::lst(sp, vec![sym(c, define), n.clone(), got]));
            Ok(())
        };
        for n in names {
            match n.list().as_deref() {
                Some([h, ns @ ..]) if h.sym().is_some_and(|h| matches!(self.interner.name(h), "type" | "effect")) => {
                    let define = if self.interner.name(h.sym().expect("a symbol")) == "type" { "define-type" } else { "define-effect" };
                    for t in ns {
                        one(self, define, "select", t)?;
                    }
                }
                _ => one(self, "define", "with", n)?,
            }
        }
        Ok(())
    }

    /// `(define-generative head rep)`: the form itself, which the checker
    /// alone reads, and its two conversions, each the identity:
    /// `(define seal (poly (param …) (subr pure (rep) (name p …))) (lambda (x) x))`
    /// and `unseal` the other way, named as the form names them
    /// (`Checker::generative_parts`). `false` if `form` is something else.
    fn expand_generative(&mut self, form: &Syn, out: &mut Vec<Syn>) -> R<bool> {
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default();
        if items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h)) != Some("define-generative") {
            return Ok(false);
        }
        let span = form.span();
        let usage = "`(define-generative name type)` or `(define-generative (name (param kind) …) type)`";
        let (head, rep, up, down) = self.generative_parts(items, span)?;
        let (head, rep) = (&head, &rep);
        let listed = head.list();
        let (name, params) = match listed.as_deref() {
            Some([n, ps @ ..]) => (n.clone(), Some(ps.to_vec())),
            _ => (head.clone(), None),
        };
        if name.sym().is_none() {
            return Err(FxError::at(span, usage));
        }
        let mut sym = |s: &str| Syn::named(span, s, &mut self.interner);
        let list = |items: Vec<Syn>| {
            if items.is_empty() { Syn::nil(span) } else { Syn::lst(span, items) }
        };
        let (define, poly, subr, pure, lambda, x) = (sym("define"), sym("poly"), sym("subr"), sym("pure"), sym("lambda"), sym("x"));
        // The binders, variance left out, and the type as it is used.
        let (binders, used) = match &params {
            Some(ps) => {
                let mut bs = Vec::new();
                let mut u = vec![name.clone()];
                for p in ps {
                    match p.list().as_deref() {
                        Some([pn, k, ..]) => {
                            bs.push(list(vec![pn.clone(), k.clone()]));
                            u.push(pn.clone());
                        }
                        _ => return Err(FxError::at(p.span(), "a parameter is `(name kind)`, `(name kind +)` or `(name kind -)`")),
                    }
                }
                (Some(bs), list(u))
            }
            None => (None, name.clone()),
        };
        let conv = |from: &Syn, to: &Syn| {
            let t = list(vec![subr.clone(), pure.clone(), list(vec![from.clone()]), to.clone()]);
            match &binders {
                Some(bs) => list(vec![poly.clone(), list(bs.clone()), t]),
                None => t,
            }
        };
        let identity = list(vec![lambda.clone(), list(vec![x.clone()]), x.clone()]);
        out.push(form.clone());
        out.push(list(vec![define.clone(), up, conv(rep, &used), identity.clone()]));
        out.push(list(vec![define, down, conv(&used, rep), identity]));
        Ok(true)
    }

    /// FX-91's `(define-datatype name (tag type …) …)`: a sum of products,
    /// each variant's members labelled from 1, and a constructor per tag,
    /// `(tag e …)`. Taken apart with `tagcase`, whose arm `(tag (x …) body)`
    /// names the members. Expanded as it is read, into the forms it stands
    /// for, so every way of running a program sees them.
    ///
    /// `(define-datatype (name (param kind) …) …)` has parameters: a type
    /// family, which its variants may mention with the same parameters, and
    /// constructors polymorphic in them.
    pub(crate) fn expand_datatype(&mut self, form: Syn, out: &mut Vec<Syn>) -> R<()> {
        let listed = form.list();
        let head = listed.as_deref().and_then(|items| items.first()?.sym());
        match head.map(|h| self.interner.name(h)) {
            Some("import") => return self.expand_import(&form, out),
            Some("define-datatype") => {}
            _ => {
                out.push(form);
                return Ok(());
            }
        }
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default().to_vec();
        let span = form.span();
        let [_, name, variants @ ..] = &items[..] else {
            return Err(FxError::at(span, "`(define-datatype name (tag type …) …)`"));
        };
        // The name, and the parameters, if it has any: `(name (param kind) …)`.
        let listed = name.list();
        let (name, family) = match listed.as_deref() {
            Some([n, ps @ ..]) if n.sym().is_some() => (n.clone(), Some(ps.to_vec())),
            _ => (name.clone(), None),
        };
        let name = &name;
        if name.sym().is_none() || variants.is_empty() {
            return Err(FxError::at(span, "`(define-datatype name (tag type …) …)`"));
        }
        // What the type is called where it is used: `name`, or `(name param …)`.
        let mut used = name.clone();
        if let Some(ps) = &family {
            let mut u = vec![name.clone()];
            for p in ps {
                match p.list().as_deref() {
                    Some([n, _]) if n.sym().is_some() => u.push(n.clone()),
                    _ => return Err(FxError::at(p.span(), "a parameter is `(name kind)`")),
                }
            }
            used = Syn::lst(span, u);
        }
        let mut sym = |s: &str| Syn::named(span, s, &mut self.interner);
        let (define_type, define, sumof, productof, subr, pure, lambda, sum, product, poly) = (
            sym("define-type"),
            sym("define"),
            sym("sumof"),
            sym("productof"),
            sym("subr"),
            sym("pure"),
            sym("lambda"),
            sym("sum"),
            sym("product"),
            sym("poly"),
        );
        let int = |n: usize| Syn::datum(span, V::Number(fixpt_read::Num::Int(n as i64)));
        let list = |items: Vec<Syn>| {
            if items.is_empty() { Syn::nil(span) } else { Syn::lst(span, items) }
        };
        let mut arms = vec![sumof];
        let mut ctors = Vec::new();
        for v in variants {
            let listed = v.list();
            let mut parts = listed.as_deref().unwrap_or_default().to_vec();
            // A tag written as a keyword, `(#:circle int)`, is its name: the
            // same label, and the constructor `circle`.
            if let Some(V::Keyword(k)) = parts.first().map(|t| t.view()) {
                parts[0] = Syn::symbol(parts[0].at(), k, &self.interner);
            }
            let Some((tag, members)) = parts.split_first().filter(|(t, _)| t.sym().is_some()) else {
                return Err(FxError::at(v.span(), "a variant is `(tag type …)` or `(#:tag type …)`"));
            };
            // `(define-datatype var (oneof symbol pat))` is one variant,
            // `oneof`, not the type `(oneof symbol pat)` (`TODO.md` §190).
            let t = self.interner.name(tag.sym().unwrap()).to_string();
            if crate::parse::TYPE_FORMS.contains(&t.as_str()) {
                let n = self.interner.name(name.sym().unwrap());
                return Err(FxError::at(v.span(), crate::parse::variant_type_form(&t, n)));
            }
            let mut prod = vec![productof.clone()];
            let mut params = Vec::new();
            let mut fields = vec![product.clone()];
            for (i, m) in members.iter().enumerate() {
                prod.push(list(vec![int(i + 1), m.clone()]));
                let x = Syn::named(span, &format!("%x{}", i + 1), &mut self.interner);
                params.push(x.clone());
                fields.push(list(vec![int(i + 1), x]));
            }
            arms.push(list(vec![tag.clone(), list(prod)]));
            let mut ty = list(vec![subr.clone(), pure.clone(), list(members.to_vec()), used.clone()]);
            if let Some(ps) = &family {
                ty = list(vec![poly.clone(), list(ps.clone()), ty]);
            }
            // At its variant: no two constructors' bodies at one place, as
            // the compilers tell lambdas apart by where their bodies are.
            let body = Syn::lst(v.span(), vec![sum.clone(), tag.clone(), list(fields)]);
            ctors.push(list(vec![define.clone(), tag.clone(), ty, list(vec![lambda.clone(), list(params), body])]));
        }
        let head = match &family {
            Some(ps) => {
                let mut h = vec![name.clone()];
                h.extend(ps.iter().cloned());
                list(h)
            }
            None => name.clone(),
        };
        out.push(list(vec![define_type, head, list(arms)]));
        out.extend(ctors);
        Ok(())
    }

    /// Check one top-level form, keeping what it defines.
    pub(crate) fn top_syn(&mut self, form: &Syn) -> R<Top> {
        // Its phase (`TODO.md` §252).
        let _phase = fixpt_memmgmt::phases::enter("rust-front");
        self.top_names_bindable(form)?;
        // Where the top level ends as it begins: past it, what the form
        // binds (`toplevel_hidden`).
        let outer = self.form_began.replace((self.env.len(), self.dscope.len()));
        // Its shapes written in, on the syntax the expander reads, made of
        // `form` once and back once (`docs/research/heap-syntax.md`).
        self.macros.withs.top_words = self.top_words_of(form, &[]);
        let given = self.given_globals(form);
        let made = (|| -> R<(Syn, Option<Syn>)> {
            let mut interner = std::mem::take(&mut self.interner);
            // Each list a kernel's word heads that a binder around it binds,
            // the program defines, or a module opened around it gives, an
            // application (`TODO.md` §341, 1, 2, 5).
            let was = self.macros.withs.given.replace(given);
            let dir = self.macros.shapes_dir_set(self.base_dir.clone());
            let form = self.macros.kernel_heads_written(form, &mut interner);
            self.macros.shapes_dir_set(dir);
            self.macros.withs.given = was;
            let sealed = form.and_then(|form| self.macros.sealed_written(&form, &mut interner));
            self.interner = interner;
            let sealed = sealed?;
            let shaped = self.shapes_written_syn(sealed, true);
            let noted = self.macros.shapes_seen().is_some().then_some(sealed);
            Ok((shaped, noted))
        })();
        let (shaped, noted) = match made {
            Ok(m) => m,
            Err(e) => {
                self.form_began = outer;
                return Err(e);
            }
        };
        if let Some(form) = &noted {
            self.shapes_noted(form, &shaped);
        }
        let r = self.top_here(&shaped);
        self.form_began = outer;
        r
    }

    /// Form `form` and `shaped`, it with its shapes written, noted
    /// (`keep_shapes_seen`); out of line, as `top`'s frame is small.
    #[inline(never)]
    fn shapes_noted(&mut self, form: &Syn, shaped: &Syn) {
        let seen = (form.written(&self.interner), shaped.written(&self.interner));
        if let Some(s) = self.macros.shapes_seen() {
            s.push(seen);
        }
    }

    /// Form `form` with each shape a name stands for written, and each
    /// `define` of a shape's type made a `the` of it (`Macros::sealed_written`).
    pub(crate) fn sealed_written(&mut self, form: &Syn) -> R<Syn> {
        let mut interner = std::mem::take(&mut self.interner);
        let r = self.macros.sealed_written(form, &mut interner);
        self.interner = interner;
        r
    }

    /// From here on, each top-level form noted as it was before and after
    /// its shapes were written (`shapes_written`), written: for holding the
    /// two expanders' records to one another (`tests/scopes.rs`). A form
    /// declared ahead, which is not shaped, with none after
    /// (`compare::check_with_rust_checker`).
    pub fn keep_shapes_seen(&mut self) {
        *self.macros.shapes_seen() = Some(Vec::new());
    }

    /// The forms noted since `keep_shapes_seen`, taken.
    pub fn shapes_seen(&mut self) -> Vec<(String, String)> {
        self.macros.shapes_seen().take().unwrap_or_default()
    }

    /// Form `f`, declared ahead, noted with no shapes written, if forms are
    /// noted (`keep_shapes_seen`).
    pub(crate) fn declared_noted(&mut self, f: &Syn) {
        if self.macros.shapes_seen().is_some() {
            let seen = (f.written(&self.interner), String::new());
            self.macros.shapes_seen().as_mut().expect("kept").push(seen);
        }
    }

    /// `top` of `form` as it is, its shapes not written again: for a test
    /// of what the checkers make of a shape that is wrong.
    #[cfg(test)]
    pub(crate) fn top_as_shaped(&mut self, form: &Form) -> R<Top> {
        let outer = self.form_began.replace((self.env.len(), self.dscope.len()));
        let r = self.syn(|c| c.top_here(&form.get()));
        self.form_began = outer;
        r
    }

    /// [`Checker::top_in_scope`] of `form`, the regions it makes up named
    /// by the definition it is, if one, each counted from one
    /// ([`Checker::fresh_region_named`], TODO §305).
    fn top_here(&mut self, form: &Syn) -> R<Top> {
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default();
        let head = items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h));
        let name = match head {
            Some("define" | "define*") => items.get(1).and_then(|n| n.sym()),
            Some("define-rec") => items.get(1).and_then(|b| b.list()).and_then(|l| l.first().and_then(|n| n.sym())),
            _ => None,
        };
        let scope = name.map(|n| self.interner.name(n).to_string());
        let outer = (std::mem::replace(&mut self.fresh_scope, scope), std::mem::replace(&mut self.fresh_regions, 0));
        let r = self.top_in_scope(form);
        (self.fresh_scope, self.fresh_regions) = outer;
        r
    }

    fn top_in_scope(&mut self, form: &Syn) -> R<Top> {
        // The files its types name, loaded first (`type_loads`).
        self.type_loads(form)?;
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default();
        let head = items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h));
        match head {
            Some("define" | "define*" | "define-rec") => {
                let mark = self.mark();
                let top = match head {
                    Some("define") => self.sharing(items, |c| c.define(form.span(), items, false)),
                    Some("define*") => self.sharing(items, |c| c.define(form.span(), items, true)),
                    _ => self.define_rec(form.span(), items),
                }?;
                if let Err(e) = self.no_reaching_itself(&top, form.span()).and_then(|()| self.relied_defined(&top, form.span())) {
                    self.rollback(mark);
                    return Err(e);
                }
                Ok(top)
            }
            Some("define-syscall" | "define-optional-syscall") => self.define_syscall(form, items, head == Some("define-syscall")),
            Some("define-effect") => {
                let [_, name, def] = items else {
                    return Err(FxError::at(form.span(), "`(define-effect name effect)`"));
                };
                let name = self.binder_name(name)?;
                let effect = self.parse_effect(def)?;
                self.dscope.push((name, crate::parse::DScope::Eff(effect.clone())));
                Ok(Top::DefineEffect { name, effect })
            }
            Some("define-convention") => {
                let [_, name, clauses @ ..] = items else {
                    return Err(FxError::at(form.span(), "`(define-convention name clause …)`"));
                };
                let name = self.binder_name(name)?;
                let held = crate::convention::check(form.span(), clauses, &|s| self.interner.name(s).to_string())?;
                let d = crate::parse::DScope::ConvVal(if held { crate::ast::Conv::Held } else { crate::ast::Conv::Native });
                self.dscope.push((name, d));
                Ok(Top::DefineConvention { name })
            }
            Some("define-generative") => {
                let (head, rep, seal, unseal, via_rep, show) = self.generative_parts_via(items, form.span())?;
                let name = self.define_generative(&head, &rep)?;
                if let Some(s) = show {
                    let g = self.generatives.len() - 1;
                    if !self.generatives[g].params.is_empty() {
                        return Err(FxError::at(form.span(), crate::parse::SHOW_TYPE_ONLY));
                    }
                    self.generatives[g].show = Some(s);
                }
                if via_rep {
                    self.generative_via_rep(form.span())?;
                }
                // Only its own conversions, which follow, see inside it.
                let which = crate::ast::last_id(self.generatives.len(), "generative types");
                let (seal, unseal) = (seal.sym().expect("a name"), unseal.sym().expect("a name"));
                self.inside.push((seal, which));
                self.inside.push((unseal, which));
                Ok(Top::DefineGenerative { name, seal, unseal })
            }
            Some("define-type") => {
                let [_, name, def] = items else {
                    return Err(FxError::at(form.span(), "`(define-type name type)`"));
                };
                if let Some([n, params @ ..]) = name.list().as_deref() {
                    let n = self.binder_name(n)?;
                    let params = Syn::lst(name.span(), params.to_vec());
                    self.define_type_family(n, &params, crate::parse::FamilyBody::Kept(crate::heap_syn::Kept::new(*def)))?;
                    return Ok(Top::DefineTypeFamily { name: n });
                }
                // `(define-type name (dlambda …))`: a name for a description
                // function (`crate::kinds`).
                if def.list().as_deref().and_then(|d| d.first()).and_then(|h| h.sym()).is_some_and(|h| self.interner.name(h) == "dlambda") {
                    let n = self.binder_name(name)?;
                    let f = self.parse_fun(def, None)?;
                    self.dscope.push((n, crate::parse::DScope::Fun(f)));
                    return Ok(Top::DefineTypeFamily { name: n });
                }
                let name = self.binder_name(name)?;
                let ty = self.define_type(name, def, form.span())?;
                Ok(Top::DefineType { name, ty })
            }
            _ => {
                let e = self.parse_exp_syn(form)?;
                let (ty, effect) = self.synth(e)?;
                Ok(Top::Exp(Checked { ty, effect, exp: e }))
            }
        }
    }

    /// Put the binders of every `poly` at the top of `t` in scope for parsing:
    /// a definition's signature's, in what it is defined as, at a program's
    /// top level and in a module (`parse_signed`).
    pub(crate) fn bind_signature(&mut self, t: TyId) {
        let mut t = self.arena.resolve(t);
        while let crate::ast::Ty::Poly { binders, body } = self.arena.get(t).clone() {
            for (v, k) in binders {
                let name = self.arena.dvar_name(v);
                self.dscope.push((name, crate::parse::DScope::Var(v, k)));
            }
            t = self.arena.resolve(body);
        }
    }

    fn binder_name(&self, s: &Syn) -> R<Sym> {
        s.sym().ok_or_else(|| FxError::at(s.span(), "expected a name"))
    }

    /// `(define name type init)`, or `(define name init)`. With `infer`,
    /// `(define* name type lambda)`: the globals the procedure reads, which
    /// its type leaves out, are found, precisely, and put in its type's
    /// latent effect.
    /// A definition, which if of a hidden global, `§shared:` and a file's
    /// key (`parse_load`'s, or one the session gives alone), makes every
    /// later load of that key that global.
    fn sharing(&mut self, items: &[Syn], f: impl FnOnce(&mut Self) -> R<Top>) -> R<Top> {
        let name = items.get(1).and_then(|n| n.sym());
        let key = name.and_then(|n| self.interner.name(n).strip_prefix("§shared:").map(str::to_string));
        let r = f(self);
        if let (Ok(_), Some(key)) = (&r, key) {
            let name = name.expect("named");
            self.shared_loads.insert(key, name);
            self.shared_globals.insert(name);
        }
        r
    }

    fn define(&mut self, span: Span, items: &[Syn], infer: bool) -> R<Top> {
        match items {
            [_, name, ty, init] => {
                let name = self.binder_name(name)?;
                self.pending_lemma = None;
                let written = ty;
                // `(->* (param …) result)`: its effect found from its body.
                let star = self.written_arrow_star(ty);
                if star && infer {
                    return Err(FxError::at(written.span(), "`define*` and `->*` each find what a procedure does: write one"));
                }
                self.arrow_star = star;
                let ty = self.parse_type_syn(ty)?;
                let ty = self.resolve_selects(ty, written.span())?;
                // Checked as though it said it read any globals; what it
                // reads is then taken from its body.
                let declared = ty;
                let ty = match infer {
                    false => ty,
                    true => self.with_latent(ty, &Effect::atom(crate::ast::Atom::Read(crate::ast::Region::Globals))).ok_or_else(|| {
                        FxError::at(written.span(), "`define*` finds what a procedure reads: its type is a `subr`")
                    })?,
                };
                // A `proves` type: a lemma, once the body proves it.
                let lemma = self.pending_lemma.take();
                // A signature's binders are in scope in the definition, which
                // is checked against it: `(define id (poly ((t type)) …)
                // (lambda ((x t)) x))` means what a `plambda` would.
                let depth = self.dscope.len();
                self.bind_signature(ty);
                let e = self.parse_exp_syn(init);
                self.dscope.truncate(depth);
                let e = e?;
                if infer && !self.is_lambda(e) {
                    return Err(FxError::at(self.arena.span_of(e), "`define*` defines a procedure: a `lambda`"));
                }
                if star && !matches!(self.arena.exp_at(e), crate::ast::Exp::Lambda { .. }) {
                    return Err(FxError::at(self.arena.span_of(e), "`->*` finds a procedure's effect from its `lambda`: define it as one"));
                }
                // A lambda is in scope in itself, as a `letrec` binding is:
                // making it runs nothing, so nothing sees it unmade. With
                // `define*`, at its type as written: the globals it reads
                // are those of its body, its own name included if it calls
                // itself.
                let recursive = self.is_lambda(e);
                if recursive {
                    self.push_global(name, declared);
                    self.known.insert((name, self.env.len() - 1));
                }
                // A lambda whose every run ends needs no `spin`.
                let rdepth = self.recursive.len();
                let ends = if recursive { self.note_termination(&[(name, ty, e)]) } else { Ok(()) };
                // A generative type's own `up-` and `down-` see inside it.
                let inside = self.inside.iter().position(|(n, _)| *n == name).map(|i| self.inside.remove(i).1);
                if let Some(g) = inside {
                    self.transparent.push(g);
                }
                // With `->*`, the `lambda` is told its parameters and result
                // and its effect found, with a call of itself standing for
                // nothing more: that effect already holds what such a call
                // does, so it is the least the procedure can have.
                let mut lt = None;
                let checked = match star {
                    false => self.check_declared(name, ty, e),
                    true => self.arrow_star_latent(ty, e).map(|(t, latent)| {
                        lt = Some(t);
                        latent
                    }),
                };
                // With `define*`, the globals the body read, found, are its
                // type's; and it is checked again at that type, bound to it,
                // so that what is kept is a check at the type it has. That
                // check is the one that sees a call of the procedure itself
                // as recursion, so one that fails is the program's: a loop
                // with no `spin`, say.
                let (checked, ty) = match (infer || star, checked) {
                    (true, Ok(latent)) => {
                        let reads = if star { arrow_star_spins(name, latent) } else { self.globals_read_by(e) };
                        let found = self.with_latent(declared, &reads).expect("a subr");
                        let at = self.env.len() - 1;
                        self.env.set_ty(at, found);
                        self.recursive.truncate(rdepth);
                        self.note_ending(&[(name, found, e)], &ends);
                        // One that names not itself saw no placeholder.
                        let settled = lt.filter(|_| self.holes.is_none() && !self.free_vars(e).contains(&name));
                        let again = match settled {
                            Some(lt) => self.arrow_star_settled(e, lt, found),
                            None => self.check_declared(name, found, e),
                        };
                        let again = again.map_err(|err| {
                            let shown = self.show_ty(found);
                            let how = if star { "`->*`" } else { "`define*`" };
                            err.reworded(err.span, format!("{how} found `{}` to be a {shown}: {}", self.interner.name(name), err.message))
                        });
                        (again, found)
                    }
                    (_, c) => (c, ty),
                };
                if inside.is_some() {
                    self.transparent.pop();
                    self.conversions.push((name, ty));
                }
                self.recursive.truncate(rdepth);
                let checked = checked.and_then(|effect| match lemma {
                    Some(l) => {
                        self.check_proof(&l, name, e)?;
                        self.lemmas.push(crate::lemma::Lemma { by: Some((name, ty)), ..l });
                        Ok(effect)
                    }
                    None => Ok(effect),
                });
                match checked {
                    Ok(effect) => {
                        if !recursive {
                            self.push_global(name, ty);
                        }
                        // A list nothing writes: the compilers may make it
                        // once, if it is made of literals.
                        if matches!(self.arena.get(self.arena.resolve(ty)), crate::ast::Ty::Pair(_, _, Region::Frozen(..), _)) {
                            self.facts.frozen_defines.insert(e);
                        }
                        if let Some(t) = self.global_type(name) {
                            self.facts.defined.insert(e, t);
                        }
                        Ok(Top::Define { name, ty, effect, exp: e, typed: true, inferred: infer, recursive, assigns: false })
                    }
                    Err(err) => {
                        if recursive {
                            self.truncate_env(self.env.len() - 1);
                        }
                        Err(err)
                    }
                }
            }
            // `define*` is for a type written (TODO §309).
            [_, _, _] if infer => Err(FxError::at(span, "`(define* name type lambda)`: `define*` finds what a procedure reads, for a type written; with none written, `define` finds the whole type")),
            [_, name, init] => {
                let name = self.binder_name(name)?;
                let e = self.parse_exp_syn(init)?;
                let (ty, effect) = self.synth(e)?;
                if self.is_lambda(e) {
                    self.known.insert((name, self.env.len()));
                }
                // A path to a module keeps the path's types (`module_path_type`),
                // and is shown so.
                let ty = match self.module_path_type(e) {
                    Some((kept, at)) => {
                        let kept = self.kept_here(kept, at);
                        self.push_global_kept(name, kept);
                        kept
                    }
                    None => {
                        self.push_global(name, ty);
                        ty
                    }
                };
                if let Some(t) = self.global_type(name) {
                    self.facts.defined.insert(e, t);
                }
                Ok(Top::Define { name, ty, effect, exp: e, typed: false, inferred: false, recursive: false, assigns: false })
            }
            _ => Err(FxError::at(span, "`(define name type expression)` or `(define name expression)`")),
        }
    }

    /// The latent effect of `e`, a `lambda`, told the parameters and result
    /// of `ty`, a `subr` under any `poly`s, whose binders are in scope.
    pub(crate) fn arrow_star_latent(&mut self, ty: TyId, e: crate::ast::ExpId) -> R<(TyId, Effect)> {
        let t = self.under_polys(ty);
        let crate::ast::Ty::Subr { params, result, .. } = self.arena.get(t).clone() else { unreachable!("`->*` reads as a `subr`") };
        let spec = self.spec_of(t);
        let (lt, _) = self.synth_lambda_as(e, Some(&params), Some(result), spec)?;
        match self.arena.get(self.arena.resolve(lt)) {
            crate::ast::Ty::Subr { effect, .. } => Ok((lt, effect.clone())),
            _ => unreachable!("a `lambda`'s type"),
        }
    }

    /// `t` under any `poly`s.
    fn under_polys(&self, t: TyId) -> TyId {
        let mut t = self.arena.resolve(t);
        while let crate::ast::Ty::Poly { body, .. } = self.arena.get(t) {
            t = self.arena.resolve(*body);
        }
        t
    }

    /// `e`, a `lambda` of type `lt` whose effect `->*` found in a pass that
    /// saw no placeholder (it names no member typed `->*`, itself
    /// included), checked at `found`: that pass was its check, so what a
    /// check of it notes is noted, and nothing is checked again.
    pub(crate) fn arrow_star_settled(&mut self, e: crate::ast::ExpId, lt: TyId, found: TyId) -> R<Effect> {
        let want = self.under_polys(found);
        self.expect(e, lt, want)?;
        self.facts.effects.insert(e, Effect::pure());
        Ok(Effect::pure())
    }

    /// `t`, a `subr` under any `poly`s, with `extra` in its latent effect;
    /// `None` if `t` is not one.
    pub(crate) fn with_latent(&mut self, t: TyId, extra: &Effect) -> Option<TyId> {
        let t = self.arena.resolve(t);
        match self.arena.get(t).clone() {
            crate::ast::Ty::Poly { binders, body } => {
                let body = self.with_latent(body, extra)?;
                Some(self.arena.ty(crate::ast::Ty::Poly { binders, body }))
            }
            crate::ast::Ty::Subr { conv, effect, params, result, spec } => {
                Some(self.arena.ty(crate::ast::Ty::Subr { conv, effect: effect.union(extra), params, result, spec }))
            }
            // Each member's, the one body's under each.
            crate::ast::Ty::AllOf(ms) => {
                let ms = ms.iter().map(|m| self.with_latent(*m, extra)).collect::<Option<Vec<_>>>()?;
                Some(self.arena.ty(crate::ast::Ty::AllOf(ms)))
            }
            _ => None,
        }
    }

    /// The globals lambda `e`'s body reads, as checking found it: what a
    /// call of it reads.
    pub(crate) fn globals_read_by(&self, mut e: crate::ast::ExpId) -> Effect {
        use crate::ast::Exp;
        let body = loop {
            match self.arena.exp_at(e) {
                Exp::PLambda { body, .. } | Exp::The { exp: body, .. } | Exp::Convention { exp: body, .. } => e = *body,
                Exp::RLambda { lambda, .. } => e = *lambda,
                Exp::Lambda { body, .. } => break *body,
                _ => return Effect::pure(),
            }
        };
        let found = self.facts.effects.get(&body).cloned().unwrap_or_default();
        Effect(found.0.into_iter().filter(|a| a.region().is_some_and(crate::ast::Region::is_globals)).collect())
    }

    /// `(define-rec (name type lambda) …)`: every name in scope first, then
    /// each lambda checked against its type.
    fn define_rec(&mut self, span: Span, items: &[Syn]) -> R<Top> {
        let depth = self.env.len();
        let rdepth = self.recursive.len();
        let r = (|| {
            let mut parts = Vec::new();
            let mut marked = Vec::new();
            for b in &items[1..] {
                let listed = b.list();
                let Some([name, ty, init]) = listed.as_deref() else {
                    return Err(FxError::at(b.span(), "a define-rec binding is `(name type lambda)`"));
                };
                let name = self.binder_name(name)?;
                let span = ty.span();
                self.arrow_star = self.written_arrow_star(ty);
                let ty = self.parse_type_syn(ty)?;
                marked.push(self.arrow_star_tys.contains(&ty));
                let ty = self.resolve_selects(ty, span)?;
                self.push_global(name, ty);
                self.known.insert((name, self.env.len() - 1));
                parts.push((name, ty, init.clone()));
            }
            if parts.is_empty() {
                return Err(FxError::at(span, "`(define-rec (name type lambda) …)`"));
            }
            let mut bindings = Vec::new();
            for (name, ty, init) in parts {
                let d = self.dscope.len();
                self.bind_signature(ty);
                let e = self.parse_exp_syn(&init);
                self.dscope.truncate(d);
                let e = e?;
                if !self.is_lambda(e) {
                    return Err(FxError::at(self.arena.span_of(e), crate::check::letrec_not_lambda(self.interner.name(name))));
                }
                bindings.push((name, ty, e));
            }
            // A group whose every run ends needs no `spin`.
            let ends = self.note_termination(&bindings);
            // With `->*`, the group at the types found.
            let mut settled = Vec::new();
            if marked.contains(&true) {
                (bindings, settled) = self.arrow_star_group(&bindings, &marked, depth, true)?;
                for (i, (_, t, _)) in bindings.iter().enumerate() {
                    self.env.set_ty(depth + i, *t);
                }
                self.recursive.truncate(rdepth);
                self.note_ending(&bindings, &ends);
            }
            for (i, (name, ty, e)) in bindings.iter().enumerate() {
                match settled.get(i) {
                    Some(Some(lt)) => self.arrow_star_settled(*e, *lt, *ty).map_err(|err| self.declared_error(*name, *ty, *e, err))?,
                    _ => self.check_declared(*name, *ty, *e)?,
                };
            }
            Ok(Top::DefineRec { bindings, assigns: false })
        })();
        self.recursive.truncate(rdepth);
        if r.is_err() {
            self.truncate_env(depth);
        }
        r
    }

    /// Check `e` against `ty`, the type `name` is declared; an error at `e`
    /// itself says so.
    pub(crate) fn check_declared(&mut self, name: Sym, ty: TyId, e: crate::ast::ExpId) -> R<Effect> {
        self.check(e, ty).map_err(|err| self.declared_error(name, ty, e, err))
    }

    /// Check `form` as [`top`](Self::top_syn) would, then forget it: nothing it
    /// defines stays in scope and nothing it allocated stays in the arena.
    /// What checking-as-you-type needs, since a form half typed is not a form
    /// submitted. The caller restores the interner, which it owns.
    pub(crate) fn try_top_syn<T>(&mut self, form: &Syn, then: impl FnOnce(&mut Checker, R<Top>) -> T) -> T {
        self.scratch(|c| {
            let r = c.top_syn(form);
            then(c, r)
        })
    }

    /// Check a whole program written as text, keeping its definitions, and
    /// return what its last expression checked to.
    pub fn check_program(&mut self, text: &str) -> R<Checked> {
        self.syn(|c| c.check_program_syn(text))
    }

    fn check_program_syn(&mut self, text: &str) -> R<Checked> {
        let forms = self.read_in_syn(FileId(0), text)?;
        let done = self.declare_ahead_syn(&forms)?;
        let mut last = None;
        for (f, done) in forms.iter().zip(done) {
            if done {
                continue;
            }
            if let Top::Exp(c) = self.top_syn(f)? {
                last = Some(c);
            }
        }
        last.ok_or_else(|| FxError::at(Span::new(FileId(0), 0, 0), "the program has no expression"))
    }

    /// The first of a whole program's two passes: every `define-type` and
    /// `define-effect` is processed, so that types can refer to each other in
    /// any order. Values cannot: a definition sees only those before it, and
    /// procedures that call each other are a `define-rec`. Returns, for each
    /// form, whether it is finished with (the abbreviations are). The second
    /// pass is `top` on the rest, in order.
    pub(crate) fn declare_ahead_syn(&mut self, forms: &[Syn]) -> R<Vec<bool>> {
        for f in forms {
            self.top_names_bindable(f)?;
        }
        // Each type abbreviation defined once, by name, is in scope before
        // any is read, so that types may name each other in any order.
        let twice: Vec<Sym> = self.types_defined_again_syn(forms).into_iter().map(|(n, _)| n).collect();
        let mut names: Vec<Sym> = Vec::new();
        for (n, _) in self.type_abbreviations_syn(forms) {
            if !names.contains(&n) {
                names.push(n);
            }
        }
        self.ahead.clear();
        self.ahead_filled.clear();
        for n in names.into_iter().filter(|n| !twice.contains(n)) {
            let slot = self.arena.ty(crate::ast::Ty::Link(None));
            self.dscope.push((n, crate::parse::DScope::Rec(slot)));
            self.ahead.push((n, slot));
        }
        let r = self.declare_each(forms);
        self.ahead.clear();
        let filled = std::mem::take(&mut self.ahead_filled);
        let done = r?;
        for (slot, span) in filled {
            self.grounded(slot, span)?;
            self.note_closed(slot);
        }
        Ok(done)
    }

    /// The simple type abbreviations `forms` define, `(define-type NAME
    /// TYPE)`, by name, in order, each as often as defined.
    pub(crate) fn type_abbreviations_syn(&self, forms: &[Syn]) -> Vec<(Sym, Span)> {
        let mut out = Vec::new();
        for f in forms.iter().take_while(|f| !self.is_include(f)) {
            let listed = f.list();
            let items = listed.as_deref().unwrap_or_default();
            // A description function, `(define-type f (dlambda …))`, is no
            // type to declare: it is read where it is defined.
            let dlambda = |d: &Syn| d.list().as_deref().and_then(|l| l.first()).and_then(|h| h.sym()).is_some_and(|h| self.interner.name(h) == "dlambda");
            if let [h, n, d] = items
                && h.sym().is_some_and(|h| self.interner.name(h) == "define-type")
                && let Some(n) = n.sym()
                && !dlambda(d)
                && !self.names_a_file(d)
            {
                out.push((n, f.span()));
            }
        }
        out
    }

    /// The type abbreviations a whole program's `forms` define more than
    /// once, each once, at its second definition, in that order. Not an
    /// error (`TODO.md` §34): the program's values see only the last
    /// definition, as a module's could not, and `fixpt` warns of it
    /// ([`type_again_warning`](crate::top::type_again_warning)).
    pub(crate) fn types_defined_again_syn(&self, forms: &[Syn]) -> Vec<(Sym, Span)> {
        let mut seen = Vec::new();
        let mut again: Vec<(Sym, Span)> = Vec::new();
        for (n, span) in self.type_abbreviations_syn(forms) {
            if !seen.contains(&n) {
                seen.push(n);
            } else if !again.iter().any(|(m, _)| *m == n) {
                again.push((n, span));
            }
        }
        again
    }

    /// The type names `forms`, checked together as a program's types are,
    /// lack: none if they check; the names whose absence alone stops them,
    /// found by standing an `int` in for each as it is found missing; or
    /// `None` if something else is wrong. Nothing is kept.
    pub(crate) fn missing_types_syn(&mut self, forms: &[Syn]) -> Option<Vec<Sym>> {
        let mut missing: Vec<Sym> = Vec::new();
        for _ in 0..32 {
            let span = forms.first()?.span();
            let mut group: Vec<Syn> = missing
                .iter()
                .map(|m| {
                    let w = |c: &mut Checker, n: &str| Syn::named(span, n, &mut c.interner);
                    let (d, i) = (w(self, "define-type"), w(self, "int"));
                    Syn::lst(span, vec![d, Syn::symbol(span, *m, &self.interner), i])
                })
                .collect();
            group.extend(forms.iter().cloned());
            let r = self.scratch(|c| -> R<()> {
                let done = c.declare_ahead_syn(&group)?;
                for (f, d) in group.iter().zip(done) {
                    if !d {
                        c.top_syn(f)?;
                    }
                }
                Ok(())
            });
            let Err(e) = r else { return Some(missing) };
            let name = e.message.strip_prefix('`').and_then(|m| m.strip_suffix("` is not a type"))?;
            let sym = self.interner.intern(name);
            if missing.contains(&sym) {
                return None;
            }
            missing.push(sym);
        }
        None
    }

    /// Whether type `s` is read in order, not ahead: it names a file,
    /// `(load-moduleof "file" …)` or `(load-input-moduleof "file" …)`, or
    /// restricts a module type, `(restrict T …)`, which must be known first.
    fn names_a_file(&self, s: &Syn) -> bool {
        let listed = s.list();
        let Some(items) = listed.as_deref() else { return false };
        match items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h)) {
            Some("quote" | "quasiquote") => false,
            Some("load-moduleof" | "load-input-moduleof" | "restrict") => true,
            _ => items.iter().any(|x| self.names_a_file(x)),
        }
    }

    /// Whether `f` is a top-level `(include …)`.
    fn is_include(&self, f: &Syn) -> bool {
        f.list().as_deref().and_then(|l| l.first()?.sym()).is_some_and(|h| self.interner.name(h) == "include")
    }

    fn declare_each(&mut self, forms: &[Syn]) -> R<Vec<bool>> {
        let mut done = Vec::new();
        // A top-level `include` ends what is declared ahead: the types it
        // gives are known only once it is checked, in order, so a type or
        // effect defined after it is read in order too (as the FX-26
        // checker's `k-ahead-stop`).
        let mut included = false;
        for f in forms {
            included |= self.is_include(f);
            let listed = f.list();
            let items = listed.as_deref().unwrap_or_default();
            let head = items.first().and_then(|h| h.sym()).map(|h| self.interner.name(h).to_string());
            match (head.as_deref(), items) {
                _ if included => done.push(false),
                // A type that names a file (`load-moduleof`) is read in
                // order, as a definition is, its file loaded first.
                (Some("define-type"), [_, _, d]) if self.names_a_file(d) => done.push(false),
                (Some("define-type" | "define-generative" | "define-effect" | "define-convention"), _) => {
                    self.top_syn(f)?;
                    done.push(true);
                }
                _ => done.push(false),
            }
        }
        Ok(done)
    }

    /// The names a program may use: every value and every type abbreviation
    /// in scope, innermost last, with shadowed ones left out.
    pub fn value_names(&self) -> Vec<Sym> {
        self.env.names()
    }

    /// The type a name is bound to, if it is a value.
    pub fn type_of_name(&self, name: Sym) -> Option<TyId> {
        self.env.rpos(name).map(|i| self.env[i].1)
    }

    /// The type a name abbreviates, if `define-type` bound it.
    pub fn type_named(&self, name: Sym) -> Option<TyId> {
        self.dscope.iter().rev().find_map(|(n, d)| match d {
            crate::parse::DScope::Rec(t) if *n == name => Some(*t),
            _ => None,
        })
    }

    /// Every type abbreviation in scope.
    /// Not a name the machinery gives a type for a step (`§stage-type` and its
    /// kin, `stage.rs`), nor any of the front end's own, which no type is
    /// shown by; a program's `%t` is one (it was not, while the step's were
    /// `%stage-type`'s kin, `TODO.md` §366).
    pub fn type_names(&self) -> Vec<Sym> {
        self.dscope
            .iter()
            .filter(|(n, d)| matches!(d, crate::parse::DScope::Rec(_)) && !fixpt_read::internal_text(self.interner.name(*n)))
            .map(|(n, _)| *n)
            .collect()
    }

    /// The base types' names.
    pub fn base_names(&self) -> Vec<Sym> {
        self.base.keys().copied().collect()
    }

    /// Every description name in scope, the innermost binding of each:
    /// its name, what kind of thing it names (`type`, `family`,
    /// `generative`, `effect`, `region`), and its definition shown, for the
    /// REPL's `,apropos` and `,help`.
    pub fn description_entries(&self) -> Vec<(Sym, &'static str, String)> {
        use crate::parse::DScope;
        let mut seen = fixpt_hash::HashSet::default();
        let mut out = Vec::new();
        for (name, d) in self.dscope.iter().rev() {
            if !seen.insert(*name) {
                continue;
            }
            let n = self.interner.name(*name).to_string();
            let entry = match d {
                DScope::Rec(t) => ("type", format!("{n} = {}", self.show_definition(*t))),
                DScope::Abbrev { params, body } => {
                    let ps: Vec<String> = params.iter().map(|(p, k)| format!("({} {})", self.interner.name(*p), self.show_kind(*k))).collect();
                    let text = match body {
                        crate::parse::FamilyBody::Kept(k) => self.syn_ref(|c| k.get().written(&c.interner)),
                        crate::parse::FamilyBody::Text(t) => t.to_string(),
                    };
                    ("family", format!("({n} {}) = {text}", ps.join(" ")))
                }
                DScope::Eff(e) => ("effect", format!("{n} = {}", self.show_effect(e))),
                DScope::Generative(g) => {
                    let family = &self.generatives[*g as usize];
                    let ps: Vec<String> = family
                        .params
                        .iter()
                        .zip(&family.variance)
                        .map(|((v, k), var)| {
                            let mark = match var {
                                crate::ast::Variance::Co => " +",
                                crate::ast::Variance::Contra => " -",
                                crate::ast::Variance::Inv => "",
                            };
                            format!("({} {}{mark})", self.interner.name(self.arena.dvar_name(*v)), self.show_kind(*k))
                        })
                        .collect();
                    let head = if ps.is_empty() { n.clone() } else { format!("({n} {})", ps.join(" ")) };
                    ("generative", format!("{head} = {}", self.show_ty(family.rep)))
                }
                DScope::Fun(t) => ("function", format!("{n} = {}", self.show_ty(*t))),
                DScope::Var(..) | DScope::Region(_) | DScope::SizeVal(_) | DScope::ConvVal(_) | DScope::With(..) => continue,
            };
            out.push((*name, entry.0, entry.1));
        }
        for b in self.base_names() {
            if seen.insert(b) {
                out.push((b, "base type", self.interner.name(b).to_string()));
            }
        }
        out
    }

    /// Run `f`, then forget everything it added to the environment, the
    /// description scope and the arena, and every file it loaded for the
    /// first time (`parse_load`). The caller restores the interner, so a
    /// load kept would name a hidden global by a symbol gone.
    pub fn scratch<T>(&mut self, f: impl FnOnce(&mut Checker) -> T) -> T {
        let (kept, arena) = (self.keep(true), self.arena.mark());
        let out = f(self);
        self.put_back(kept);
        self.facts.forget_from(arena.exps());
        // A type read from `->*` goes with the rest: its id may be another's.
        self.arrow_star_tys.retain(|t| arena.has_ty(*t));
        // So with an abstract type said `#:identity-via-rep`: its variable's
        // number may be another's after the reset (`keys.rs`).
        self.keyed.retain(|v, t| arena.has_dvar(*v) && arena.has_ty(*t));
        // A `display`'s quote, by its call: both may be another's.
        self.shown_quotes.retain(|e, q| arena.has_exp(*e) && arena.has_exp(*q));
        self.arena.reset(arena);
        self.regions_memo.borrow_mut().clear();
        self.fv_memo.clear();
        self.fun_apps.clear();
        self.waits_spun.clear();
        out
    }

    /// What checking a form changes besides the arena, to put back
    /// ([`put_back`](Self::put_back)) if it is thrown away or refused: the
    /// environment and the description scope; the files loaded for the
    /// first time (`parse_load`) and their hidden globals' definitions;
    /// what the checker learns as it goes (generative types, effects
    /// selected, conversions, lemmas, facts proved), which a check that
    /// leaves nothing must not leave either; and the state set around what
    /// it checks, which a refusal can leave set. Every field is placed in
    /// `every_field_placed`. The definitions recorded are kept whole only
    /// if `whole`: a check that succeeds (one thrown away) may redefine,
    /// which replaces a definition; one refused only adds its loads'.
    fn keep(&self, whole: bool) -> Kept {
        Kept {
            env: self.env.len(),
            dscope: self.dscope.len(),
            shared: (self.shared_loads.clone(), self.shared_globals.clone()),
            defs: whole.then(|| (self.defs.clone(), self.outdated.clone())),
            defs_len: (self.defs.len(), self.outdated.len()),
            hoisted: self.hoisted.len(),
            files_read: self.files_read,
            mark: self.arena.mark(),
            lens: [
                self.lifetimes.len(),
                self.freezing.len(),
                self.recursive.len(),
                self.knots.len(),
                self.spin_why.len(),
                self.generatives.len(),
                self.transparent.len(),
                self.inside.len(),
                self.conversions.len(),
                self.lemmas.len(),
                self.certified.len(),
                self.certified_nats.len(),
                self.certified_lengths.len(),
                self.narrowed.len(),
                self.path_narrowed.len(),
                self.pending_unions.len(),
                self.skolems.len(),
                self.effect_selects.len(),
                self.size_facts.len(),
                self.ahead.len(),
                self.ahead_filled.len(),
                self.hazard_modules.len(),
                self.hazard_items.len(),
                self.loading.len(),
                self.reading_deps.len(),
                self.relied.borrow().len(),
            ],
            scoped: (self.expanding, self.closure_depth, self.include_scope, self.with_depth, self.in_built_in),
            hidden: self.hidden,
        }
    }

    fn put_back(&mut self, k: Kept) {
        self.truncate_env(k.env);
        self.dscope.truncate(k.dscope);
        self.broken.retain(|_, (i, _)| *i < k.env);
        (self.shared_loads, self.shared_globals) = k.shared;
        let shared = &self.shared_globals;
        self.shared_files.retain(|n, _| shared.contains(n));
        match k.defs {
            Some((defs, outdated)) => (self.defs, self.outdated) = (defs, outdated),
            None => {
                self.defs.truncate(k.defs_len.0);
                self.outdated.truncate(k.defs_len.1);
            }
        }
        self.hoisted.truncate(k.hoisted);
        self.files_read = k.files_read;
        self.load_sites.retain(|f, _| f.0 <= k.files_read + 1000);
        let m = k.mark;
        self.loaded.retain(|e, _| m.has_exp(*e));
        let [lifetimes, freezing, recursive, knots, spin_why, generatives, transparent, inside, conversions, lemmas, certified, certified_nats, certified_lengths, narrowed, path_narrowed, pending_unions, skolems, effect_selects, size_facts, ahead, ahead_filled, hazard_modules, hazard_items, loading, reading_deps, relied] = k.lens;
        self.relied.borrow_mut().truncate(relied);
        self.lifetimes.truncate(lifetimes);
        self.freezing.truncate(freezing);
        self.recursive.truncate(recursive);
        self.knots.truncate(knots);
        self.spin_why.truncate(spin_why);
        self.generatives.truncate(generatives);
        self.transparent.truncate(transparent);
        self.inside.truncate(inside);
        self.conversions.truncate(conversions);
        self.lemmas.truncate(lemmas);
        self.certified.truncate(certified);
        self.certified_nats.truncate(certified_nats);
        self.certified_lengths.truncate(certified_lengths);
        self.narrowed.truncate(narrowed);
        self.path_narrowed.truncate(path_narrowed);
        self.pending_unions.truncate(pending_unions);
        self.skolems.truncate(skolems);
        // Keyed by ids a reset may give again: those made since go.
        self.module_anchors.retain(|t, a| m.has_ty(*t) && m.has_dvar(a.anchor));
        self.module_paths.retain(|(a, _), _| m.has_dvar(*a));
        self.anchored_vars.retain(|a, _| m.has_dvar(*a));
        self.path_steps.retain(|(a, _), _| m.has_dvar(*a));
        self.path_members.retain(|v, _| m.has_dvar(*v));
        self.effect_selects.truncate(effect_selects);
        self.size_facts.truncate(size_facts);
        self.ahead.truncate(ahead);
        self.ahead_filled.truncate(ahead_filled);
        self.hazard_modules.truncate(hazard_modules);
        self.hazard_items.truncate(hazard_items);
        self.loading.truncate(loading);
        self.reading_deps.truncate(reading_deps);
        // What is keyed by, or holds, something made since.
        self.closed_named.retain(|t| m.has_ty(*t));
        self.to_end_sizes.retain(|v| m.has_dvar(*v));
        self.module_vars.retain(|v| m.has_dvar(*v));
        self.abstract_funs.retain(|v| m.has_dvar(*v));
        self.with_effect_fallback.retain(|v, _| m.has_dvar(*v));
        self.select_map.retain(|_, t| m.has_ty(*t));
        self.param_map.retain(|_, t| m.has_ty(*t));
        self.poly_chain.retain(|e, _| m.has_exp(*e));
        (self.expanding, self.closure_depth, self.include_scope, self.with_depth, self.in_built_in) = k.scoped;
        self.hidden = k.hidden;
        self.pending_lemma = None;
        (self.checked_call, self.operator_at, self.inst_for, self.subst_keep) = (None, None, None, None);
    }

    /// What the argument at `index` (from 1) of the application written
    /// `items` must be, given the operator and the other arguments — as
    /// text, since the type is forgotten with the rest of the scratch work.
    /// A binder nothing has fixed yet shows as its own name.
    pub(crate) fn describe_argument_syn(&mut self, items: &[Syn], index: usize) -> Option<String> {
        self.scratch(|c| {
            let op = c.parse_exp_syn(items.first()?).ok()?;
            let others: Vec<(usize, crate::ast::ExpId)> = items
                .iter()
                .enumerate()
                .skip(1)
                .filter(|(i, _)| *i != index)
                .filter_map(|(i, s)| Some((i - 1, c.parse_exp_syn(s).ok()?)))
                .collect();
            let t = c.argument_want(op, &others, index - 1)?;
            Some(c.show_ty(t))
        })
    }
}

/// The names a hole is read as while the REPL asks what goes there: in an
/// expression, an arm, and a tag. None of them can be written in a program,
/// and they mean nothing unless [`Checker::describe_hole`] set them.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Holes {
    /// The hole itself, where it stands.
    pub exp: Sym,
    /// The body of the `else` arm a hole in arm position becomes.
    pub arm: Sym,
    /// What that `else` arm binds: the tags no arm has taken.
    pub arm_var: Sym,
    /// The tag of `(sum ⟨hole⟩)`.
    pub tag: Sym,
}

/// `s` with the first `,help` (or `,?`) in it made `hole`; where it was.
fn mark_hole(s: &Syn, interner: &fixpt_read::Interner, hole: Sym) -> Option<(Syn, Span)> {
    let V::List { items, tail } = s.view() else { return None };
    if let [u, h] = &items[..]
        && tail.is_none()
        && u.sym().is_some_and(|u| interner.name(u) == "unquote")
        && h.sym().is_some_and(|h| matches!(interner.name(h), "help" | "?"))
    {
        return Some((Syn::symbol(s.at(), hole, interner), s.span()));
    }
    for (k, i) in items.iter().enumerate() {
        if let Some((marked, at)) = mark_hole(i, interner, hole) {
            let mut items = items.clone();
            items[k] = marked;
            return Some((Syn::of_list(s.at(), &items, tail), at));
        }
    }
    let (marked, at) = mark_hole(&tail?, interner, hole)?;
    Some((Syn::of_list(s.at(), &items, Some(marked)), at))
}

impl Checker {
    /// What goes where the `,help` hole in `form` is, as the grammar and the
    /// types around it say: the type an expression there must have, the tags
    /// an arm or a `sum` there may take, or the shape the form around it
    /// must have. `None` if nothing is known. Nothing is kept.
    ///
    /// `forms` are the same form written more than one way (with fillers
    /// after the hole, or not): the first that reaches the hole answers;
    /// else the narrowest refusal around the hole, of all of them.
    pub(crate) fn describe_hole_syn(&mut self, forms: &[Syn]) -> Option<String> {
        let holes = Holes {
            exp: self.interner.intern("%hole"),
            arm: self.interner.intern("%hole-arm"),
            arm_var: self.interner.intern("%arm"),
            tag: self.interner.intern("%hole-tag"),
        };
        let mut around: Option<FxError> = None;
        for form in forms {
            let Some((form, at)) = mark_hole(form, &self.interner, holes.exp) else { continue };
            self.holes = Some(holes);
            self.hole_hint = None;
            let error = self.try_top_syn(&form, |_, r| r.err());
            self.holes = None;
            if let Some(hint) = self.hole_hint.take() {
                return Some(hint);
            }
            // The shape the form around the hole must have, if what the
            // checker refused is around it.
            // The texts agree up to the hole, so the refusal that starts
            // nearest it is of the innermost form.
            if let Some(e) = error.filter(|e| e.span.start <= at.start && at.end <= e.span.end)
                && around.as_ref().is_none_or(|a| e.span.start > a.span.start)
            {
                around = Some(e);
            }
        }
        around.map(|e| e.message.strip_prefix("expected ").unwrap_or(&e.message).to_string())
    }

    /// If `e` is the hole, say what it must be (`expected`, if checked
    /// against a type) and stop checking there.
    pub(crate) fn at_hole(&mut self, e: crate::ast::ExpId, expected: Option<TyId>) -> R<()> {
        use crate::ast::{Exp, Ty};
        let Some(h) = self.holes else { return Ok(()) };
        let tags = |c: &Checker, vs: &[(Sym, TyId)]| vs.iter().map(|(l, t)| format!("`{}` ({})", c.interner.name(*l), c.show_ty(*t))).collect::<Vec<_>>().join(", ");
        let hint = match self.arena.exp_at(e).clone() {
            Exp::Var(s) if s == h.exp => match expected {
                Some(t) => format!("an expression of type {}", self.show_ty(t)),
                None => "an expression".to_string(),
            },
            Exp::Var(s) if s == h.arm => match self.lookup(h.arm_var).map(|t| self.arena.get(t).clone()) {
                Some(Ty::Sum(rest, _)) if rest.is_empty() => "nothing: every tag has an arm".to_string(),
                Some(Ty::Sum(rest, _)) => format!("an arm `(tag name body …)` for {}, or `(else name body …)`", tags(self, &rest)),
                _ => "an arm `(tag name body …)`, or `(else name body …)`".to_string(),
            },
            Exp::Sum(tag, _) if tag == h.tag => match expected.map(|t| self.arena.get(t).clone()) {
                Some(Ty::Sum(vs, _)) => format!("a tag, then its value: {}", tags(self, &vs)),
                _ => "a tag, then an expression".to_string(),
            },
            _ => return Ok(()),
        };
        self.hole_hint = Some(hint);
        Err(FxError::at(self.arena.span_of(e), "the hole"))
    }
}

/// The words FX-26 reserves: syntax, and the parts of descriptions.
pub const KEYWORDS: &[&str] = &[
    "lambda", "plambda", "proj", "if", "letrec", "let", "begin", "define", "define*", "define-type", "define-generative",
    "subr", "->", "->*", "poly", "ref", "pairof", "dletrec", "void", "pure", "maxeff", "read", "write",
    "alloc", "goto", "comefrom", "region", "effect", "type", "prompt", "prompt-tag",
    "composable", "oneshot", "mark-key", "listof", "cond", "case", "else", "and", "or", "let*", "define-effect", "define-convention", "define-syscall", "define-optional-syscall", "syscall-available?", "module-parameters", "the",
    "bloblet", "fields", "frozen", "arrayof", "icell", "await", "define-rec", "letrena", "letreap", "rlambda", "quote", "productof", "sumof", "product", "tupleof", "tuple", "extract", "sum", "tagcase", "module", "moduleof", "with", "select", "load-module", "import",
    "define-datatype", "make-bloblet", "bloblet-ref", "bloblet-set!", "bloblet-freeze", "bloblet-byte",
    "bloblet-set-byte!", "bloblet-bytes", "rmake-bloblet", "dlambda", "=>",
    "blobref-at", "blobref+", "blobref-get", "blobref-set!", "blobref-index", "blobref-length", "blobref-variant!", "placing-in", "place-of",
    "vlambda", "stage", "session-check", "typecase", "reify-type", "reify-effect", "reify-region",
    "confirm-length", "confirm-nat", "convention", "extend", "load-input", "quasiquote", "letregion", "letfreeze",
    "spawn", "spawn-monitored", "par", "race", "attempt", "attempt-within", "pselect", "acyclic",
    "identity-of", "rep-of", "eqv?", "display", "data->bytes", "bytes->data", "mapping->file", "mmap-mapping-file",
    "mmap-mapping-store", "mapping-store-add!", "mapping-store-merge!", "mapping-store-commit!",
];

/// What a use of `name`, bound to nothing, says (both checkers': `k-unbound`):
/// of a form that is no operation (`display`, `write`, `eqv?`: `TODO.md`
/// §360), how to have a procedure of it.
pub fn unbound_says(name: &str) -> String {
    match name {
        "display" | "write" | "eqv?" => {
            format!("`{name}` is a form, named only to call it; a `lambda` whose body calls it is a procedure")
        }
        _ => format!("unbound variable `{name}`"),
    }
}

/// What `fixpt` says of type abbreviation `name`, which a whole program
/// defines more than once (`Checker::types_defined_again`): a line of
/// `fixpt check`'s, both checkers', and on the standard error of `run` and
/// `eval`.
pub fn type_again_warning(name: &str) -> String {
    format!("warning: `{name}` is defined as a type more than once; every value sees the last")
}

/// The first use in `s` of one of `macros`, a list it heads: where, and
/// which.
fn uses_one_of(s: &Syn, macros: &[Sym]) -> Option<(fixpt_read::Span, Sym)> {
    let items = s.items()?;
    if let Some(h) = s.head_sym()
        && macros.contains(&h)
    {
        return Some((s.span(), h));
    }
    items.into_iter().find_map(|x| uses_one_of(&x, macros))
}


/// The macros `s` defines, each with its name's place, if it is a
/// `define-syntax` or a `define-syntax-rec`.
pub(crate) fn syntax_names(s: &Syn, interner: &fixpt_read::Interner) -> Option<Vec<(Sym, Span)>> {
    let listed = s.list();
    let items = listed.as_deref()?;
    let named = |n: &Syn| n.sym().map(|m| (m, n.span()));
    match interner.name(items.first()?.sym()?) {
        "define-syntax" => Some(items.get(1).and_then(named).into_iter().collect()),
        "define-syntax-rec" => Some(items[1..].iter().filter_map(|m| m.list().as_deref().and_then(|l| l.first()).and_then(named)).collect()),
        _ => None,
    }
}

/// [`syntax_names`] of syntax in the heap.
fn syn_names(s: &Syn, interner: &fixpt_read::Interner) -> Option<Vec<(Sym, crate::heap_syn::At)>> {
    let items = s.list()?;
    let named = |n: &Syn| n.sym().map(|m| (m, n.at()));
    match interner.name(items.first()?.sym()?) {
        "define-syntax" => Some(items.get(1).and_then(named).into_iter().collect()),
        "define-syntax-rec" => Some(items[1..].iter().filter_map(|m| m.list().and_then(|l| l.first().copied()).as_ref().and_then(named)).collect()),
        _ => None,
    }
}

/// `s`, its places made places of `file`, in place.
fn placed_in(s: &Syn, file: FileId) -> Syn {
    let from = crate::heap_syn::base_at(s.at().start);
    // The expansion that made a part, if one did, read in the same
    // reading: its use this file's too.
    s.moved(crate::heap_syn::base_of(file) - from, &mut |e| fixpt_read::expansion_placed_in(e, file))
}

/// The text of module file `path`, at `at`: built in, or read (`reads`); or
/// why it cannot be, at `span`. Apart from its caller, whose frame is in
/// the checker's debt (`tests/stack.rs`).
fn module_text(path: &str, at: &std::path::Path, span: fixpt_read::Span) -> R<String> {
    match crate::built_in_module(path) {
        Some(t) => Ok(t.to_string()),
        None => crate::reads::read_file(at).map_err(|e| FxError::at(span, format!("cannot read `{path}`: {e}"))),
    }
}

/// The front end's entry points of forms held (`Form`), for drivers that
/// hold forms between the code they run (sessions, the REPL, tests): each
/// the `_syn` one of the form, where syntax is lent.
impl Checker {
    /// The form written, as the reader reads it back.
    pub fn written(&self, form: &Form) -> String {
        self.syn_ref(|c| form.get().written(&c.interner))
    }

    /// A proper list form's items, held; none if it is not one.
    pub fn items_of(&mut self, form: &Form) -> Option<Vec<Form>> {
        self.syn(|_| Some(form.get().list()?.into_iter().map(Form::new).collect()))
    }

    /// A list form's head, if it is a symbol.
    pub fn head_of(&self, form: &Form) -> Option<Sym> {
        self.syn_ref(|_| form.get().head_sym())
    }

    /// A form's symbol, if it is one.
    pub fn sym_of(&self, form: &Form) -> Option<Sym> {
        self.syn_ref(|_| form.get().sym())
    }

    /// A form's string, if it is one.
    pub fn string_of(&self, form: &Form) -> Option<String> {
        self.syn_ref(|_| match form.get().shape() {
            crate::heap_syn::Shape::Atom => match form.get().view() {
                V::Str(t) => Some(t),
                _ => None,
            },
            _ => None,
        })
    }

    /// `(head part …)`, held, where `at` is: its head there, of no width;
    /// a form a driver makes of the Rust checker's, a thunk of an
    /// expression, say.
    fn headed(&mut self, head: &str, parts: &[Syn], at: crate::heap_syn::At) -> Form {
        let h = self.interner.intern(head);
        self.syn(|c| {
            let mut items = vec![Syn::new(at.synthetic(), V::Symbol(h), &c.interner)];
            items.extend_from_slice(parts);
            Form::new(Syn::of_list(at, &items, None))
        })
    }

    /// `(lambda () exp)`, where `exp` is.
    pub fn thunk_form(&mut self, exp: &Form) -> Form {
        let at = exp.at();
        let parts = self.syn(|c| vec![Syn::new(at.synthetic(), V::Nil, &c.interner), exp.get()]);
        self.headed("lambda", &parts, at)
    }

    /// `(the ty exp)`, where `exp` is.
    pub fn the_form(&mut self, ty: &Form, exp: &Form) -> Form {
        let parts = self.syn(|_| vec![ty.get(), exp.get()]);
        self.headed("the", &parts, exp.at())
    }

    /// [`Checker::top_defining_syn`].
    pub fn top_defining(&mut self, form: &Form) -> R<Defining> {
        self.syn(|c| c.top_defining_syn(&form.get()))
    }

    /// [`Checker::include_forms_syn`].
    pub fn include_forms(&mut self, form: &Form) -> R<Option<Vec<Form>>> {
        self.syn(|c| Ok(c.include_forms_syn(&form.get())?.map(|fs| fs.into_iter().map(Form::new).collect())))
    }

    /// [`Checker::top_all_syn`].
    pub fn top_all(&mut self, form: &Form) -> R<Vec<Top>> {
        self.syn(|c| c.top_all_syn(&form.get()))
    }

    /// [`Checker::try_defining_syn`].
    pub fn try_defining(&mut self, form: &Form) -> R<Defining> {
        self.syn(|c| c.try_defining_syn(&form.get()))
    }

    /// [`Checker::defined_names_syn`].
    pub fn defined_names(&self, form: &Form) -> Vec<Sym> {
        self.syn_ref(|c| c.defined_names_syn(&form.get()))
    }

    /// [`Checker::read_in_syn`], held.
    pub fn read_in(&mut self, file: FileId, text: &str) -> R<Vec<Form>> {
        self.syn(|c| Ok(c.read_in_syn(file, text)?.into_iter().map(Form::new).collect()))
    }

    /// [`Checker::read_in_as_syn`], the front end's own text, held.
    pub(crate) fn read_own_in(&mut self, file: FileId, text: &str) -> R<Vec<Form>> {
        self.syn(|c| Ok(c.read_in_as_syn(file, text, 0, true)?.into_iter().map(Form::new).collect()))
    }

    /// [`Checker::read_in_from_syn`], held.
    pub fn read_in_from(&mut self, file: FileId, text: &str, start: usize) -> R<Vec<Form>> {
        self.syn(|c| Ok(c.read_in_from_syn(file, text, start)?.into_iter().map(Form::new).collect()))
    }

    /// [`Checker::expand_forms_syn`], held.
    pub fn expand_forms(&mut self, forms: Vec<Form>) -> R<Vec<Form>> {
        self.syn(|c| {
            let fs = forms.iter().map(Form::get).collect();
            Ok(c.expand_forms_syn(fs)?.into_iter().map(Form::new).collect())
        })
    }

    /// [`Checker::top_syn`].
    pub fn top(&mut self, form: &Form) -> R<Top> {
        self.syn(|c| c.top_syn(&form.get()))
    }

    /// [`Checker::try_top_syn`].
    pub fn try_top<T>(&mut self, form: &Form, then: impl FnOnce(&mut Checker, R<Top>) -> T) -> T {
        self.syn(|c| c.try_top_syn(&form.get(), then))
    }

    /// [`Checker::declare_ahead_syn`].
    pub fn declare_ahead(&mut self, forms: &[Form]) -> R<Vec<bool>> {
        self.syn(|c| c.declare_ahead_syn(&gotten(forms)))
    }

    /// [`Checker::type_abbreviations_syn`].
    pub(crate) fn type_abbreviations(&self, forms: &[Form]) -> Vec<(Sym, Span)> {
        self.syn_ref(|c| c.type_abbreviations_syn(&gotten(forms)))
    }

    /// [`Checker::types_defined_again_syn`].
    pub fn types_defined_again(&self, forms: &[Form]) -> Vec<(Sym, Span)> {
        self.syn_ref(|c| c.types_defined_again_syn(&gotten(forms)))
    }

    /// [`Checker::missing_types_syn`].
    pub fn missing_types(&mut self, forms: &[Form]) -> Option<Vec<Sym>> {
        self.syn(|c| c.missing_types_syn(&gotten(forms)))
    }

    /// [`Checker::describe_argument_syn`].
    pub fn describe_argument(&mut self, items: &[Form], index: usize) -> Option<String> {
        self.syn(|c| c.describe_argument_syn(&gotten(items), index))
    }

    /// [`Checker::describe_hole_syn`].
    pub fn describe_hole(&mut self, forms: &[Form]) -> Option<String> {
        self.syn(|c| c.describe_hole_syn(&gotten(forms)))
    }

    /// [`Checker::parse_exp_syn`].
    pub fn parse_exp(&mut self, s: &Form) -> R<crate::ast::ExpId> {
        self.syn(|c| c.parse_exp_syn(&s.get()))
    }

    /// [`Checker::parse_type_syn`].
    pub fn parse_type(&mut self, s: &Form) -> R<TyId> {
        self.syn(|c| c.parse_type_syn(&s.get()))
    }
}

/// Held forms' syntax, in the heap lent.
fn gotten(forms: &[Form]) -> Vec<Syn> {
    forms.iter().map(Form::get).collect()
}

/// An `import-with-syntax` in a module file (`file_own_expanded_syn`): what
/// it reads of the file, and its `(only …)` or `(except …)`, if any.
struct Imported {
    file: Rc<crate::macros::FileMacros>,
    filter: Option<(bool, Vec<(Sym, Span)>)>,
    /// The module parameter whose macros these are, an instance of the file
    /// (`TODO.md` §300, step 3): its macros alone, no `include`.
    instance: Option<Sym>,
}

/// The `include` that gives the rest of what `(import-with-syntax lib …)`
/// brings, at `span`, of module `lib`: of the names `filter` lists, those
/// not `macros`; none if `(only …)` names macros alone.
#[allow(clippy::type_complexity)]
fn include_of(span: Span, lib: Syn, filter: Option<&(bool, Vec<(Sym, Span)>)>, macros: &fixpt_hash::HashSet<Sym>, interner: &mut fixpt_read::Interner) -> Option<Syn> {
    let include = Syn::named(span, "include", interner);
    let mut made = vec![include, lib];
    if let Some((only, names)) = filter {
        let rest: Vec<Syn> = names.iter().filter(|(n, _)| !macros.contains(n)).map(|(n, at)| Syn::symbol(*at, *n, interner)).collect();
        if *only && rest.is_empty() {
            return None;
        }
        let word = Syn::named(span, if *only { "only" } else { "except" }, interner);
        made.push(Syn::lst(span, std::iter::once(word).chain(rest).collect()));
    }
    Some(Syn::lst(span, made))
}
