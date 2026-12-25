//! Hygiene, one mechanism (`docs/research/binding-shapes.md`, step 3):
//! after a form is expanded, each name an expansion introduced and left
//! free, an alias `%~K.N:x` (`procedural::alias_base`), made the name it
//! stands for where its macro is defined (`DefEnv`), by the program's walk:
//! a top-level macro's, the top level's `x`, written so (`(with #%toplevel
//! x)`, `#%toplevel:x`); a file's macro's, the file's value `(with
//! %shared:key x)` or else the standard one, `(with #%fx x)`: none of
//! which anything around it captures. An alias the expansion bound, here
//! or at the top level before, is a name of its own, and stays. No alias
//! reaches the checkers.

use super::procedural::{alias_base, alias_first, alias_made};
use super::{Aligner, Atom, Env, Free, Kids, Level, Macros, Ns, STy};
use super::paths::Path;
use crate::error::R;
use fixpt_read::{Interner, Sym};
use crate::heap_syn::{At, Syn, V};
use fixpt_hash::{HashMap, HashSet};
use std::rc::Rc;

/// Where a macro is defined, what its expansions' aliases are read in: the
/// top level; a file, `%shared:key` the hidden global every load of it is
/// and the values its module shows (its other names the standard
/// environment's, which a file's macro's check has held them to); or, if
/// `instance`, the importer's instance of the file in place of `%shared:key`
/// (`binding-shapes.md`, step 4 (c)), a binder at the use that would
/// capture its name renamed, as for a module file's items below; an
/// instance a path names, `env::m` (`import-with-syntax` of one), is
/// written as its `with`s (`super::module_named`), the path's first name
/// the one a binder at the use is kept from capturing.
/// Or a module file's items, as the file's own macros see them, which no
/// qualifier names: an alias becomes the plain name, and a binder at the
/// use that would capture it is renamed (`Checker::file_own_expanded`).
#[derive(Clone, Debug, Default)]
pub(crate) enum DefEnv {
    #[default]
    Top,
    /// And, `internal`, each of the file's macros, by its name there, as
    /// its importer has it (`%syntax:key:name`): what a transformer's
    /// renamed name that is one means (`Macros::procedural_opened`).
    /// And `frame`, the file's frame, whose values a name it does not show
    /// that its macros write reaches, `(with (with shared frame) x)`, before
    /// any standard one (`TODO.md` §300).
    File { shared: Sym, values: Rc<HashSet<Sym>>, instance: bool, internal: Rc<HashMap<Sym, Sym>>, frame: super::Frame },
    Within,
    /// A `module`'s item's (`TODO.md` §341, 5, C;
    /// `Macros::module_syntax_defined`), used where its module is opened:
    /// each of the module's values, `items`, it names the module's, `(with
    /// P x)`, `P` the path the use came by, `opened` (C's rest, step 2), or
    /// else `name`, the global a top-level module is, a binder at the use
    /// of the path's first name that would capture it renamed, if the
    /// module shows it (`shown`), else refused, as is a description of the
    /// module's, `descs`, that it does not show (`shown_descs`, `(select P
    /// t)`) nor its frame hold, and a name bound around the module, `around`, or
    /// any if a module opened around it may give it (`around_unknown`);
    /// any other name the top level's. `tag`, the module's, which no other
    /// has (`Withs::openings`). And `frame`, the module's frame (C's rest,
    /// step 3), a shown item, `§frame:tag`, of the values and descriptions
    /// its macros' text names that it hides or that are bound around it: one
    /// of them is `(with (with P frame) x)`, as a shown one is `(with P x)`,
    /// a description `(select (with P frame) %ft:t)`.
    Module { name: Option<Sym>, tag: Sym, items: Rc<HashSet<Sym>>, shown: Rc<HashSet<Sym>>, descs: Rc<HashSet<Sym>>, shown_descs: Rc<HashSet<Sym>>, around: Rc<HashSet<(Sym, Ns)>>, around_unknown: bool, opened: Option<Opened>, frame: super::Frame },
    /// The same, used in its module's items, the module at `place`: each
    /// name as written, as `Within`, what it is where the macro is
    /// defined, the module's item or what is bound around the module, each
    /// binder of it nearer the use renamed (`inside_meant`).
    ModuleInside { place: At },
}

/// A module opened, by a `with`, an `extend` or an `include`, which gives
/// a macro: the place of its expression, and the expression as a path, if
/// it is one, `m`, `a::b` or `(with a b)`, its names outermost first.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Opened {
    pub(crate) at: At,
    pub(crate) path: Option<Rc<[Sym]>>,
}

impl Opened {
    pub(crate) fn of(s: &Syn, interner: &Interner) -> Opened {
        fn names(s: &Syn, interner: &Interner, out: &mut Vec<Sym>) -> bool {
            if let Some(n) = s.sym() {
                out.push(n);
                return true;
            }
            let listed = s.list();
            let Some([w, m, n]) = listed.as_deref() else { return false };
            w.sym().is_some_and(|w| interner.name(w) == "with") && names(m, interner, out) && n.sym().is_some_and(|n| {
                out.push(n);
                true
            })
        }
        let mut out = Vec::new();
        let path = names(s, interner, &mut out).then(|| out.into());
        Opened { at: s.at(), path }
    }
}

/// Whether node `m` is the module a `with` opens that an expression makes,
/// no name or path, which `#%opened` names in its body (`parse_with_form`).
pub(super) fn with_opened(nodes: &[super::Node], m: usize, interner: &Interner) -> bool {
    let s = nodes[m].syn;
    Opened::of(&s, interner).path.is_none()
        && nodes.iter().any(|n| {
            let items = n.syn.list().unwrap_or_default();
            items.len() > 2 && items[1].at() == s.at() && items[0].sym().is_some_and(|h| super::kernel_path(interner.name(h)).unwrap_or(interner.name(h)) == "with")
        })
}

impl DefEnv {
    /// A `module`'s macro's, used where its module is opened: the module's tag.
    pub(crate) fn module_tag(&self) -> Option<Sym> {
        if let DefEnv::Module { tag, .. } = self { Some(*tag) } else { None }
    }
}

/// What an alias is written as: the top level's value or qualified name, or
/// a value of a module's (`(with m x)`).
enum Made {
    TopValue(String),
    TopDesc(String),
    Of(Sym, String),
    /// A value of a module's frame, `(with (with m frame) x)`.
    Framed(Sym, Sym, String),
    Plain(String),
    /// A module, an instance's name or path, as an expression.
    Module(Sym),
    /// A value of the module a path names, `(with (with a b) x)`.
    Through(Rc<[Sym]>, String),
    /// A value of the module the innermost `with` of an expression around
    /// opens, `(with #%opened x)` (`parse_with_form`), its frame's if any.
    Opened(Option<Sym>, String),
    /// A description of the module the one made names, `(select m t)` for
    /// its `(with m t)`.
    Select(Box<Made>),
}

impl Macros {
    /// Form `form`, a top-level form after expansion, its free aliases
    /// made the names they stand for (above); itself if it has none.
    pub(crate) fn aliases_resolved(&mut self, form: &Syn, interner: &mut Interner) -> R<Syn> {
        if !has_alias(form, interner) {
            return Ok(form.clone());
        }
        self.ensure_kernel(interner)?;
        let fx = interner.intern("#%fx");
        let none = HashMap::default();
        let mut parts: Vec<(Path, At, Made)> = Vec::new();
        let mut made: Vec<(usize, Made)> = Vec::new();
        let mut defined = Vec::new();
        let mut next_fresh = self.withs.captors;
        let confirm = fixpt_runtime::syscall::macro_limit("CONFIRM").map_err(|why| crate::error::FxError::at(form.at(), why))? == 1;
        let key = self.withs.form_key.clone();
        {
            let (a, root, found, _) = Aligner::program(self, interner, &none, &Rc::new(STy::Item), form, false, &HashSet::default())?;
            // What the form's definitions bind, the top level's.
            let mut top = HashSet::default();
            if let Kids::Form(x) = a.nodes[root].kids
                && let Some((b, r)) = &a.nodes[x].export
            {
                for level in a.eval(b, *r, form.at())? {
                    if let Level::Rib(atoms) = level {
                        top.extend(atoms.iter().filter_map(|x| if let Atom::Lit(t, _) = x { Some(*t) } else { None }));
                    }
                }
            }
            // The aliases it defines at the top level: names of their own.
            for b in &top {
                if let Kids::Binder(n, d) = a.nodes[*b].kids
                    && alias_base(a.name(n)).is_some()
                {
                    defined.push((n, d == Ns::Desc));
                }
            }
            let binder_named = |atoms: &[Atom], n: Sym, ns: Ns| {
                atoms.iter().find_map(|x| match x {
                    Atom::Lit(b, m) if *m == ns && matches!(a.nodes[*b].kids, Kids::Binder(k, _) if k == n) => Some(*b),
                    _ => None,
                })
            };
            // What each module opened around an alias gives, where its
            // shape is known (`TODO.md` §341, 5, C).
            let aliased: Vec<usize> = found.iter().filter(|(at, ..)| matches!(a.nodes[*at].kids, Kids::Ref(n, ..) if alias_base(a.name(n)).is_some())).map(|(at, ..)| *at).collect();
            let given = a.modules_given_at(&found, &aliased);
            // The binder a name `n` refers to in `env`, innermost first; or
            // whether a module's names come first, which may have it: one
            // whose shape is known and gives no value `n`, not.
            let innermost = |env: &Env, n: Sym, ns: Ns| -> Result<Option<usize>, ()> {
                for level in env.levels() {
                    match level {
                        Level::Rib(atoms) | Level::Earlier(atoms) => {
                            if let Some(b) = binder_named(atoms, n, ns) {
                                return Ok(Some(b));
                            }
                        }
                        Level::Shape(m) if ns == Ns::Value && given.get(m).is_some_and(|(vals, _)| !vals.contains(&n)) => {}
                        Level::Shape(_) => return Err(()),
                        Level::Cage(_) => {}
                    }
                }
                Ok(None)
            };
            // Every binder of `n` in `env`, innermost first, to `keep` if
            // it is one; or whether a module's names come first, which may
            // have it, as `innermost`.
            let every = |env: &Env, n: Sym, ns: Ns, keep: Option<usize>| -> Result<Vec<usize>, ()> {
                let mut out = Vec::new();
                for level in env.levels() {
                    match level {
                        Level::Rib(atoms) | Level::Earlier(atoms) => {
                            out.extend(binder_named(atoms, n, ns));
                            if keep.is_some() && out.last().copied() == keep {
                                return Ok(out);
                            }
                        }
                        Level::Shape(m) if ns == Ns::Value && given.get(m).is_some_and(|(vals, _)| !vals.contains(&n)) => {}
                        Level::Shape(_) => return Err(()),
                        Level::Cage(_) => {}
                    }
                }
                Ok(out)
            };
            // The binders at uses that would capture a name a file's own
            // macro introduces.
            let mut captors: HashSet<usize> = HashSet::default();
            for (at, env, _, _) in &found {
                let Kids::Ref(n, ns, free) = a.nodes[*at].kids else { continue };
                let Some(base) = alias_base(a.name(n)) else { continue };
                let def_env = alias_made(a.name(n)).and_then(|k| a.m.withs.def_envs.get(k));
                // Bound by the expansion, here or at the top level before.
                let bound = env.levels().any(|l| matches!(l, Level::Rib(atoms) | Level::Earlier(atoms) if binder_named(atoms, n, ns).is_some()));
                let global = !matches!(def_env, Some(DefEnv::Within)) && a.m.withs.shapes.top_has(n, ns == Ns::Desc);
                if bound || global {
                    continue;
                }
                // The one checker's assumption about a macro a template
                // defines (`m-from-def`, step 2f), confirmed: a name an
                // expansion wrote into the macro it defines, an alias of
                // its alias, is read where the macro that wrote it is
                // defined, which is where the macro it defined is.
                if confirm
                    && let Some(first) = alias_first(a.name(n)).filter(|k| Some(*k) != alias_made(a.name(n)))
                    && place_of(def_env) != place_of(a.m.withs.def_envs.get(first))
                {
                    return Err(crate::error::FxError::at(a.nodes[*at].syn.at(), format!("`{base}`, which an expansion wrote into a macro it defines, would be read where that macro is defined, not where the macro that wrote it is: the definition-site assumption fails (`FIXPT_MACRO_CONFIRM=0` turns this check off)")));
                }
                // Where its macro is defined: so written, which nothing
                // around it captures; in a file's own, the plain name, its
                // captor at the use renamed.
                // A binder at the use that would capture `x`, a value's or
                // `ns`'s, which the macro's expansion names as written:
                // noted, to be renamed.
                // Refused where a module's names come first, which may give
                // it: at the alias, in a module file; an instance's, at the
                // form, the alias in another file's text.
                // Each binder of `x` around the use but `keep`, the one the
                // expansion means, is a captor: renamed, every one, so that
                // none nearer than `keep` binds `x` once another is.
                let mut captured = |x: Sym, ns: Ns, inst: bool, keep: Option<usize>| -> R<()> {
                    let Ok(bs) = every(env, x, ns, keep) else {
                        let (span, what) = if inst { (form.at(), "the instance an imported macro names") } else { (a.nodes[*at].syn.at(), "which a macro of this file names") };
                        return Err(crate::error::FxError::at(span, format!("`{}`, {what}, where a `with` or `include` around its use may give it: not yet", a.interner.name(x))));
                    };
                    for b in bs {
                        if top.contains(&b) || Some(b) == keep {
                            continue;
                        }
                        // A `module`'s item, whose name is its label too, is
                        // not renamed: that would change what the module gives.
                        if module_item_named(form, &a.nodes[b].path.steps(), a.interner) {
                            let span = if inst { form.at() } else { a.nodes[*at].syn.at() };
                            return Err(crate::error::FxError::at(span, format!("`{}`, which an expansion here names as its macro has it, is an item of a `module` around the use, whose name is what the module gives, which renaming would change: not yet", a.interner.name(x))));
                        }
                        captors.insert(b);
                    }
                    Ok(())
                };
                let m = match def_env {
                    Some(DefEnv::Within) => {
                        if let Some(x) = a.interner.get(base) {
                            captured(x, ns, false, None)?;
                        }
                        Made::Plain(base.to_string())
                    }
                    None | Some(DefEnv::Top) => top_made(free, ns, base),
                    // A module's macro in its items: the item, so named,
                    // where nothing nearer binds it.
                    Some(DefEnv::ModuleInside { place }) => {
                        if let Some(x) = a.interner.get(base) {
                            let meant = inside_meant(&a, env, x, ns, *place);
                            captured(x, ns, false, meant)?;
                        }
                        Made::Plain(base.to_string())
                    }
                    Some(DefEnv::Module { name, items, shown, descs, shown_descs, around, around_unknown, opened, frame, .. }) => {
                        let x = a.interner.get(base);
                        let of = |set: &HashSet<Sym>| x.is_some_and(|x| set.contains(&x));
                        // A description, as a type's name is written: of
                        // the module it reaches, `(select P t)`.
                        let desc = ns == Ns::Desc && free == Free::Qualified;
                        // One its frame holds, through the frame; a
                        // description by its alias there.
                        let framed = frame
                            .as_ref()
                            .filter(|_| match (desc, ns) {
                                (true, _) => !of(shown_descs) && x.is_some_and(|x| super::frame_holds_desc(frame, x)),
                                (false, Ns::Value) => !of(shown) && x.is_some_and(|x| super::frame_holds(frame, x)),
                                (false, _) => false,
                            })
                            .map(|f| f.name);
                        let reached = framed.is_some() || if desc { of(shown_descs) } else { ns == Ns::Value && of(shown) };
                        let member = if desc && framed.is_some() { format!("%ft:{base}") } else { base.to_string() };
                        let selected = |m: Made| if desc { Made::Select(Box::new(m)) } else { m };
                        let at = a.nodes[*at].syn.at();
                        match (free, ns) {
                            (Free::Plain, _) => Made::Plain(base.to_string()),
                            // Through the path the use came by: each binder
                            // of its first name between the use and where
                            // the module is opened renamed.
                            // Opened by an expression no name holds: through
                            // `#%opened`, the module of the innermost `with`
                            // of an expression around, which nothing binds,
                            // none nearer than its own.
                            _ if reached && let Some(o) = opened && o.path.is_none() => {
                                let mut reached = false;
                                for level in env.levels() {
                                    let Level::Shape(m) = level else { continue };
                                    if a.nodes[*m].syn.at() == o.at {
                                        if !with_opened(&a.nodes, *m, a.interner) {
                                            return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, where the module is opened by an expression no name holds, not a `with`'s: not yet, bind the module to a name and open that")));
                                        }
                                        reached = true;
                                        break;
                                    }
                                    if with_opened(&a.nodes, *m, a.interner) {
                                        return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, where the module an expression makes is opened, within a `with` of another expression: not yet, bind the inner module to a name and open that")));
                                    }
                                }
                                if !reached {
                                    return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, where the module its use came by is not opened around it: not yet")));
                                }
                                selected(Made::Opened(framed, member))
                            }
                            _ if reached && let Some(o) = opened => {
                                let Some(path) = &o.path else { unreachable!("a path, the arm before taking none") };
                                let root = super::path_root(path[0], a.interner);
                                let mut reached = false;
                                for level in env.levels() {
                                    match level {
                                        Level::Rib(atoms) | Level::Earlier(atoms) => {
                                            let Some(b) = binder_named(atoms, root, Ns::Value) else { continue };
                                            if top.contains(&b) {
                                                continue;
                                            }
                                            if module_item_named(form, &a.nodes[b].path.steps(), a.interner) {
                                                return Err(crate::error::FxError::at(at, format!("`{}`, which an expansion here names as its macro has it, is an item of a `module` around the use, whose name is what the module gives, which renaming would change: not yet", a.interner.name(root))));
                                            }
                                            captors.insert(b);
                                        }
                                        Level::Shape(m) if a.nodes[*m].syn.at() == o.at => {
                                            reached = true;
                                            break;
                                        }
                                        Level::Shape(m) if given.get(m).is_some_and(|(vals, _)| !vals.contains(&root)) => {}
                                        Level::Shape(_) => {
                                            return Err(crate::error::FxError::at(at, format!("`{}`, the module a macro's use came by, where a `with` or `include` around the use may give it: not yet", a.interner.name(root))));
                                        }
                                        Level::Cage(_) => {}
                                    }
                                }
                                if !reached {
                                    return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, where the module its use came by is not opened around it: not yet")));
                                }
                                selected(Made::Through(path.iter().copied().chain(framed).collect(), member))
                            }
                            _ if reached => {
                                let Some(name) = name else {
                                    return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, where its use came by no module opened: not yet")));
                                };
                                captured(*name, Ns::Value, true, None)?;
                                selected(match framed {
                                    Some(f) => Made::Framed(*name, f, member),
                                    None => Made::Of(*name, member),
                                })
                            }
                            (_, Ns::Value) if of(items) => {
                                return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, is hidden in that module: not where the macro is used outside it")));
                            }
                            (_, Ns::Desc) if of(descs) => {
                                return Err(crate::error::FxError::at(at, format!("`{base}`, a description of a `module`'s, which a macro of it names: not yet where the macro is used outside it")));
                            }
                            // A name bound around the module: a slot of
                            // its frame, not yet (`TODO.md` §341, C's rest).
                            _ if x.is_some_and(|x| around.contains(&(x, ns))) => {
                                return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, is bound around the module: not yet where the macro is used outside it")));
                            }
                            _ if *around_unknown => {
                                return Err(crate::error::FxError::at(at, format!("`{base}`, which a macro of a `module` names, where a `with` or `include` around the module may give it: not yet where the macro is used outside it")));
                            }
                            _ => top_made(free, ns, base),
                        }
                    }
                    // An instance's value, `(with lib name)`, and its name
                    // as a type's module, `(select lib T)` (`InstanceType`):
                    // `lib` the importer's, which nothing at the use captures.
                    Some(DefEnv::File { shared, values, instance: true, .. }) if free == Free::Toplevel && a.interner.get(base).is_some_and(|v| values.contains(&v)) => {
                        captured(super::path_root(*shared, a.interner), Ns::Value, true, None)?;
                        Made::Of(*shared, base.to_string())
                    }
                    Some(DefEnv::File { shared, instance: true, frame: frame @ Some(f), .. }) if free == Free::Toplevel && a.interner.get(base).is_some_and(|v| super::frame_holds(frame, v)) => {
                        captured(super::path_root(*shared, a.interner), Ns::Value, true, None)?;
                        Made::Framed(*shared, f.name, base.to_string())
                    }
                    Some(DefEnv::File { shared, instance: true, .. }) if free == Free::Qualified && a.interner.get(base) == Some(*shared) => {
                        captured(super::path_root(*shared, a.interner), Ns::Value, true, None)?;
                        Made::Module(*shared)
                    }
                    Some(DefEnv::File { shared, values, frame, .. }) => match free {
                        Free::Toplevel if a.interner.get(base).is_some_and(|v| values.contains(&v)) => Made::Of(*shared, base.to_string()),
                        Free::Toplevel if let Some(f) = frame.as_ref().filter(|_| a.interner.get(base).is_some_and(|v| super::frame_holds(frame, v))) => Made::Framed(*shared, f.name, base.to_string()),
                        Free::Toplevel => Made::Of(fx, base.to_string()),
                        Free::Plain => Made::Plain(base.to_string()),
                        // A file's macro writes its descriptions through
                        // its module whole (`Action::ModuleType`).
                        _ => return Err(crate::error::FxError::at(a.nodes[*at].syn.at(), format!("`{base}`: a file's macro's description named apart from its module, not yet"))),
                    },
                };
                made.push((*at, m));
            }
            // Each captor renamed, and each reference to it.
            if !captors.is_empty() {
                let mut fresh: HashMap<usize, String> = HashMap::default();
                let mut sorted: Vec<usize> = captors.iter().copied().collect();
                super::sort_by_path(&mut sorted, |x| a.nodes[x].path, form);
                for b in sorted {
                    let Kids::Binder(n, _) = a.nodes[b].kids else { unreachable!("a binder") };
                    next_fresh += 1;
                    // Spelled apart from a template's fresh names, `%x:K.N`,
                    // and counted apart, as the FX-26 one counts them; with
                    // `§`, so no program's name is one (`TODO.md` §366: a
                    // raw symbol of the spelling was captured).
                    fresh.insert(b, format!("§{}~{key}.{next_fresh}", a.name(n)));
                }
                for (at, env, _, _) in &found {
                    let Kids::Ref(n, ns, _) = a.nodes[*at].kids else { continue };
                    if alias_base(a.name(n)).is_none()
                        && let Ok(Some(b)) = innermost(env, n, ns)
                        && let Some(f) = fresh.get(&b)
                    {
                        made.push((*at, Made::Plain(f.clone())));
                    }
                }
                made.extend(fresh.into_iter().map(|(b, f)| (b, Made::Plain(f))));
            }
            let at = |k: usize| (a.nodes[k].path, a.nodes[k].syn.at());
            for (r, m) in made {
                let (p, sp) = at(r);
                parts.push((p, sp, m));
            }
        }
        self.withs.captors = next_fresh;
        self.withs.shapes.aliases_defined.extend(defined);
        let mut written: HashMap<Path, Syn> = HashMap::default();
        for (p, span, m) in parts {
            let s = made_written(m, span, interner);
            written.insert(p, s);
        }
        Ok(written_at(form, Path::ROOT, &written))
    }
}

/// Where a macro is defined, as [`Macros::aliases_resolved`]'s
/// confirmation tells places apart (`macros-hygiene.fx`'s `place-of`): the
/// top level, within, a module's inside, each one place; a file by its
/// hidden global, a module by its tag.
fn place_of(e: Option<&DefEnv>) -> (u8, Option<Sym>) {
    match e {
        None | Some(DefEnv::Top) => (0, None),
        Some(DefEnv::File { shared, instance, .. }) => (if *instance { 3 } else { 1 }, Some(*shared)),
        Some(DefEnv::Within) => (2, None),
        Some(DefEnv::Module { tag, .. }) => (4, Some(*tag)),
        Some(DefEnv::ModuleInside { .. }) => (5, None),
    }
}

/// What `m` stands for at `span`, as written.
fn made_written(m: Made, span: At, interner: &mut Interner) -> Syn {
    let (with, toplevel) = (interner.intern("with"), interner.intern("#%toplevel"));
    match m {
        Made::TopDesc(n) => Syn::named(span, &format!("#%toplevel:{n}"), interner),
        Made::TopValue(n) => {
            let n = interner.intern(&n);
            Syn::lst(span, vec![Syn::symbol(span, with, interner), Syn::symbol(span, toplevel, interner), Syn::symbol(span, n, interner)])
        }
        Made::Plain(n) => Syn::named(span, &n, interner),
        Made::Module(m) => super::module_named(span, m, interner),
        Made::Through(path, n) => {
            let n = interner.intern(&n);
            let mut m = super::module_named(span, path[0], interner);
            for x in &path[1..] {
                m = Syn::lst(span, vec![Syn::symbol(span, with, interner), m, Syn::symbol(span, *x, interner)]);
            }
            Syn::lst(span, vec![Syn::symbol(span, with, interner), m, Syn::symbol(span, n, interner)])
        }
        Made::Opened(framed, n) => {
            let n = interner.intern(&n);
            let mut m = Syn::named(span, "#%opened", interner);
            if let Some(f) = framed {
                m = Syn::lst(span, vec![Syn::symbol(span, with, interner), m, Syn::symbol(span, f, interner)]);
            }
            Syn::lst(span, vec![Syn::symbol(span, with, interner), m, Syn::symbol(span, n, interner)])
        }
        Made::Of(m, n) => {
            let n = interner.intern(&n);
            let m = super::module_named(span, m, interner);
            Syn::lst(span, vec![Syn::symbol(span, with, interner), m, Syn::symbol(span, n, interner)])
        }
        Made::Framed(m, f, n) => {
            let n = interner.intern(&n);
            let m = super::module_named(span, m, interner);
            let inner = Syn::lst(span, vec![Syn::symbol(span, with, interner), m, Syn::symbol(span, f, interner)]);
            Syn::lst(span, vec![Syn::symbol(span, with, interner), inner, Syn::symbol(span, n, interner)])
        }
        Made::Select(m) => {
            let made = made_written(*m, span, interner);
            let parts = made.list().unwrap_or_default();
            Syn::lst(span, std::iter::once(Syn::named(span, "select", interner)).chain(parts[1..].iter().copied()).collect())
        }
    }
}

/// The top level's `base`, written as `free` says: a value, `(with
/// #%toplevel base)`; qualified (a description's name, a specification's),
/// `#%toplevel:base`; as written (a global's, which nothing shadows); a
/// `with`'s module, by its namespace `ns`.
fn top_made(free: Free, ns: Ns, base: &str) -> Made {
    match (free, ns) {
        (Free::Toplevel | Free::Inner, _) | (Free::Bound, Ns::Value) => Made::TopValue(base.to_string()),
        (Free::Qualified, _) | (Free::Bound, Ns::Desc) => Made::TopDesc(base.to_string()),
        (Free::Plain, _) => Made::Plain(base.to_string()),
    }
}

/// Whether `s` holds an alias, outside quotes.
fn has_alias(s: &Syn, interner: &Interner) -> bool {
    match &s.view() {
        V::Symbol(x) => alias_base(interner.name(*x)).is_some(),
        V::List { items, tail } => {
            let quoted = items.first().and_then(|h| h.sym()).is_some_and(|h| matches!(interner.name(h), "quote" | "quasiquote" | "%datum"));
            !quoted && (items.iter().any(|i| has_alias(i, interner)) || tail.as_ref().is_some_and(|t| has_alias(t, interner)))
        }
        _ => false,
    }
}

/// Whether `path`, in `form`, outermost step first, is a `(module …)`'s
/// item's but in a value's expression, `(define x [T] e)`'s `e`, a
/// `hide`'s items the module's (FX-26's `module-item-named?`, alike): a
/// binder there is what the module gives, which its name labels.
fn module_item_named(form: &Syn, path: &[bool], interner: &Interner) -> bool {
    let (mut s, mut p) = (*form, path);
    let head = |s: &Syn| s.list().and_then(|l| l.first().and_then(|h| h.sym())).map(|h| interner.name(h).to_string());
    loop {
        let Some(items) = s.list() else { return false };
        let k = p.iter().take_while(|b| !**b).count();
        let Some(next) = items.get(k).filter(|_| k < p.len()) else { return false };
        let rest = &p[k + 1..];
        if k == 0 || !matches!(head(&s).as_deref(), Some("module" | "hide")) {
            (s, p) = (*next, rest);
            continue;
        }
        // `next` is an item: a `hide`'s items are the module's; a value's
        // expression, past its name and type, binds none the module gives.
        let j = rest.iter().take_while(|b| !**b).count();
        match head(next).as_deref() {
            Some("hide") => (s, p) = (*next, rest),
            Some("define" | "define*") if j >= 2 && j < rest.len() => match next.list().and_then(|l| l.get(j).copied()) {
                Some(e) => (s, p) = (e, &rest[j + 1..]),
                None => return true,
            },
            _ => return true,
        }
    }
}

/// The binder name `x` of namespace `ns` means in `env`, a use's in the
/// items of the module at `place`, as a macro of the module defined there
/// means it: the innermost binder of `x` that is one of the module's items
/// or is around the module, none if no such binder (the top level's).
fn inside_meant(a: &Aligner, env: &Env, x: Sym, ns: Ns, place: At) -> Option<usize> {
    let module = a.nodes.iter().find(|n| n.syn.at() == place && n.syn.head_sym().is_some_and(|h| a.interner.name(h) == "module"))?;
    let (mpath, msyn) = (module.path, module.syn);
    let depth = mpath.steps().len();
    for level in env.levels() {
        let (Level::Rib(atoms) | Level::Earlier(atoms)) = level else { continue };
        for atom in atoms.iter() {
            let Atom::Lit(b, m) = atom else { continue };
            if *m != ns || !matches!(a.nodes[*b].kids, Kids::Binder(k, _) if k == x) {
                continue;
            }
            let p = a.nodes[*b].path;
            if !p.starts_with(mpath) || own_item(&msyn, &p.steps()[depth..], a.interner) {
                return Some(*b);
            }
        }
    }
    None
}

/// Whether `path`, from module `module`, outermost step first, is the name
/// one of its items binds, a `hide`'s within: a `define`'s or `define*`'s,
/// a `define-rec`'s binding's, or any of another definition's, which binds
/// none but what the module gives.
fn own_item(module: &Syn, path: &[bool], interner: &Interner) -> bool {
    let (mut s, mut p) = (*module, path);
    loop {
        let Some(items) = s.list() else { return false };
        let k = p.iter().take_while(|b| !**b).count();
        let Some(next) = items.get(k).filter(|_| k > 0 && k < p.len()) else { return false };
        let rest = &p[k + 1..];
        let j = rest.iter().take_while(|b| !**b).count();
        let h = next.head_sym().map(|h| interner.name(h));
        match h.map(|h| crate::macros::kernel_path(h).unwrap_or(h)) {
            Some("hide") => (s, p) = (*next, rest),
            Some("define" | "define*") => return j == 1 && rest.len() == 2,
            Some("define-rec") => return j >= 1 && rest.len() == j + 2 && rest[j + 1],
            _ => return true,
        }
    }
}

/// `s`, at `path`, with each part `written` holds at its path written so.
fn written_at(s: &Syn, path: Path, written: &HashMap<Path, Syn>) -> Syn {
    if let Some(w) = written.get(&path) {
        return w.clone();
    }
    match &s.view() {
        V::List { items, tail } => {
            // Each item's path, the car of the cdrs before it.
            let mut rest = path;
            let mut out = Vec::with_capacity(items.len());
            for i in items {
                out.push(written_at(i, rest.push(true), written));
                rest = rest.push(false);
            }
            let tail = tail.as_ref().map(|t| written_at(t, rest, written));
            Syn::of_list(s.at(), &out, tail)
        }
        _ => s.clone(),
    }
}
