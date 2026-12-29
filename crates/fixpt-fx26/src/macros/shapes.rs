//! Binding shapes (`docs/research/binding-shapes.md`, step 2): what a
//! module gives, by namespace, read from a program's syntax after its
//! expansion and before its types are known, so that what `with`,
//! `extend` and `include` bind is known where they are. Each such form has
//! its module's shape written into it, `(with m #:relied ((x …) (t …)) body
//! …)`, which the checkers hold to the module's type there: a shape is a
//! promise the checkers keep, never a guess the expander makes alone.
//!
//! Where a module's shape comes from (the design note's table): a
//! variable's, from what binds it (a `define` or `let` of a module
//! expression, or a binder whose type is written); a `module`'s, its items'
//! names; a file's, its items' (a function's that makes them, if it takes
//! module parameters); a `the`'s, its type's; a `moduleof`'s, its members';
//! a function's result's, its body's or its type's.

use super::{Aligner, Atom, Kids, Level, Macros, Ns, STy};
use super::paths::Path;
use crate::error::{FxError, R};
use fixpt_read::{Interner, Sym};
use crate::heap_syn::{At, Kept, Syn, V};
use fixpt_hash::HashMap;
use std::rc::Rc;

/// What a module gives, as expansion needs it: its values' names, each
/// with its own shape if it is known and is a module's (or a function's
/// that makes one); its descriptions' names (types, effects, functions of
/// descriptions, which share one scope). Or a function's that makes a
/// module of a shape: a functor, a file of module parameters.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Shape {
    /// A module's: and the macros it gives, each name with the name the
    /// expander has that macro by, `§syntax:key:name`, which no program
    /// writes: a macro member is identified by its definition (`TODO.md`
    /// §341, 5, C), so two shapes of one name for different macros differ.
    /// Each description with its kind, where it is known (`DescKind`).
    Module { vals: Vec<(Sym, Option<Rc<Shape>>)>, descs: Vec<Desc>, macros: Vec<(Sym, Sym)> },
    /// A function's: the shapes of its parameters and of its result, each
    /// where it is known, so that a shape in any position a value reaches
    /// a binder from is (a callback's parameter, `(-> ((-> (S) X)) Y)`).
    Fun { params: Vec<Option<Rc<Shape>>>, result: Option<Rc<Shape>> },
    /// A cell's, `(ref T r)`, that holds a value of a known shape: so that
    /// a module kept in one is opened where it is read, `(with (get c) …)`
    /// (TODO §304, Heist's should-work note, entry 17).
    Cell(Rc<Shape>),
    /// A product's, `(productof (f T) …)`: the fields of known shapes,
    /// each by its label, so that `(extract p f)` has `f`'s.
    Product(Vec<(Sym, Rc<Shape>)>),
}

/// A description's kind, as a frame's alias of it is written (`TODO.md`
/// §341, C's rest; `DescKind::alias`): an effect's or a type's (a
/// generative one's, a datatype's), and a function's parameters, each `(p
/// k)`, `k` as written. A module's shape carries each of its descriptions'
/// where it is known, so a macro of a module that a `with` of it is around
/// reaches what that `with` gives by the module's frame.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct DescKind {
    pub(crate) effect: bool,
    pub(crate) params: Rc<[(Sym, KindForm)]>,
}

/// A module's description: its name, its own shape (a module type's), its
/// kind.
pub(crate) type Desc = (Sym, Option<Rc<Shape>>, Option<DescKind>);

/// A kind as written: a word, or a list of kinds' forms.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum KindForm {
    Word(Sym),
    List(Rc<[KindForm]>),
}

impl KindForm {
    fn read(s: &Syn) -> Option<KindForm> {
        match s.view() {
            V::Symbol(n) => Some(KindForm::Word(n)),
            V::List { items, tail: None } => Some(KindForm::List(items.iter().map(KindForm::read).collect::<Option<_>>()?)),
            _ => None,
        }
    }

    fn written(&self, at: At, interner: &Interner) -> Syn {
        match self {
            KindForm::Word(n) => Syn::symbol(at, *n, interner),
            KindForm::List(xs) => Syn::lst(at, xs.iter().map(|x| x.written(at, interner)).collect()),
        }
    }
}

impl DescKind {
    /// The name description definition `def` defines, with its kind: a
    /// type's, a generative type's, a datatype's, an effect's, each `(…
    /// (name (p k) …) …)` a function's, or `(… name (dlambda ((p k) …)
    /// …))`; or, if `param`, a `plambda`'s parameter's, `(t type)` or `(e
    /// effect)`. None of another, nor of a parameter not so written.
    pub(crate) fn of(def: &Syn, param: bool, interner: &Interner) -> Option<(Sym, DescKind)> {
        let parts = def.list()?;
        let head = interner.name(parts.get(usize::from(param))?.sym()?);
        let effect = match (param, super::kernel_path(head).unwrap_or(head)) {
            (false, "define-type" | "define-generative" | "define-datatype" | "define-datatypes") | (true, "type") => false,
            (false, "define-effect") | (true, "effect") => true,
            _ => return None,
        };
        let target = if param { parts.first()? } else { parts.get(1)? };
        // Its parameters: `(name (p k) …)`'s, or a `dlambda`'s.
        let (n, params): (Sym, Vec<Syn>) = match (target.sym(), target.list()) {
            (Some(n), _) if param => (n, Vec::new()),
            (Some(n), _) => {
                let dl = parts.get(2).and_then(|d| d.list()).filter(|l| l.first().and_then(|h| h.sym()).is_some_and(|h| matches!(interner.name(h), "dlambda" | "#%fx::dlambda")));
                (n, dl.and_then(|l| l.get(1).and_then(|ps| ps.list())).unwrap_or_default())
            }
            (None, Some(l)) if !param => (l.first()?.sym()?, l[1..].to_vec()),
            _ => return None,
        };
        let params = params.iter().map(|p| DescKind::param(p)).collect::<Option<_>>()?;
        Some((n, DescKind { effect, params }))
    }

    /// A parameter `(p k)`, `k` a kind as written.
    fn param(p: &Syn) -> Option<(Sym, KindForm)> {
        match &p.list()?[..] {
            [p, k] => Some((p.sym()?, KindForm::read(k)?)),
            _ => None,
        }
    }

    /// The kind an abstract description of a module type has, `(abs n
    /// k)` or `(abs (n (p k) …) k)`, its parameters `params`, `k` the kind
    /// written `kind`: a type's or an effect's; none of a region's, a
    /// place's, or another written so.
    fn of_abs(params: &[Syn], kind: &Syn, interner: &Interner) -> Option<DescKind> {
        let effect = match interner.name(kind.sym()?) {
            "effect" => true,
            "region" | "place" => return None,
            _ => false,
        };
        Some(DescKind { effect, params: params.iter().map(DescKind::param).collect::<Option<_>>()? })
    }

    /// The item that aliases description `n` of this kind in a frame, at
    /// `at` (`Checker::desc_alias`, a file's): `(define-type %ft:t t)`, of
    /// a type; `(define-effect %ft:e e)`, of an effect; of a function of
    /// descriptions, `(define-type (%ft:f (p k) …) (f p …))`.
    pub(crate) fn alias(&self, n: Sym, at: At, interner: &mut Interner) -> Syn {
        let alias = interner.intern(&format!("§ft:{}", interner.name(n)));
        let w = Syn::named(at, if self.effect { "#%fx::define-effect" } else { "#%fx::define-type" }, interner);
        let name = Syn::symbol(at, n, interner);
        if self.params.is_empty() {
            return Syn::lst(at, vec![w, Syn::symbol(at, alias, interner), name]);
        }
        let params = self.params.iter().map(|(p, k)| Syn::lst(at, vec![Syn::symbol(at, *p, interner), k.written(at, interner)]));
        let head = Syn::lst(at, std::iter::once(Syn::symbol(at, alias, interner)).chain(params).collect());
        let applied = Syn::lst(at, std::iter::once(name).chain(self.params.iter().map(|(p, _)| Syn::symbol(at, *p, interner))).collect());
        Syn::lst(at, vec![w, head, applied])
    }
}

impl Shape {
    /// Its names, by namespace, as a set.
    fn name_set(&self) -> fixpt_hash::HashSet<(Sym, Ns)> {
        match self {
            Shape::Module { vals, descs, .. } => vals.iter().map(|(n, _)| (*n, Ns::Value)).chain(descs.iter().map(|(n, ..)| (*n, Ns::Desc))).collect(),
            Shape::Fun { .. } | Shape::Cell(_) | Shape::Product(_) => Default::default(),
        }
    }

    /// A function's shape, if anything of it is known.
    fn fun(params: Vec<Option<Rc<Shape>>>, result: Option<Rc<Shape>>) -> Option<Rc<Shape>> {
        (result.is_some() || params.iter().any(Option::is_some)).then(|| Rc::new(Shape::Fun { params, result }))
    }

    /// What a function of this shape makes, applied.
    fn result(&self) -> Option<Rc<Shape>> {
        match self {
            Shape::Fun { result, .. } => result.clone(),
            _ => None,
        }
    }

    /// Its `k`th parameter's shape, if it is a function's.
    pub(crate) fn param(&self, k: usize) -> Option<Rc<Shape>> {
        match self {
            Shape::Fun { params, .. } => params.get(k).cloned().flatten(),
            _ => None,
        }
    }

    /// Name `n`'s own shape, in namespace `ns`, if it gives one: a value
    /// that is a module, a type that is a module's.
    fn member(&self, n: Sym, ns: Ns) -> Option<Rc<Shape>> {
        let Shape::Module { vals, descs, .. } = self else { return None };
        if ns == Ns::Value {
            return vals.iter().find(|(v, _)| *v == n).and_then(|(_, s)| s.clone());
        }
        descs.iter().find(|(v, ..)| *v == n).and_then(|(_, s, _)| s.clone())
    }

    /// What a cell of this shape holds, if it is one.
    fn held(&self) -> Option<Rc<Shape>> {
        match self {
            Shape::Cell(x) => Some(x.clone()),
            _ => None,
        }
    }

    /// Field `f`'s shape, if this is a product's that knows it.
    fn field(&self, f: Sym) -> Option<Rc<Shape>> {
        let Shape::Product(fs) = self else { return None };
        fs.iter().find(|(g, _)| *g == f).map(|(_, x)| x.clone())
    }

    /// A product's shape of fields `fs`, those of known shapes, if any is.
    fn product(fs: Vec<(Sym, Option<Rc<Shape>>)>) -> Option<Rc<Shape>> {
        let known: Vec<(Sym, Rc<Shape>)> = fs.into_iter().filter_map(|(f, x)| Some((f, x?))).collect();
        (!known.is_empty()).then(|| Rc::new(Shape::Product(known)))
    }
}

/// A field's label, a name or a keyword (`#:f`).
fn label_of(s: &Syn) -> Option<Sym> {
    match s.view() {
        V::Symbol(n) | V::Keyword(n) => Some(n),
        _ => None,
    }
}

/// What a module opened gives, as a walk reads a list's head by it
/// (`Aligner::modules_given`): its values' names, and its macros', each with
/// the name the expander has the macro by.
pub(crate) type Given = (fixpt_hash::HashSet<Sym>, Vec<(Sym, Sym)>);

/// What a file gives, read before the program that loads it is expanded:
/// the shape of what `load-module` of it makes, and of the module
/// `load-moduleof` of it describes (the same, but for a file of module
/// parameters, whose value is a function of them).
#[derive(Clone, Debug, Default)]
pub(crate) struct FileShape {
    pub(crate) value: Option<Rc<Shape>>,
    pub(crate) module: Option<Rc<Shape>>,
    /// What to write into its forms, by path (`with_written`): held, as
    /// it lasts past code that runs.
    written: Option<Rc<HashMap<Path, Option<Kept>>>>,
}

/// The shapes to write into a form, by the path of each form that opens a
/// module: `None` where the module's shape is not known.
type Written = HashMap<Path, Option<Syn>>;

/// What a walk finds (`Macros::walked`).
#[derive(Default)]
struct Walked {
    written: Written,
    shape: Option<Rc<Shape>>,
    defined: Vec<(Sym, Ns, Option<Rc<Shape>>)>,
}

/// A file's forms as one form to walk: its one expression, `input`; or a
/// `module` of them.
fn file_form(forms: &[Syn], input: bool, interner: &mut Interner) -> Option<Syn> {
    match forms {
        [one] if input => Some(one.clone()),
        _ if input => None,
        [] => None,
        [first, ..] => {
            let span = first.at();
            Some(Syn::lst(span, std::iter::once(Syn::named(span, "module", interner)).chain(forms.iter().cloned()).collect()))
        }
    }
}

/// The shapes the top level's names have, each as its definition gives it
/// (`None`, a name whose shape is not known), kept from form to form.
#[derive(Clone, Debug, Default)]
pub(crate) struct TopShapes {
    vals: HashMap<Sym, Option<Rc<Shape>>>,
    descs: HashMap<Sym, Option<Rc<Shape>>>,
    /// The form of each description whose shape was not known where it was
    /// defined, to read it again where it is used: types are declared ahead
    /// of the values they may name (`Checker::declare_ahead`).
    desc_forms: HashMap<Sym, Kept>,
    /// How deep such forms are being read again, so that one that names
    /// itself ends.
    again: std::cell::Cell<usize>,
}

/// The shapes known from form to form: the top level's names', each file's
/// by its key (`load_key`), and the directory a file being read loads from.
#[derive(Clone, Debug, Default)]
pub(crate) struct Known {
    top: TopShapes,
    files: HashMap<String, FileShape>,
    dir: Option<std::path::PathBuf>,
    /// Each file's forms as they were read for its shape, by its path, for
    /// the parser to take rather than read the file again.
    read: HashMap<String, (String, Vec<Kept>)>,
    /// Each file's shown descriptions, by its key, each with the item that
    /// is a frame's alias of it (`Checker::desc_alias`).
    desc_aliases: HashMap<String, Vec<(String, String)>>,
    /// Each top-level form before and after its shapes were written, if
    /// they are kept (`Checker::keep_shapes_seen`).
    seen: Option<Vec<(String, String)>>,
    /// Each alias an expansion defined at the top level (`(define §~K.N:x
    /// …)`), a description's if marked: a name of its own wherever later
    /// forms name it (`Macros::aliases_resolved`).
    pub(crate) aliases_defined: fixpt_hash::HashSet<(Sym, bool)>,
    /// The shapes named by `define-syntax` (`(define-syntax s (modnames …))`,
    /// `binding-shapes.md`), each its `modnames` form, by its name.
    named: HashMap<Sym, Kept>,
    /// The top level's shapes as a program's expansion reads them, ahead of
    /// its check (`Macros::shaped_ahead`): of the forms it expanded so far,
    /// how many, after those the top level had (`TODO.md` §341, 5).
    /// And the place of the last of them, that the forms are these.
    ahead: Option<(TopShapes, usize, Option<At>)>,
    /// Every name a file's module gives a macro by (`file_macros_given`):
    /// a list it heads in what a module opens may be that macro's use,
    /// read by its scope (`TODO.md` §341, 5, C).
    pub(crate) macro_names: fixpt_hash::HashSet<Sym>,
}

/// What a module file's reading of its items put aside (`items_given_begun`).
pub(crate) struct ItemsGiven(Option<(TopShapes, usize, Option<At>)>, Option<Rc<HashMap<(Sym, Ns), Rc<Shape>>>>, Option<std::path::PathBuf>);

/// Where a binder's value comes from, for its shape: the expression it is
/// bound to, the type it is declared to have, or (a description's binder)
/// the description it is defined as.
enum Source {
    Value(usize),
    Typed(usize),
    /// A name an `import` takes from the module at a node.
    Member(usize, Sym),
    /// The `k`th parameter of the procedure type of a name, which the
    /// checker knows and no form the walk reads defines.
    Param(Sym, usize),
    /// Parameter `i` of the function given as argument `k` to the operator
    /// at a node.
    ArgParam(usize, usize, usize),
}

/// A module's names as they are gathered, a later one of a name in its
/// place.
#[derive(Default)]
struct Members {
    vals: Vec<(Sym, Option<Rc<Shape>>)>,
    descs: Vec<Desc>,
}

impl Members {
    /// Name `n`, a value's or a description's (`k` its kind), of shape `s`.
    fn add(&mut self, n: Sym, ns: Ns, s: Option<Rc<Shape>>, k: Option<DescKind>) {
        if ns == Ns::Value {
            self.vals.retain(|(m, _)| *m != n);
            self.vals.push((n, s));
        } else {
            self.descs.retain(|(m, ..)| *m != n);
            self.descs.push((n, s, k));
        }
    }
}

/// The shape a top-level value's type says it has, where the checker has
/// checked it: for a value whose definition the walk did not read.
///
/// Asked of a name in a namespace: a value's; a type's; or, given `k`, the
/// `k`th parameter's of the procedure type of that name.
pub(crate) type Global<'a> = Option<&'a dyn Fn(Sym, Ns, Option<usize>) -> Option<Rc<Shape>>>;

/// What a module was asked, by name and namespace, and its answers: what
/// the form that opens it relies on. `unknown` if its shape was not known
/// where a reference asked.
#[derive(Clone, Debug, Default)]
struct Asked {
    vals: Vec<(Sym, bool)>,
    descs: Vec<(Sym, bool)>,
    unknown: bool,
}

impl Asked {
    fn note(&mut self, n: Sym, ns: Ns, given: bool) {
        let list = if ns == Ns::Value { &mut self.vals } else { &mut self.descs };
        if !list.iter().any(|(m, _)| *m == n) {
            list.push((n, given));
        }
    }

    /// As written into a form (`#:relied`, `ast::Relied`): `((value …)
    /// (description …))`, the names asked of the module that it gives.
    /// What it was asked and does not give, the checkers find for
    /// themselves (each reference whose name the module's type gives, held
    /// to this list).
    fn written(&self, span: At, interner: &Interner) -> Syn {
        let given = |l: &[(Sym, bool)]| Syn::lst(span, l.iter().filter(|(_, g)| *g).map(|(n, _)| Syn::symbol(span, *n, interner)).collect());
        Syn::lst(span, vec![given(&self.vals), given(&self.descs)])
    }
}

/// A table made with a cheap hash, of the walk's own keys.
type Fast<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<crate::ast::IdHasher>>;

/// A run of an environment's levels, as a reference is looked up: ribs,
/// one table of their binders by name and namespace; or a module's names
/// (`Level::Shape`), with whether it is an `include`'s.
enum Segment {
    Ribs(Fast<(Sym, Ns), usize>),
    Shape(usize, bool),
}

/// What a name referred to is bound by: a binder, the module a `with` (or
/// `extend` or `include`) opens around it, or nothing here.
enum Res {
    Binder(usize),
    Member(usize, Sym, Ns),
    Free(Sym, Ns),
    /// Past a module whose shape is not known: what it is cannot be said.
    Unknown,
    /// `#%opened`, the module the innermost `with` of an expression
    /// around opens (`parse_with_form`), at its expression's node.
    Opened(usize),
}

/// The key a load of `path` is known by, read from directory `dir`: the
/// path resolved, as the checkers' `parse_load` makes it, `input:` before
/// it for a `load-input` file.
pub(crate) fn load_key(dir: Option<&std::path::Path>, path: &str, input: bool) -> (std::path::PathBuf, String) {
    let at = match dir {
        Some(d) if std::path::Path::new(path).is_relative() && crate::built_in_module(path).is_none() => d.join(path),
        _ => std::path::PathBuf::from(path),
    };
    let key = format!("{}{}", if input { "input:" } else { "" }, at.display());
    (at, key)
}

/// The frame named in `frame`, a frame's text (`Checker::frame_text`):
/// its name, the values it keeps, and the descriptions, by their own names
/// (each kept as `§ft:name`).
pub(crate) fn frame_names(frame: &str) -> Option<(String, Vec<String>, Vec<String>)> {
    use fixpt_read::Datum;
    let mut interner = Interner::new();
    let mut sources = fixpt_read::SourceMap::default();
    // The front end's own text, its frame's name `§frame:…` (`TODO.md` §366).
    let read = fixpt_read::read_string(&mut sources, &mut interner, "frame", frame, fixpt_read::SyntaxProfile::FX26_TRUSTED).ok()?;
    let items = |d: &Datum| match d {
        Datum::List { items, .. } => items.clone(),
        _ => Vec::new(),
    };
    let name = |d: &Datum| match d {
        Datum::Symbol(n) => Some(interner.name(*n).to_string()),
        _ => None,
    };
    let def = items(&read.first()?.datum);
    let n = name(&def.get(1)?.datum)?;
    let module = items(&items(&def.get(2)?.datum).get(2)?.datum);
    let (mut vals, mut descs) = (Vec::new(), Vec::new());
    for d in &module[1..] {
        let parts = items(&d.datum);
        let head = parts.first().and_then(|h| name(&h.datum));
        // A description's alias names it `§ft:name`, or `(%ft:name (p k) …)`.
        let named = parts.get(1).and_then(|x| name(&x.datum).or_else(|| items(&x.datum).first().and_then(|y| name(&y.datum))));
        match (head.as_deref(), named) {
            (Some("define"), Some(x)) => vals.push(x),
            (Some("define-type" | "define-effect"), Some(x)) => descs.extend(x.strip_prefix("§ft:").map(str::to_string)),
            _ => {}
        }
    }
    Some((n, vals, descs))
}

/// The name of the frame of the module file of text `text`
/// (`Checker::frame_text`): its own, so that no two files' meet where an
/// `include` brings them; and of its text, not of where it is read from, so
/// that it is the same from its source and from its `.fasl`, wherever.
pub(crate) fn frame_name(text: &str) -> String {
    format!("§frame:{:016x}", crate::fasl::digest(text))
}

/// The paths each `load-module`, `load-input`, `load-moduleof` and
/// `load-input-moduleof` in `s` names, with whether it is an input's.
pub(crate) fn loads_in(s: &Syn, interner: &Interner, out: &mut Vec<(String, bool)>) {
    let mut work = vec![*s];
    while let Some(s) = work.pop() {
        let Some((items, tail)) = s.parts() else { continue };
        let mut rest = items;
        let (h, p) = (rest.next(), rest.next());
        if let (Some(h), Some(p)) = (h.and_then(Syn::sym), p)
            && let Some(input) = match interner.name(h) {
                "load-module" | "load-moduleof" => Some(false),
                "load-input" | "load-input-moduleof" => Some(true),
                _ => None,
            }
            && let V::Str(p) = p.view()
        {
            out.push((p, input));
        }
        work.extend(items.chain(tail));
    }
}

/// `s` without the shapes written into it (`#:relied …`), as it was
/// expanded: what a program's walk reads.
pub(crate) fn unshaped(s: &Syn, interner: &Interner) -> Syn {
    let V::List { items, tail } = &s.view() else { return s.clone() };
    let mut out = Vec::with_capacity(items.len());
    let mut k = 0;
    while k < items.len() {
        if matches!(&items[k].view(), V::Keyword(w) if interner.name(*w) == "relied") && k == 2 {
            k += 2;
            continue;
        }
        out.push(unshaped(&items[k], interner));
        k += 1;
    }
    s.with_parts((items, *tail), &out, tail.as_ref().map(|t| unshaped(t, interner)))
}

/// Whether `s` writes what a module a form of it opens gives (`#:relied …`).
pub(crate) fn relied_in(s: &Syn, interner: &Interner) -> bool {
    let V::List { items, tail } = &s.view() else { return false };
    (items.len() > 3 && matches!(&items[2].view(), V::Keyword(w) if interner.name(*w) == "relied"))
        || items.iter().any(|i| relied_in(i, interner))
        || tail.as_ref().is_some_and(|t| relied_in(t, interner))
}

/// `new`, what `kernel_heads_written` made of `s` `unshaped`, with what `s`
/// writes of the modules it opens (`#:relied …`) written back, each at its
/// form's: found by walking the two alike, not by place, as the forms of
/// one expansion share a place (nested `with`s a template writes). The
/// walk only puts `§app` before a list's items, renames a list's head and
/// writes a name as a list (`apps_written`), so the lists match, but for
/// `§app`.
pub(crate) fn relied_back(s: &Syn, new: &Syn, interner: &Interner) -> Syn {
    let (V::List { items: old, tail: old_tail }, V::List { items, tail }) = (&s.view(), &new.view()) else { return new.clone() };
    let record = old.len() > 3 && matches!(&old[2].view(), V::Keyword(w) if interner.name(*w) == "relied");
    let bare: Vec<Syn> = old.iter().enumerate().filter(|(k, _)| !record || !(2..4).contains(k)).map(|(_, x)| *x).collect();
    let app = items.len() == bare.len() + 1 && items[0].sym().is_some_and(|h| interner.name(h) == "§app");
    let skip = usize::from(app);
    if items.len() != bare.len() + skip {
        debug_assert!(false, "kernel_heads_written changed a list's length");
        return new.clone();
    }
    let mut out: Vec<Syn> = items[..skip].to_vec();
    out.extend(bare.iter().zip(&items[skip..]).map(|(o, n)| relied_back(o, n, interner)));
    if record {
        out.splice(skip + 2..skip + 2, [old[2], old[3]]);
    }
    let t = match (old_tail, tail) {
        (Some(o), Some(n)) => Some(relied_back(o, n, interner)),
        (_, n) => *n,
    };
    new.with_parts((items, *tail), &out, t)
}

/// The forms that bind what the module at their first operand gives.
fn opens(head: &str) -> bool {
    matches!(head, "with" | "extend" | "include" | "import-with-syntax")
}

/// One walk's shapes: its aligned nodes, the environments the walk found
/// each name in, and what is known already (the top level's, files').
struct Shaper<'a, 'm> {
    a: &'a Aligner<'m>,
    top: &'a TopShapes,
    files: &'a HashMap<String, FileShape>,
    dir: Option<&'a std::path::Path>,
    /// A top-level value's shape as its checked type says (`Global`).
    global: Global<'a>,
    /// Each node's parent: the node of the list or form it is a part of.
    parent: Vec<Option<usize>>,
    envs: HashMap<usize, &'a super::Env>,
    /// What each module, by the node of its expression, was asked by the
    /// references that reached it (`resolve`): what is written into the
    /// form that opens it, and all it is held to.
    asked: HashMap<usize, Asked>,
    /// Each part of an environment as segments (`Segment`), made once a
    /// reference is looked up in it.
    segments: Fast<*const Vec<Level>, Rc<Vec<Segment>>>,
    /// Whether each node is in the module an `include` includes, which is
    /// not in the scope of what any `include` gives.
    in_included: Vec<bool>,
    /// Each shape's names by namespace, made once a shape is asked.
    names: HashMap<*const Shape, fixpt_hash::HashSet<(Sym, Ns)>>,
    /// Each node's shape as an expression (`false`) and as a type (`true`),
    /// once found; `None` while it is being found, so that a cycle finds
    /// none.
    memo: HashMap<(usize, bool), Option<Rc<Shape>>>,
}

impl<'a, 'm> Shaper<'a, 'm> {
    fn new(a: &'a Aligner<'m>, found: &'a super::Found, top: &'a TopShapes, files: &'a HashMap<String, FileShape>, dir: Option<&'a std::path::Path>, global: Global<'a>) -> Self {
        let mut parent = vec![None; a.nodes.len()];
        for (k, n) in a.nodes.iter().enumerate() {
            match &n.kids {
                Kids::Pair(x, y) => (parent[*x], parent[*y]) = (Some(k), Some(k)),
                Kids::Form(x) | Kids::Seq(x, _) => parent[*x] = Some(k),
                Kids::Desc(xs) => xs.iter().for_each(|x| parent[*x] = Some(k)),
                _ => {}
            }
        }
        let envs = found.iter().map(|(at, env, _, _)| (*at, env)).collect();
        let mut c = Shaper { a, top, files, dir, global, parent, envs, asked: HashMap::default(), segments: Fast::default(), in_included: Vec::new(), names: HashMap::default(), memo: HashMap::default() };
        c.in_included = c.included_nodes();
        c
    }

    fn name(&self, n: Sym) -> &'m str {
        let i: &'m Interner = self.a.interner;
        i.name(n)
    }

    fn head(&self, s: &Syn) -> Option<&'m str> {
        s.head_sym().map(|h| self.name(h))
    }

    /// Whether application node `at`'s operator is the primitive its name
    /// says: free, and no definition of the program's takes the name.
    fn primitive(&mut self, at: usize) -> bool {
        let Some(op) = self.elem(at, 0) else { return false };
        let Kids::Ref(n, Ns::Value, _) = self.a.nodes[op].kids else { return false };
        matches!(self.resolve(op, n, Ns::Value), Res::Free(..)) && !self.top.vals.contains_key(&n) && self.global_of(n, Ns::Value, None).is_none()
    }

    /// What the checker's types say of `n` (`Global`), without its own
    /// names.
    /// The shape of a file's hidden global, `§shared:key`, which a file's
    /// macro names its file's values through, where no top level has it (a
    /// module file's own walk): its file's (FX-26's `shared-shaped!`).
    fn shared(&self, n: Sym) -> Option<Rc<Shape>> {
        let key = self.name(n).strip_prefix("§shared:")?;
        self.files.get(key)?.value.clone()
    }

    fn global_of(&self, n: Sym, ns: Ns, k: Option<usize>) -> Option<Rc<Shape>> {
        self.global.and_then(|g| g(n, ns, k)).map(|s| self.own(&s))
    }

    /// Shape `s` without the checkers' own names (`%…`), which no program
    /// reads, as a type has them; but a file's frame (`§frame:…`, `TODO.md`
    /// §300), which its macros' expansions read.
    fn own(&self, s: &Rc<Shape>) -> Rc<Shape> {
        match &**s {
            Shape::Fun { params, result } => Rc::new(Shape::Fun {
                params: params.iter().map(|p| p.as_ref().map(|p| self.own(p))).collect(),
                result: result.as_ref().map(|r| self.own(r)),
            }),
            Shape::Module { vals, descs, macros } => {
                let mine = |n: &Sym| !self.name(*n).starts_with(fixpt_read::INTERNAL) || self.name(*n).starts_with("§frame:");
                Rc::new(Shape::Module {
                    vals: vals.iter().filter(|(n, _)| mine(n)).map(|(n, x)| (*n, x.as_ref().map(|x| self.own(x)))).collect(),
                    descs: descs.iter().filter(|(n, ..)| mine(n)).cloned().collect(),
                    macros: macros.clone(),
                })
            }
            Shape::Cell(x) => Rc::new(Shape::Cell(self.own(x))),
            Shape::Product(fs) => Rc::new(Shape::Product(fs.iter().map(|(f, x)| (*f, self.own(x))).collect())),
        }
    }

    /// The `k`th element of node `at`'s list.
    fn elem(&self, at: usize, k: usize) -> Option<usize> {
        self.elems(at).get(k).copied().flatten()
    }

    /// The nodes of node `at`'s list's elements, by position (`None` where
    /// no node is, as for a form's head).
    fn elems(&self, at: usize) -> Vec<Option<usize>> {
        let nodes = &self.a.nodes;
        let cars = |mut x: usize| {
            let mut out = Vec::new();
            while let Kids::Pair(a, d) = nodes[x].kids {
                out.push(Some(a));
                x = d;
            }
            out
        };
        match &nodes[at].kids {
            // An application's list is its own; a form's, its operands'.
            Kids::Form(x) if nodes[*x].path.len() == nodes[at].path.len() => cars(*x),
            Kids::Form(x) => std::iter::once(None).chain(cars(*x)).collect(),
            Kids::Pair(..) => cars(at),
            Kids::Desc(xs) => xs.iter().map(|x| Some(*x)).collect(),
            _ => Vec::new(),
        }
    }

    /// The list node `b` is an element of, and its place there.
    fn position(&self, b: usize) -> Option<(usize, usize)> {
        let nodes = &self.a.nodes;
        let p = self.parent[b]?;
        match &nodes[p].kids {
            Kids::Pair(a, _) if *a == b => {}
            Kids::Desc(xs) => return Some((p, xs.iter().position(|x| *x == b)?)),
            _ => return None,
        }
        let (mut top, mut i) = (p, 0);
        while let Some(q) = self.parent[top]
            && matches!(nodes[q].kids, Kids::Pair(_, d) if d == top)
        {
            (top, i) = (q, i + 1);
        }
        match self.parent[top] {
            Some(f) if matches!(nodes[f].kids, Kids::Form(x) if x == top) => Some((f, if nodes[top].path.len() == nodes[f].path.len() { i } else { i + 1 })),
            _ => Some((top, i)),
        }
    }

    /// What reference `at`, of `n` in namespace `ns`, is bound by.
    fn resolve(&mut self, at: usize, n: Sym, ns: Ns) -> Res {
        let Some(env) = self.envs.get(&at).copied() else { return Res::Free(n, ns) };
        let opened = ns == Ns::Value && self.name(n) == "#%opened";
        for chunk in env.0.iter().rev() {
            let segments = self.segments_of(chunk);
            for seg in segments.iter() {
                match seg {
                    // The module the innermost `with` of an expression around
                    // opens, which nothing else binds.
                    Segment::Shape(m, _) if opened && !self.a.nodes[at].path.starts_with(self.a.nodes[*m].path) && super::hygiene::with_opened(&self.a.nodes, *m, self.a.interner) => return Res::Opened(*m),
                    Segment::Ribs(index) => {
                        if let Some(b) = index.get(&(n, ns)) {
                            return Res::Binder(*b);
                        }
                    }
                    // A module's own expression is not in the scope of what
                    // it gives; nor is an `include`'s of what any includes,
                    // as the checkers make the modules included before the
                    // items.
                    Segment::Shape(m, _) if self.a.nodes[at].path.starts_with(self.a.nodes[*m].path) => {}
                    Segment::Shape(_, true) if self.in_included[at] => {}
                    // What the module gives: asked, and the answer kept, as
                    // what the form that opens it relies on.
                    Segment::Shape(m, _) => match self.exp(*m) {
                        Some(s) => {
                            let given = self.names.entry(Rc::as_ptr(&s)).or_insert_with(|| s.name_set()).contains(&(n, ns));
                            self.asked.entry(*m).or_default().note(n, ns, given);
                            if given {
                                return Res::Member(*m, n, ns);
                            }
                        }
                        None => {
                            self.asked.entry(*m).or_default().unknown = true;
                            return Res::Unknown;
                        }
                    },
                }
            }
        }
        Res::Free(n, ns)
    }

    /// Part `chunk` of an environment as segments, innermost first: each
    /// run of ribs one table, the innermost binder of a name its entry (a
    /// module's items bind a rib each); each module's names on its own.
    fn segments_of(&mut self, chunk: &Rc<Vec<Level>>) -> Rc<Vec<Segment>> {
        if let Some(s) = self.segments.get(&Rc::as_ptr(chunk)) {
            return s.clone();
        }
        // A part's own binders before the modules it opens: a module's
        // items before what its `include`s give, as the checkers read them.
        let nodes = &self.a.nodes;
        let mut ribs: Fast<(Sym, Ns), usize> = Fast::default();
        let mut shapes = Vec::new();
        for level in chunk.iter() {
            match level {
                Level::Rib(atoms) | Level::Earlier(atoms) => {
                    for x in atoms.iter() {
                        if let Atom::Lit(b, m) = x
                            && let Kids::Binder(k, _) = nodes[*b].kids
                        {
                            ribs.entry((k, *m)).or_insert(*b);
                        }
                    }
                }
                Level::Shape(m) => shapes.push(Segment::Shape(*m, self.included(*m))),
                Level::Cage(_) => {}
            }
        }
        let mut out = vec![Segment::Ribs(ribs)];
        out.extend(shapes);
        let out = Rc::new(out);
        self.segments.insert(Rc::as_ptr(chunk), out.clone());
        out
    }

    /// Each node, whether it is in a module an `include` includes.
    fn included_nodes(&self) -> Vec<bool> {
        let nodes = &self.a.nodes;
        let mut marked = vec![false; nodes.len()];
        let mut work = Vec::new();
        for (k, node) in nodes.iter().enumerate() {
            if matches!(node.kids, Kids::Form(_)) && self.head(&node.syn) == Some("include")
                && let Some(m) = self.elem(k, 1)
            {
                work.push(m);
            }
        }
        while let Some(x) = work.pop() {
            if std::mem::replace(&mut marked[x], true) {
                continue;
            }
            match &nodes[x].kids {
                Kids::Pair(a, d) => work.extend([*a, *d]),
                Kids::Form(y) | Kids::Seq(y, _) => work.push(*y),
                Kids::Desc(ys) => work.extend(ys.iter().copied()),
                _ => {}
            }
        }
        marked
    }

    /// Whether node `m` is the module an `include` includes.
    fn included(&self, m: usize) -> bool {
        self.position(m).is_some_and(|(f, i)| i == 1 && self.head(&self.a.nodes[f].syn) == Some("include"))
    }

    /// Top-level description `n`'s shape, its form read again now that
    /// what it names may be known.
    fn desc_again(&self, n: Sym) -> Option<Rc<Shape>> {
        let form = &self.top.desc_forms.get(&n)?.get();
        if self.top.again.get() > 4 {
            return None;
        }
        self.top.again.set(self.top.again.get() + 1);
        let walked = self.a.m.walked(form, true, self.global, self.a.interner);
        self.top.again.set(self.top.again.get() - 1);
        walked.ok()?.defined.into_iter().find(|(m, ns, _)| *m == n && *ns == Ns::Desc).and_then(|(_, _, s)| s)
    }

    /// Where binder `b`'s value comes from: the binding form it is in, by
    /// its place there.
    fn source(&self, b: usize) -> Option<Source> {
        let (q, i) = self.position(b)?;
        // A lambda's parameter of no type of its own: the procedure type
        // the lambda is declared at says it.
        if let Some((f, 1)) = self.position(q)
            && self.head(&self.a.nodes[f].syn) == Some("lambda")
        {
            return self.declared_param(f, i).or_else(|| self.argument_param(f, i));
        }
        // A description function's name, `(define-type (f (a kind) …) T)`:
        // `T`, whatever it is given.
        if let (0, Some((d, 1))) = (i, self.position(q))
            && self.head(&self.a.nodes[d].syn) == Some("define-type")
        {
            return Some(Source::Typed(self.elem(d, 2)?));
        }
        let list = &self.a.nodes[q].syn;
        let items = list.list()?;
        match (self.head(list), i, items.len()) {
            (Some("define"), 1, 3) => Some(Source::Value(self.elem(q, 2)?)),
            (Some("define" | "define*"), 1, 4) => Some(Source::Typed(self.elem(q, 2)?)),
            (Some("define-type"), 1, 3) => Some(Source::Typed(self.elem(q, 2)?)),
            (Some("import"), 2.., _) => match self.a.nodes[b].kids {
                Kids::Binder(n, Ns::Value) => Some(Source::Member(self.elem(q, 1)?, n)),
                _ => None,
            },
            // An element of a list of bindings, `(x e)`, `(x T)`, `(x T e)`:
            // which, by the form whose operand the list is.
            (_, 0, 2..=3) => {
                let (r, _) = self.position(q)?;
                let (f, k) = self.position(r)?;
                let form = &self.a.nodes[f].syn;
                let second = self.elem(q, 1)?;
                match (self.head(form), k) {
                    (Some("let" | "let*" | "par"), 1) => Some(Source::Value(second)),
                    (Some("letrec" | "lambda" | "module-parameters"), 1) | (Some("rlambda"), 2) => Some(Source::Typed(second)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The type node of parameter `k` of lambda `f`, as the type the
    /// lambda is declared at writes it: a typed `define`'s or a `the`'s,
    /// through `plambda`s, in a `subr` or `->` under `poly`s.
    /// Parameter `i` of lambda `f` given as an argument of an application:
    /// the parameter's shape the operator's shape says its argument's
    /// function is given (a positive place of the operator's type).
    fn argument_param(&self, f: usize, i: usize) -> Option<Source> {
        let (app, j) = self.position(f)?;
        let op = self.operator(app)?;
        (j >= 1).then_some(Source::ArgParam(op, j - 1, i))
    }

    fn declared_param(&self, f: usize, k: usize) -> Option<Source> {
        let mut at = f;
        let t = loop {
            let (p, i) = self.position(at)?;
            match (self.head(&self.a.nodes[p].syn), i) {
                (Some("plambda"), 2) => at = p,
                (Some("define" | "define*"), 3) => break self.elem(p, 2)?,
                (Some("the"), 2) => break self.elem(p, 1)?,
                _ => return None,
            }
        };
        let mut t = t;
        loop {
            let syn = &self.a.nodes[t].syn;
            // A procedure type by its name: its parameter, as the checker
            // has the type.
            if let Some(n) = syn.sym() {
                return Some(Source::Param(n, k));
            }
            let items = syn.list()?;
            let params = match self.head(syn)? {
                // Each member a type of the procedure: its first's says,
                // and the checker holds the others to the shape.
                "allof" => {
                    t = self.elem(t, 1)?;
                    continue;
                }
                "poly" => {
                    t = self.elem(t, items.len() - 1)?;
                    continue;
                }
                "->" => self.elem(t, 1)?,
                "subr" => self.elem(t, if items.get(1).is_some_and(|c| self.head(c) == Some("conv")) { 3 } else { 2 })?,
                _ => return None,
            };
            let p = self.elem(params, k)?;
            // A dependent parameter, `(c : T)`: its type.
            return match self.a.nodes[p].syn.list().as_deref() {
                Some([_, c, _]) if c.sym().is_some_and(|c| self.name(c) == ":") => self.elem(p, 2).map(Source::Typed),
                _ => Some(Source::Typed(p)),
            };
        }
    }

    fn binder(&mut self, b: usize) -> Option<Rc<Shape>> {
        match self.source(b)? {
            Source::Value(e) => self.exp(e),
            Source::Typed(t) => self.ty(t),
            Source::Member(m, n) => self.exp(m)?.member(n, Ns::Value),
            Source::Param(n, k) => self.global_of(n, Ns::Desc, Some(k)),
            Source::ArgParam(op, k, i) => self.exp(op)?.param(k)?.param(i),
        }
    }

    /// The kind of description binder `b`, as its definition says it, or
    /// its `plambda`'s parameter's form, `(t type)` or `(e effect)`
    /// (`DescKind::of`; as `around_desc_def`): none of another.
    fn binder_kind(&self, b: usize) -> Option<DescKind> {
        let a = self.a;
        // A group's member's: as that datatype's own definition.
        let group = |d: usize| a.nodes[d].syn.list().filter(|_| self.head(&a.nodes[d].syn).is_some_and(|h| super::kernel_path(h).unwrap_or(h) == "define-datatypes")).map(|l| l[0]);
        if let Some((q, 0)) = self.position(b) {
            let member = match self.position(q) {
                Some((d, 1..)) if group(d).is_some() => Some((d, q)),
                Some((m, 0)) => self.position(m).filter(|(d, j)| *j >= 1 && group(*d).is_some()).map(|(d, _)| (d, m)),
                _ => None,
            };
            if let Some((d, m)) = member {
                let member = &a.nodes[m].syn;
                let alone = Syn::lst(member.at(), std::iter::once(group(d)?).chain(member.list()?).collect());
                return DescKind::of(&alone, false, a.interner).map(|(_, k)| k);
            }
        }
        let defining = |d: usize| self.head(&a.nodes[d].syn).is_some_and(|h| matches!(super::kernel_path(h).unwrap_or(h), "define-type" | "define-effect" | "define-generative" | "define-datatype"));
        let (q, i) = self.position(b)?;
        let (d, param) = match (i, self.position(q)) {
            (1, _) if defining(q) => (q, false),
            // A function's, `(define-type (f (p k) …) …)`.
            (0, Some((d, 1))) if defining(d) => (d, false),
            // A `plambda`'s parameter, `(t k)`, of the list its second is.
            (0, Some((ps, _))) => {
                let (l, 1) = self.position(ps)? else { return None };
                let h = self.head(&a.nodes[l].syn)?;
                if super::kernel_path(h).unwrap_or(h) != "plambda" {
                    return None;
                }
                (q, true)
            }
            _ => return None,
        };
        DescKind::of(&a.nodes[d].syn, param, a.interner).map(|(_, k)| k)
    }

    /// The shape of what a reference, at `at`, of `n` refers to.
    fn reference(&mut self, at: usize, n: Sym, ns: Ns) -> Option<Rc<Shape>> {
        match self.resolve(at, n, ns) {
            Res::Binder(b) => self.binder(b),
            Res::Member(m, n, ns) => self.exp(m)?.member(n, ns),
            // A top-level name: as its definition's walk found it, or as
            // the checker found its type, which a definition read from a
            // fasl, or a file's hidden global, has alone.
            Res::Free(n, Ns::Value) => self.top.vals.get(&n).cloned().flatten().or_else(|| self.global_of(n, Ns::Value, None)).or_else(|| self.shared(n)),
            Res::Free(n, Ns::Desc) => match self.top.descs.get(&n).cloned().flatten() {
                Some(s) => Some(s),
                None => self.desc_again(n).or_else(|| self.global_of(n, Ns::Desc, None)),
            },
            Res::Unknown => None,
            Res::Opened(m) => self.exp(m),
        }
    }

    /// The shape of expression node `at`, if it makes a module (or a
    /// function that makes one) whose shape is known.
    fn exp(&mut self, at: usize) -> Option<Rc<Shape>> {
        self.memoized(at, false, |c| c.exp_found(at))
    }

    fn ty(&mut self, at: usize) -> Option<Rc<Shape>> {
        self.memoized(at, true, |c| c.ty_found(at))
    }

    fn memoized(&mut self, at: usize, ty: bool, find: impl FnOnce(&mut Self) -> Option<Rc<Shape>>) -> Option<Rc<Shape>> {
        if let Some(s) = self.memo.get(&(at, ty)) {
            return s.clone();
        }
        self.memo.insert((at, ty), None);
        let s = find(self);
        self.memo.insert((at, ty), s.clone());
        s
    }

    fn exp_found(&mut self, at: usize) -> Option<Rc<Shape>> {
        let a = self.a;
        let node = &a.nodes[at];
        match node.kids {
            Kids::Ref(n, ns, _) => return self.reference(at, n, ns),
            Kids::Binder(..) => return self.binder(at),
            _ => {}
        }
        let syn = &node.syn;
        let items = syn.list()?;
        let e = self.elems(at);
        let last = e.last().copied().flatten().filter(|_| items.len() > 1);
        match self.head(syn) {
            Some("module") => self.module(&e[1..]),
            Some(h @ ("load-module" | "load-input")) => {
                let V::Str(p) = &items.get(1)?.view() else { return None };
                let (_, key) = load_key(self.dir, p, h == "load-input");
                self.files.get(&key)?.value.clone()
            }
            Some("the") => self.ty(e.get(1).copied().flatten()?),
            Some("extend") => {
                let (Shape::Module { vals: v0, descs: d0, macros: m0 }, Shape::Module { vals: v1, descs: d1, macros: m1 }) =
                    (&*self.exp(e.get(1).copied().flatten()?)?, &*self.exp(e.last().copied().flatten()?)?)
                else {
                    return None;
                };
                let mut vals: Vec<_> = v0.iter().filter(|(n, _)| !v1.iter().any(|(m, _)| m == n)).cloned().collect();
                vals.extend(v1.iter().cloned());
                let mut descs: Vec<_> = d0.iter().filter(|(n, ..)| !d1.iter().any(|(m, ..)| m == n)).cloned().collect();
                descs.extend(d1.iter().cloned());
                let mut macros: Vec<_> = m0.iter().filter(|(n, _)| !m1.iter().any(|(m, _)| m == n)).copied().collect();
                macros.extend(m1.iter().copied());
                Some(Rc::new(Shape::Module { vals, descs, macros }))
            }
            // `(with #%toplevel name)`: the top level's.
            Some("with") if items.len() == 3 && items[1].sym().is_some_and(|m| self.name(m) == "#%toplevel") => {
                self.top.vals.get(&items[2].sym()?).cloned().flatten()
            }
            Some("with" | "let" | "let*" | "letrec" | "begin" | "letregion" | "letfreeze" | "letrena" | "letreap" | "plambda" | "dlambda") => self.exp(last?),
            Some("proj") => self.exp(e.get(1).copied().flatten()?),
            // A product's fields, `(product (f e) …)`, and one of them,
            // `(extract p f)`: each label a name or a keyword.
            Some("product") => {
                let mut fs = Vec::new();
                for (k, f) in items.iter().enumerate().skip(1) {
                    // A field not so written has no shape here, as FX-26's
                    // `fields-shapes` has none.
                    let Some(label) = f.list().and_then(|ps| label_of(ps.first()?)) else { continue };
                    fs.push((label, e[k].and_then(|x| self.elem(x, 1)).and_then(|x| self.exp(x))));
                }
                Shape::product(fs)
            }
            Some("extract") if items.len() == 3 => self.exp((*e.get(1)?)?)?.field(label_of(&items[2])?),
            // The primitives `new` and `get`, where no definition takes
            // their names: a cell of what it is given, what a cell holds.
            Some(h @ ("new" | "get")) if items.len() >= 2 && self.primitive(at) => {
                let x = self.exp((*e.get(1)?)?)?;
                if h == "new" { Some(Rc::new(Shape::Cell(x))) } else { x.held() }
            }
            Some("if") if items.len() == 4 => {
                let (a, b) = (self.exp((*e.get(2)?)?)?, self.exp((*e.get(3)?)?)?);
                (a == b).then_some(a)
            }
            Some(h @ ("lambda" | "rlambda")) => {
                let formals = e.get(if h == "lambda" { 1 } else { 2 }).copied().flatten();
                let params = formals.map(|f| self.formals(f)).unwrap_or_default();
                let result = last.and_then(|x| self.exp(x));
                Shape::fun(params, result)
            }
            // An application: its operator's result.
            _ => self.exp(self.operator(at)?)?.result(),
        }
    }

    /// The shapes of a procedure type's parameters, node `ps` their list,
    /// each a type or a dependent `(c : T)`.
    fn param_types(&mut self, ps: usize) -> Vec<Option<Rc<Shape>>> {
        let a = self.a;
        let mut out = Vec::new();
        for p in self.elems(ps) {
            let t = p.and_then(|p| match a.nodes[p].syn.list().as_deref() {
                Some([_, c, _]) if c.sym().is_some_and(|c| self.name(c) == ":") => self.elem(p, 2),
                _ => Some(p),
            });
            out.push(t.and_then(|t| self.ty(t)));
        }
        out
    }

    /// The shapes of a lambda's parameters, node `f` its formals: a typed
    /// one's type's, an untyped one's as its binder has it.
    fn formals(&mut self, f: usize) -> Vec<Option<Rc<Shape>>> {
        let a = self.a;
        let mut out = Vec::new();
        for p in self.elems(f) {
            out.push(p.and_then(|p| match a.nodes[p].kids {
                Kids::Binder(..) => self.binder(p),
                _ => self.elem(p, 1).and_then(|t| self.ty(t)),
            }));
        }
        out
    }

    /// The node of application `at`'s operator.
    fn operator(&self, at: usize) -> Option<usize> {
        let Kids::Form(x) = self.a.nodes[at].kids else { return None };
        match self.a.nodes[x].kids {
            Kids::Pair(f, _) if self.a.nodes[x].path == self.a.nodes[at].path => Some(f),
            _ => None,
        }
    }

    /// The shape of the module whose items are the nodes `items`: the names
    /// each exports, but a `hide`'s and a `module-parameters`'.
    fn module(&mut self, items: &[Option<usize>]) -> Option<Rc<Shape>> {
        let (mut given, mut hidden) = (Members::default(), Members::default());
        let mut macros = Vec::new();
        let a = self.a;
        for x in items {
            let x = (*x)?;
            let head = self.head(&a.nodes[x].syn);
            // A module's macro, by the name what opens the module has it by
            // (`Macros::module_syntax_written`), its items' name made that
            // where the form is expanded still (`Withs::module_outside`),
            // none of a hidden one.
            if head == Some("§module-syntax") {
                let l = a.nodes[x].syn.list().unwrap_or_default();
                if let [_, n, i] = &l[..]
                    && let (Some(n), Some(i)) = (n.sym(), i.sym())
                {
                    match a.m.withs.module_outside.get(&i) {
                        Some(Some(o)) => macros.push((n, *o)),
                        Some(None) => {}
                        None => macros.push((n, i)),
                    }
                }
                continue;
            }
            // A macro's name, which a walk binds as a value's, is a macro
            // member, which the expander gives the shape of a file's
            // (`Macros::file_macros_given`; `TODO.md` §341, 5, C).
            if matches!(head, Some("module-parameters" | "define-syntax" | "define-syntax-rec")) {
                continue;
            }
            let Kids::Form(f) = a.nodes[x].kids else { continue };
            let Some((b, r)) = &a.nodes[f].export else { continue };
            let levels = a.eval(b, *r, a.nodes[x].syn.at()).ok()?;
            let mut got = Members::default();
            for level in levels {
                match level {
                    Level::Rib(atoms) | Level::Earlier(atoms) => {
                        for atom in atoms.iter().cloned() {
                            let Atom::Lit(b, ns) = atom else { continue };
                            let Kids::Binder(n, _) = a.nodes[b].kids else { continue };
                            let s = self.binder(b);
                            let k = if ns == Ns::Desc { self.binder_kind(b) } else { None };
                            got.add(n, ns, s, k);
                        }
                    }
                    Level::Shape(m) => {
                        let Shape::Module { vals, descs, .. } = &*self.exp(m)? else { return None };
                        for (n, s) in vals {
                            got.add(*n, Ns::Value, s.clone(), None);
                        }
                        for (n, s, k) in descs {
                            got.add(*n, Ns::Desc, s.clone(), k.clone());
                        }
                    }
                    Level::Cage(_) => return None,
                }
            }
            // What a `hide` holds is no name the module gives, nor is any
            // name it gives, though the module define it too (as the
            // checkers' `hiding` leaves out each name marked).
            let into = if head == Some("hide") { &mut hidden } else { &mut given };
            for (n, s) in got.vals {
                into.add(n, Ns::Value, s, None);
            }
            for (n, s, k) in got.descs {
                into.add(n, Ns::Desc, s, k);
            }
        }
        given.vals.retain(|(n, _)| !hidden.vals.iter().any(|(m, _)| m == n));
        given.descs.retain(|(n, ..)| !hidden.descs.iter().any(|(m, ..)| m == n));
        Some(Rc::new(Shape::Module { vals: given.vals, descs: given.descs, macros }))
    }

    /// The shape of `(modnames member …)`, its members `members`: each
    /// value's name (`x`, `(val x)`), a module's with its own shape
    /// (`(modnames m member …)`), each description's (`(abs t)`, `(desc u)`,
    /// `(eff e)`, an effect's kind known).
    fn modnames_shape(&self, members: &[Syn]) -> Option<Rc<Shape>> {
        let (mut vals, mut descs) = (Vec::new(), Vec::new());
        for m in members {
            if let Some(n) = m.sym() {
                vals.push((n, None));
                continue;
            }
            let l = m.list()?;
            let [w, n, rest @ ..] = &l[..] else { return None };
            let n = n.sym()?;
            match self.name(w.sym()?) {
                "val" => vals.push((n, None)),
                "modnames" => vals.push((n, self.modnames_shape(rest))),
                "abs" | "desc" => descs.push((n, None, None)),
                "eff" => descs.push((n, None, Some(DescKind { effect: true, params: Rc::from([]) }))),
                _ => return None,
            }
        }
        Some(Rc::new(Shape::Module { vals, descs, macros: Vec::new() }))
    }

    fn ty_found(&mut self, at: usize) -> Option<Rc<Shape>> {
        let a = self.a;
        let node = &a.nodes[at];
        if let Kids::Ref(n, Ns::Desc, _) = node.kids {
            return self.reference(at, n, Ns::Desc);
        }
        // A template's free description name, the top level's, qualified.
        if let Some(n) = node.syn.sym()
            && let Some(x) = self.name(n).strip_prefix("#%toplevel:")
        {
            let x = self.a.interner.get(x)?;
            return self.top.descs.get(&x).cloned().flatten().or_else(|| self.desc_again(x));
        }
        let syn = &node.syn;
        let items = syn.list()?;
        let e = self.elems(at);
        match self.head(syn)? {
            // A shape written (`binding-shapes.md`): the names it gives.
            "modnames" => self.modnames_shape(&items[1..]),
            "moduleof" => {
                let (mut vals, mut descs) = (Vec::new(), Vec::new());
                for (k, m) in items.iter().enumerate().skip(1) {
                    let parts = m.list()?;
                    let word = parts.first()?.sym().map(|w| self.name(w))?;
                    // A label written as a keyword, `(abs #:t u type)`: its
                    // binder after it, its type one part further on.
                    let keyword = match parts.get(1)?.view() {
                        crate::heap_syn::V::Keyword(k) => Some(k),
                        _ => None,
                    };
                    let at = if keyword.is_some() && word != "val" && parts.len() == 4 { 3 } else { 2 };
                    let names: Vec<Sym> = match (parts.get(1)?.sym().or(keyword), parts.get(1)?.list()) {
                        (Some(n), _) => vec![n],
                        (None, Some(ns)) if word == "abs" => ns.iter().filter_map(|n| n.sym()).take(if ns.iter().all(|n| n.sym().is_some()) { usize::MAX } else { 1 }).collect(),
                        (None, Some(ns)) => vec![ns.first()?.sym()?],
                        _ => return None,
                    };
                    match word {
                        "val" => {
                            let t = e[k].and_then(|x| self.elem(x, at));
                            let s = t.and_then(|t| self.ty(t));
                            vals.push((names[0], s));
                        }
                        // Its kind as written, `(abs t k)`, `(abs (t u) k)`,
                        // `(abs (f (p k) …) k)`.
                        "abs" => {
                            let ps = parts[1].list().filter(|l| !l.iter().all(|n| n.sym().is_some())).map(|l| l[1..].to_vec()).unwrap_or_default();
                            let kind = parts.get(at).and_then(|k| DescKind::of_abs(&ps, k, self.a.interner));
                            descs.extend(names.into_iter().map(|n| (n, None, kind.clone())));
                        }
                        "desc" => {
                            let t = e[k].and_then(|x| self.elem(x, at));
                            let s = t.and_then(|t| self.ty(t));
                            descs.push((names[0], s, None));
                        }
                        _ => return None,
                    }
                }
                Some(Rc::new(Shape::Module { vals, descs, macros: Vec::new() }))
            }
            h @ ("load-moduleof" | "load-input-moduleof") => {
                let V::Str(p) = &items.get(1)?.view() else { return None };
                let (_, key) = load_key(self.dir, p, h == "load-input-moduleof");
                self.files.get(&key)?.module.clone()
            }
            "restrict" => {
                let Shape::Module { vals, descs, .. } = &*self.ty(e.get(1).copied().flatten()?)? else { return None };
                let kept: Vec<Sym> = items[2..].iter().filter_map(|n| n.sym()).collect();
                Some(Rc::new(Shape::Module {
                    vals: vals.iter().filter(|(n, _)| kept.contains(n)).cloned().collect(),
                    descs: descs.iter().filter(|(n, ..)| kept.contains(n)).cloned().collect(),
                    macros: Vec::new(),
                }))
            }
            "poly" => self.ty(e.last().copied().flatten()?),
            // A cell of a known shape, `(ref T r)`; a product's fields.
            "ref" if items.len() >= 2 => Some(Rc::new(Shape::Cell(self.ty((*e.get(1)?)?)?))),
            "productof" => {
                let mut fs = Vec::new();
                for (k, f) in items.iter().enumerate().skip(1) {
                    let Some(parts) = f.list() else { continue };
                    let Some(label) = parts.first().and_then(label_of) else { continue };
                    fs.push((label, e[k].and_then(|x| self.elem(x, parts.len() - 1)).and_then(|x| self.ty(x))));
                }
                Shape::product(fs)
            }
            // A type a module gives: its own shape, if it is a module's.
            "select" if items.len() == 3 => {
                let n = items[2].sym()?;
                self.exp((*e.get(1)?)?)?.member(n, Ns::Desc)
            }
            "->" if items.len() == 3 => {
                let params = self.param_types((*e.get(1)?)?);
                Shape::fun(params, self.ty((*e.get(2)?)?))
            }
            "subr" => {
                let conv = items.get(1).is_some_and(|c| self.head(c) == Some("conv"));
                let k = if conv { 4 } else { 3 };
                let params = self.param_types(e.get(k - 1).copied().flatten()?);
                Shape::fun(params, self.ty(e.get(k).copied().flatten()?))
            }
            // A description function applied: what it makes, whatever it is
            // given.
            _ => match e.first().copied().flatten().map(|h| &a.nodes[h].kids) {
                Some(Kids::Ref(_, Ns::Desc, _)) => self.ty((*e.get(0)?)?),
                _ => None,
            },
        }
    }
}

impl Aligner<'_> {
    /// What each module opened around a pending list of the walk `found`
    /// gives (a `with`'s, an `extend`'s, an `include`'s), by its
    /// expression's node: its values' names, where its shape is known and
    /// the form is a program's top level's (`Withs::given`). So a name it
    /// gives binds a list's head as a binder there would: a kernel's word, a
    /// macro's name, a trailmark (`TODO.md` §341, 5). The shape is the one
    /// the shapes' walk writes into the form (`#:relied`), which the
    /// checkers hold the module's type to.
    pub(super) fn modules_given(&self, found: &super::Found) -> HashMap<usize, Given> {
        let pending: Vec<usize> = self.pending.iter().map(|(at, _)| *at).collect();
        self.modules_given_at(found, &pending)
    }

    /// What each module opened around the nodes `at` of the walk `found`
    /// gives (`modules_given`).
    pub(super) fn modules_given_at(&self, found: &super::Found, at: &[usize]) -> HashMap<usize, Given> {
        self.modules_shaped_at(found, at)
            .into_iter()
            .filter_map(|(m, sh)| match &*sh {
                Shape::Module { vals, macros, .. } => Some((m, (vals.iter().map(|(n, _)| *n).collect(), macros.clone()))),
                _ => None,
            })
            .collect()
    }

    /// What each module opened around the nodes `at` of the walk `found`
    /// gives, its values', descriptions' and macros' names, and its
    /// descriptions' kinds where they are known, by its expression's node,
    /// where its shape is known (`modules_given`).
    pub(super) fn modules_members_at(&self, found: &super::Found, at: &[usize]) -> HashMap<usize, (fixpt_hash::HashSet<(Sym, Ns)>, Vec<Sym>, HashMap<Sym, DescKind>)> {
        self.modules_shaped_at(found, at)
            .into_iter()
            .filter_map(|(m, sh)| match &*sh {
                Shape::Module { macros, descs, .. } => {
                    let kinds = descs.iter().filter_map(|(n, _, k)| Some((*n, k.clone()?))).collect();
                    Some((m, (sh.name_set(), macros.iter().map(|(n, _)| *n).collect(), kinds)))
                }
                _ => None,
            })
            .collect()
    }

    /// The shape of each module opened around the nodes `at` of the walk
    /// `found`, by its expression's node, where it is known.
    fn modules_shaped_at(&self, found: &super::Found, at: &[usize]) -> HashMap<usize, Rc<Shape>> {
        let mut out = HashMap::default();
        let Some(globals) = self.m.withs.given.clone() else { return out };
        let envs: HashMap<usize, &super::Env> = found.iter().map(|(at, env, ..)| (*at, env)).collect();
        let mut opened: Vec<usize> = Vec::new();
        for at in at {
            for level in envs.get(at).into_iter().flat_map(|env| env.levels()) {
                if let Level::Shape(m) = level
                    && !opened.contains(m)
                {
                    opened.push(*m);
                }
            }
        }
        if opened.is_empty() {
            return out;
        }
        // A parameter's of a procedure type the checker has by name (a
        // stage's wrapping's `§stage-type`): its shape's, as the FX-26
        // shaper's `param-of`.
        let global = |n: Sym, ns: Ns, k: Option<usize>| match k {
            None => globals.get(&(n, ns)).cloned(),
            Some(k) => globals.get(&(n, ns)).and_then(|s| s.param(k)),
        };
        let shapes = &self.m.withs.shapes;
        let mut c = Shaper::new(self, found, &shapes.top, &shapes.files, shapes.dir.as_deref(), Some(&global));
        for m in opened {
            if let Some(sh) = c.exp(m)
                && matches!(&*sh, Shape::Module { .. })
            {
                out.insert(m, sh);
            }
        }
        out
    }
}

impl Macros {
    /// A top-level `(include n)` of a module that gives macros, by the
    /// shapes of the forms before it (`TODO.md` §341, 5, C): each the
    /// module shows defined by its name, as `import-with-syntax` brings a
    /// file's. The names.
    pub(crate) fn module_macros_included(&mut self, n: Sym) -> Vec<Sym> {
        let top = match &self.withs.shapes.ahead {
            Some((ahead, ..)) => ahead,
            None => &self.withs.shapes.top,
        };
        let Some(Some(sh)) = top.vals.get(&n) else { return Vec::new() };
        let Shape::Module { macros, .. } = &**sh else { return Vec::new() };
        let mut out = Vec::new();
        for (x, i) in macros.clone() {
            if let Some(m) = self.defined.get(&i).cloned() {
                self.defined.insert(x, m);
                out.push(x);
            } else if let Some(k) = self.withs.marks.get(&i).cloned() {
                // A trailmark or a syntax type: bound as the module's is.
                self.defined.remove(&x);
                self.withs.marks.insert(x, k);
                out.push(x);
            }
        }
        out
    }

    /// How many of the forms before the one a program's expansion reads now,
    /// `before` of them, the shapes ahead have (`Known::ahead`), begun
    /// again from the top level's where they are not of these forms.
    pub(crate) fn ahead_from(&mut self, before: &[Syn]) -> usize {
        let shapes = &mut self.withs.shapes;
        match &shapes.ahead {
            Some((_, n, last)) if *n <= before.len() && *n > 0 && *last == Some(before[*n - 1].at()) => *n,
            _ => {
                shapes.ahead = Some((shapes.top.clone(), 0, None));
                0
            }
        }
    }

    /// Form `form`, expanded, one of a program's before the one its
    /// expansion reads now, shaped into the shapes ahead: what its
    /// definitions bind known to the forms after it, as their check will
    /// know it (`shaped`).
    pub(crate) fn shaped_ahead(&mut self, form: &Syn, global: Global, interner: &mut Interner) {
        if self.shapes_prepared(interner).is_err() {
            return;
        }
        let Some((mut ahead, n, _)) = self.withs.shapes.ahead.take() else { return };
        std::mem::swap(&mut self.withs.shapes.top, &mut ahead);
        let form = unshaped(form, interner);
        if let Ok(walked) = self.walked(&form, true, global, interner) {
            self.defined_kept(&form, walked.defined);
        }
        std::mem::swap(&mut self.withs.shapes.top, &mut ahead);
        self.withs.shapes.ahead = Some((ahead, n + 1, Some(form.at())));
    }

    /// A module file's items to be read in order, `opens` if one of them
    /// opens a module around a kernel's word's or a macro's list (`TODO.md`
    /// §341, 5): then what each module opened gives is read from the shapes
    /// of the items before it, none of the top level's (`items_shaped`),
    /// its loads from `dir`. What was, to put back (`items_given_ended`).
    pub(crate) fn items_given_begun(&mut self, opens: bool, dir: Option<std::path::PathBuf>) -> ItemsGiven {
        let was = ItemsGiven(self.withs.shapes.ahead.take(), self.withs.given.take(), self.withs.shapes.dir.clone());
        if opens {
            self.withs.shapes.ahead = Some((TopShapes::default(), 0, None));
            self.withs.given = Some(Rc::new(HashMap::default()));
            self.withs.shapes.dir = dir;
        }
        was
    }

    pub(crate) fn items_given_ended(&mut self, was: ItemsGiven) {
        (self.withs.shapes.ahead, self.withs.given, self.withs.shapes.dir) = (was.0, was.1, was.2);
    }

    /// `read` of a module file's item, with the shapes of the items before
    /// it the top level's (`items_given_begun`); then the item, as `read`
    /// made it, shaped into them for the items after.
    pub(crate) fn items_shaped(&mut self, interner: &mut Interner, read: impl FnOnce(&mut Self, &mut Interner) -> R<Syn>) -> R<Syn> {
        if self.withs.shapes.ahead.is_none() {
            return read(self, interner);
        }
        self.ahead_swapped();
        let r = read(self, interner);
        self.ahead_swapped();
        if let Ok(f) = &r {
            self.shaped_ahead(f, None, interner);
        }
        r
    }

    /// A module file's item `f` expanded, with the shapes of the items
    /// before it the top level's, where they are read (`items_given_begun`).
    pub(crate) fn items_expanded(&mut self, f: &Syn, interner: &mut Interner) -> R<Vec<Syn>> {
        self.ahead_swapped();
        let r = self.expand_top(f, interner);
        self.ahead_swapped();
        r
    }

    /// A module file's item `f`, read, shaped for the items after, where
    /// the shapes of its items are read (`items_given_begun`).
    pub(crate) fn item_shaped(&mut self, f: &Syn, interner: &mut Interner) {
        if self.withs.shapes.ahead.is_some() {
            self.shaped_ahead(f, None, interner);
        }
    }

    /// The directory the loads a walk reads are from, `dir`; what it was.
    pub(crate) fn shapes_dir_set(&mut self, dir: Option<std::path::PathBuf>) -> Option<std::path::PathBuf> {
        std::mem::replace(&mut self.withs.shapes.dir, dir)
    }

    /// The shapes ahead made the top level's, while a form is expanded, and
    /// back (`swap` twice).
    pub(crate) fn ahead_swapped(&mut self) {
        if let Some((ahead, ..)) = &mut self.withs.shapes.ahead {
            std::mem::swap(&mut self.withs.shapes.top, ahead);
        }
    }

    /// Form `form`, a program's after expansion (a top-level form, or, a
    /// file's items, a `module` of them, `module`): each `with`, `extend`
    /// and `include` in it with its module's shape written in, `#:shape
    /// ((value …) (description …))`, or `#:relied #f` where the shape is not
    /// known (`binding-shapes.md`, step 2); and, at the top level, what its
    /// definitions bind kept for the forms after it.
    pub(crate) fn shaped(&mut self, form: &Syn, top: bool, dir: Option<std::path::PathBuf>, global: Global, interner: &Interner) -> R<Syn> {
        let outer = std::mem::replace(&mut self.withs.shapes.dir, dir);
        let r = self.shaped_from(form, top, global, interner);
        self.withs.shapes.dir = outer;
        r
    }

    fn shaped_from(&mut self, form: &Syn, top: bool, global: Global, interner: &Interner) -> R<Syn> {
        let form = unshaped(form, interner);
        let walked = self.walked(&form, top, global, interner)?;
        self.defined_kept(&form, walked.defined);
        Ok(with_written(&form, Path::ROOT, &walked.written, interner))
    }

    /// What top-level form `form`'s definitions bind, `defined`, kept for
    /// the forms after it.
    fn defined_kept(&mut self, form: &Syn, defined: Vec<(Sym, Ns, Option<Rc<Shape>>)>) {
        for (n, ns, s) in defined {
            let top = &mut self.withs.shapes.top;
            match ns {
                Ns::Value => {
                    top.vals.insert(n, s);
                }
                Ns::Desc if s.is_none() => {
                    top.descs.insert(n, None);
                    top.desc_forms.insert(n, Kept::new(*form));
                }
                Ns::Desc => {
                    top.descs.insert(n, s);
                    top.desc_forms.remove(&n);
                }
            }
        }
    }

    /// Form `form`, walked: the shapes to write into it, by the path of
    /// each form that opens a module; its own shape, as an expression's;
    /// and, `top`, what its definitions bind, with their shapes.
    fn walked(&self, form: &Syn, top: bool, global: Global, interner: &Interner) -> R<Walked> {
        let none = HashMap::default();
        let mut out = Walked::default();
        let t = Rc::new(if top { STy::Item } else { STy::Expr });
        let (a, root, found, _) = Aligner::program(self, interner, &none, &t, form, false, &fixpt_hash::HashSet::default())?;
        let empty = TopShapes::default();
        let tops = if top { &self.withs.shapes.top } else { &empty };
        let mut c = Shaper::new(&a, &found, tops, &self.withs.shapes.files, self.withs.shapes.dir.as_deref(), global.filter(|_| top));
        // Every reference that reaches a module's names asks the module.
        for (at, env, _, _) in &found {
            if let Kids::Ref(n, ns, _) = a.nodes[*at].kids
                && env.levels().any(|l| matches!(l, Level::Shape(_)))
            {
                c.resolve(*at, n, ns);
            }
        }
        for (k, node) in a.nodes.iter().enumerate() {
            let Kids::Form(_) = node.kids else { continue };
            if !c.head(&node.syn).is_some_and(opens) || out.written.contains_key(&node.path) {
                continue;
            }
            let items = node.syn.list().expect("a form");
            if items.get(1).and_then(|m| m.sym()).is_some_and(|m| matches!(c.name(m), "#%fx" | "#%toplevel")) {
                continue;
            }
            let Some(m) = c.elem(k, 1) else { continue };
            let asked = c.asked.get(&m).cloned().unwrap_or_default();
            let s = (!asked.unknown).then(|| asked.written(node.syn.at(), interner));
            out.written.insert(node.path, s);
        }
        if !top {
            out.shape = c.exp(root);
            return Ok(out);
        }
        // What the top level's definitions bind, for the forms after.
        if let (STy::Item, Kids::Form(x)) = (&*a.nodes[root].core, &a.nodes[root].kids)
            && let Some((b, r)) = &a.nodes[*x].export
        {
            for level in a.eval(b, *r, form.at())? {
                match level {
                    Level::Rib(atoms) => {
                        for atom in atoms.iter().cloned() {
                            if let Atom::Lit(b, ns) = atom
                                && let Kids::Binder(n, _) = a.nodes[b].kids
                            {
                                out.defined.push((n, ns, c.binder(b)));
                            }
                        }
                    }
                    Level::Shape(m) => {
                        if let Some(Shape::Module { vals, descs, .. }) = c.exp(m).as_deref() {
                            out.defined.extend(vals.iter().map(|(n, s)| (*n, Ns::Value, s.clone())));
                            out.defined.extend(descs.iter().map(|(n, s, _)| (*n, Ns::Desc, s.clone())));
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(out)
    }

    /// The shape of the file at `at` whose forms are `forms` (its own
    /// loads' shapes known already), kept by its key (`load_key`), with
    /// what to write into its forms (`file_forms_shaped`). A file that does
    /// not walk has no shape, and the checkers say why where it is read.
    pub(crate) fn file_shaped(&mut self, key: String, forms: &[Syn], input: bool, dir: Option<std::path::PathBuf>, interner: &mut Interner) -> R<()> {
        self.ensure_kernel(interner)?;
        let params = forms.first().is_some_and(|f| module_parameters_of(f, interner).is_some());
        let Some(form) = file_form(forms, input && !params, interner) else {
            self.withs.shapes.files.insert(key, FileShape::default());
            return Ok(());
        };
        // Each list's head read as what a module an item opens gives binds
        // it, of none of the top level's (`TODO.md` §341, 5).
        let was = self.items_given_begun(true, dir);
        self.ahead_swapped();
        let walked = self.walked(&form, false, None, interner);
        self.ahead_swapped();
        self.items_given_ended(was);
        let walked = walked.unwrap_or_default();
        // An input's value is its expression's; the module
        // `load-input-moduleof` describes, what that makes, given what it
        // takes. A file of module parameters makes a module of its items.
        let (value, module) = match (params, walked.shape) {
            (true, m) => (Shape::fun(Vec::new(), m.clone()), m),
            (false, Some(f)) if input && matches!(&*f, Shape::Fun { .. }) => (Some(f.clone()), f.result()),
            (false, m) => (m.clone(), m),
        };
        let kept = walked.written.into_iter().map(|(p, s)| (p, s.map(Kept::new))).collect();
        self.withs.shapes.files.insert(key, FileShape { value, module, written: Some(Rc::new(kept)) });
        Ok(())
    }

    /// The macros the module of the file of key `key` gives, `given`, each
    /// with the name the expander has it by (`Macros::define_file`): its
    /// shape's macro members, of what `load-module` of it makes, not of
    /// what `load-moduleof` of it describes, which a module of another
    /// definition may have, its values not the file's (`TODO.md` §341, 5, C).
    pub(crate) fn file_macros_given(&mut self, key: &str, given: Vec<(Sym, Sym)>) {
        if given.is_empty() {
            return;
        }
        let shapes = &mut self.withs.shapes;
        shapes.macro_names.extend(given.iter().map(|(n, _)| *n));
        let Some(file) = shapes.files.get_mut(key) else { return };
        let with = |s: &Option<Rc<Shape>>| match s.as_deref() {
            Some(Shape::Module { vals, descs, .. }) => Some(Rc::new(Shape::Module { vals: vals.clone(), descs: descs.clone(), macros: given.clone() })),
            _ => s.clone(),
        };
        file.value = with(&file.value);
    }

    /// Whether the module of the file of key `key` gives a macro.
    pub(crate) fn file_gives_macros(&self, key: &str) -> bool {
        matches!(self.withs.shapes.files.get(key).and_then(|f| f.value.clone()).as_deref(), Some(Shape::Module { macros, .. }) if !macros.is_empty())
    }

    /// The aliases of the descriptions the file of key `key` shows
    /// (`Checker::desc_alias`), if they are known.
    pub(crate) fn desc_aliases(&self, key: &str) -> Option<&[(String, String)]> {
        self.withs.shapes.desc_aliases.get(key).map(Vec::as_slice)
    }

    /// Keep the aliases of the descriptions the file of key `key` shows.
    pub(crate) fn keep_desc_aliases(&mut self, key: String, aliases: Vec<(String, String)>) {
        self.withs.shapes.desc_aliases.insert(key, aliases);
    }

    /// The names of the values the module of the file of key `key` (`load_key`)
    /// gives, if its shape is known.
    pub(crate) fn file_module_values(&self, key: &str) -> Option<Vec<Sym>> {
        match self.withs.shapes.files.get(key)?.module.as_deref()? {
            Shape::Module { vals, .. } => Some(vals.iter().map(|(n, _)| *n).collect()),
            _ => None,
        }
    }

    /// A file's forms, `forms`, as it is read to be checked, with the
    /// shapes its walk found written in: kept from when its shape was
    /// found (`file_shaped`), or found now, read from directory `dir`.
    pub(crate) fn file_forms_shaped(&mut self, key: &str, forms: Vec<Syn>, input: bool, dir: Option<std::path::PathBuf>, interner: &mut Interner) -> Vec<Syn> {
        let params = forms.first().is_some_and(|f| module_parameters_of(f, interner).is_some());
        let wrapped = !(input && !params);
        let Some(form) = file_form(&forms, !wrapped, interner) else { return forms };
        let written = match self.withs.shapes.files.get(key).and_then(|f| f.written.clone()) {
            Some(w) => Rc::new(w.iter().map(|(p, s)| (p.clone(), s.map(Kept::get))).collect::<Written>()),
            None => {
                let was = self.items_given_begun(true, dir);
                self.ahead_swapped();
                let walked = self.shapes_prepared(interner).and_then(|()| self.walked(&form, false, None, interner));
                self.ahead_swapped();
                self.items_given_ended(was);
                match walked {
                    Ok(w) => Rc::new(w.written),
                    Err(_) => return forms,
                }
            }
        };
        if self.shapes_prepared(interner).is_err() {
            return forms;
        }
        let shaped = with_written(&form, Path::ROOT, &written, interner);
        if wrapped { shaped.list().expect("a module")[1..].to_vec() } else { vec![shaped] }
    }

    /// What `shaped` needs made first, which it cannot make itself: the
    /// kernel read, and the names it writes interned.
    pub(crate) fn shapes_prepared(&mut self, interner: &mut Interner) -> R<()> {
        interner.intern("relied");
        self.ensure_kernel(interner)
    }

    /// The forms of the file at `at` as they were read for its shape, if
    /// they were, of the same text: taken, so read once.
    pub(crate) fn forms_read(&mut self, at: &str, text: &str) -> Option<Vec<Syn>> {
        let (read, forms) = self.withs.shapes.read.remove(at)?;
        (read == text).then(|| forms.into_iter().map(Kept::get).collect())
    }

    /// Keeps the forms of the file at `at`, as read for its shape.
    pub(crate) fn keep_forms_read(&mut self, at: String, text: String, forms: Vec<Syn>) {
        self.withs.shapes.read.insert(at, (text, forms.into_iter().map(Kept::new).collect()));
    }

    /// `(define-syntax s (modnames …))`, `form`, if it is one: the shape
    /// named, its name given back; a macro of that name forgotten.
    pub(crate) fn shape_defined(&mut self, form: &Syn, interner: &Interner) -> Option<Sym> {
        let l = form.list()?;
        let [h, n, m] = &l[..] else { return None };
        let (h, n) = (h.sym()?, n.sym()?);
        let head = m.list()?.first()?.sym()?;
        if interner.name(h) != "define-syntax" || interner.name(head) != "modnames" {
            return None;
        }
        self.defined.remove(&n);
        self.withs.shapes.named.insert(n, Kept::new(*m));
        Some(n)
    }

    /// Whether `n` names a shape (`shape_defined`).
    pub(crate) fn is_shape(&self, n: Sym) -> bool {
        self.withs.shapes.named.contains_key(&n)
    }

    /// Form `s` with each shape a name stands for written where a value
    /// supplies its types, a `define`'s or `the`'s type (`(define x S e)`,
    /// `(the S e)`, `S` a shape's name), and each such `define` made `(define
    /// x (the (modnames …) e))`, which the checkers seal there
    /// (`Checker::the_sealed`); outside quotes. The first shape used as a
    /// form's head, refused.
    pub(crate) fn sealed_written(&self, s: &Syn, interner: &mut Interner) -> R<Syn> {
        let V::List { items, tail } = &s.view() else { return Ok(s.clone()) };
        let head = items.first().and_then(|h| h.sym());
        let name = head.map(|h| interner.name(h).to_string()).unwrap_or_default();
        if matches!(name.as_str(), "quote" | "quasiquote" | "§datum") {
            return Ok(s.clone());
        }
        if let Some(h) = head.filter(|h| self.is_shape(*h)) {
            return Err(FxError::at(s.at(), format!("`{}` is a shape, not a macro: it is written as a `define`'s or `the`'s type", interner.name(h))));
        }
        let was_items = items;
        let mut items = items.iter().map(|i| self.sealed_written(i, interner)).collect::<R<Vec<_>>>()?;
        let modnames = interner.intern("modnames");
        let shape_of = |t: &Syn| -> Option<Syn> {
            let named = t.sym().and_then(|n| self.withs.shapes.named.get(&n)).map(|k| k.get());
            let written = t.list().and_then(|l| l.first()?.sym()) == Some(modnames);
            named.or_else(|| written.then(|| t.clone()))
        };
        match (name.as_str(), &items[..]) {
            ("define", [_, x, t, e]) if tail.is_none() => {
                if let Some(m) = shape_of(t) {
                    let the = Syn::named(s.at(), "the", interner);
                    let sealed = Syn::lst(s.at(), vec![the, m, e.clone()]);
                    items = vec![items[0].clone(), x.clone(), sealed];
                }
            }
            ("the", [_, t, _]) if tail.is_none() => {
                if let Some(m) = shape_of(t) {
                    items[1] = m;
                }
            }
            _ => {}
        }
        let was = tail;
        let tail = tail.as_ref().map(|t| self.sealed_written(t, interner)).transpose()?;
        Ok(s.with_parts((&was_items, *was), &items, tail))
    }

    /// The top-level forms noted, before and after their shapes were
    /// written, if they are kept (`Checker::keep_shapes_seen`).
    pub(crate) fn shapes_seen(&mut self) -> &mut Option<Vec<(String, String)>> {
        &mut self.withs.shapes.seen
    }

    /// Whether the file of `key` has had its shape found (or is being).
    pub(crate) fn file_shape_known(&self, key: &str) -> bool {
        self.withs.shapes.files.contains_key(key)
    }

    /// Notes that the file of `key` is being read for its shape, so that a
    /// load cycle finds none.
    pub(crate) fn file_shape_begun(&mut self, key: String) {
        self.withs.shapes.files.insert(key, FileShape::default());
    }
}

impl Known {
    /// Whether the top level defines `n`, a description if `desc`, as the
    /// forms walked before found it.
    pub(crate) fn top_has(&self, n: Sym, desc: bool) -> bool {
        self.aliases_defined.contains(&(n, desc)) || if desc { self.top.descs.contains_key(&n) } else { self.top.vals.contains_key(&n) }
    }
}

/// `s`, at `path`, with each shape of `written` written into the form at
/// its path, after its first operand.
fn with_written(s: &Syn, path: Path, written: &Written, interner: &Interner) -> Syn {
    let words = interner.get("relied").expect("interned");
    with_written_in(s, path, written, interner, words)
}

fn with_written_in(s: &Syn, path: Path, written: &Written, interner: &Interner, words: Sym) -> Syn {
    let shape = words;
    let V::List { items, tail } = &s.view() else { return s.clone() };
    let mut out = Vec::with_capacity(items.len() + 2);
    let opening = items.first().and_then(|h| h.sym()).is_some_and(|h| opens(interner.name(h)));
    let written_here = if opening { written.get(&path).cloned() } else { None };
    // Each item's path, the car of the cdrs before it.
    let mut rest = path;
    for (k, i) in items.iter().enumerate() {
        if k == 2
            && let Some(w) = &written_here
        {
            out.push(Syn::new(s.at(), V::Keyword(shape), interner));
            out.push(w.clone().unwrap_or_else(|| Syn::false_(s.at(), interner)));
        }
        out.push(with_written_in(i, rest.push(true), written, interner, words));
        rest = rest.push(false);
    }
    if items.len() == 2
        && let Some(w) = &written_here
    {
        out.push(Syn::new(s.at(), V::Keyword(shape), interner));
        out.push(w.clone().unwrap_or_else(|| Syn::false_(s.at(), interner)));
    }
    let new_tail = tail.as_ref().map(|t| with_written_in(t, rest, written, interner, words));
    s.with_parts((items, *tail), &out, new_tail)
}

/// `f`'s binders, if it is a `module-parameters` (as
/// `parse::module_parameters_of` reads one).
pub(crate) fn module_parameters_of(f: &Syn, interner: &Interner) -> Option<Vec<Syn>> {
    match f.list()?.as_slice() {
        [h, bs] if h.sym().is_some_and(|h| interner.name(h) == "module-parameters") => bs.list(),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::Checker;
    use crate::heap_syn::{Syn, V};
    use fixpt_read::FileId;

    /// Each form of `text`, its shapes written, checked: the forms as
    /// written, those that open a module alone.
    fn written(text: &str) -> Vec<String> {
        let mut c = Checker::new();
        let mut out = Vec::new();
        for f in c.read_in(FileId(0), text).expect("reads") {
            let shaped = c.shapes_written(&f, true);
            let shown = c.written(&shaped);
            c.top(&f).unwrap_or_else(|e| panic!("`{shown}` checks: {}", e.message));
            let mut found = Vec::new();
            c.syn_ref(|c| opened(shaped.get(), &c.interner, &mut found));
            out.extend(found);
        }
        out
    }

    /// Each `with`, `extend` and `include` in `s` with a shape written,
    /// written up to its shape.
    fn opened(s: Syn, interner: &fixpt_read::Interner, out: &mut Vec<String>) {
        let Some(items) = s.list() else { return };
        if let &[h, m, k, shape, ..] = &items[..]
            && matches!(k.view(), V::Keyword(w) if interner.name(w) == "relied")
        {
            let w = |s: Syn| s.written(interner);
            out.push(format!("({} {} {})", w(h), w(m), w(shape)));
        }
        for i in items {
            opened(i, interner, out);
        }
    }

    #[test]
    fn a_modules_shape_is_read_from_what_binds_it() {
        let text = include_str!("../../tests/shapes/read.fx");
        let w = written(text);
        // Each the names its body asks of its module, alone.
        assert_eq!(w[..5], ["(with m ((x) (t)))", "(with n ((x) ()))", "(with g ((y) ()))", "(with m ((sub) ()))", "(with sub ((z) ()))"]);
        assert_eq!(w[5], "(with p ((e-var) ()))");
    }

    #[test]
    fn a_shape_in_a_positive_place_is_known() {
        let w = written(include_str!("../../tests/shapes/positive.fx"));
        assert_eq!(w, ["(with n ((x) ()))", "(with m ((x) ()))"]);
    }

    #[test]
    fn what_a_hidden_include_gives_is_not_given() {
        let text = "(define a (module (define-type t int) (define x int 1)))
                    (define b (module (hide (include a)) (define-type t int) (define-type u int) (define y int 2)))
                    (define main (lambda () (with b y)))";
        // `int`, which the items name, asked of `a` too, is not written:
        // the checker holds `a` not to give it, as it reads the items.
        assert_eq!(written(text), ["(include a (() ()))", "(with b ((y) ()))"]);
    }

    #[test]
    fn a_module_of_no_known_shape_is_said_so() {
        let text = "(define-type sig (moduleof (val x int)))
                    (define h (lambda ((m sig)) (with m x)))
                    (define k (lambda ((ms (listof sig))) (let ((m (car ms))) (with m x))))";
        let mut c = Checker::new();
        let forms = c.read_in(FileId(0), text).expect("reads");
        let shown: Vec<String> = forms.iter().map(|f| {
            let s = c.shapes_written(f, true);
            c.written(&s)
        }).collect();
        assert!(shown[1].contains("(with m #:relied ((x) ()) x)"), "{}", shown[1]);
        assert!(shown[2].contains("(with m #:relied #f x)"), "{}", shown[2]);
        c.top(&forms[0]).expect("checks");
        c.top(&forms[1]).expect("checks");
        let e = c.top(&forms[2]).expect_err("refused");
        assert!(e.message.contains("the names `m` gives are not known before it is checked"), "{}", e.message);
    }

    /// A record that is not the module's type's, as no walk writes it: the
    /// checker holds the module to the names it gives, and refuses one it
    /// gives that a reference took to be bound outside it, value or type.
    #[test]
    fn a_record_the_type_does_not_keep_is_refused() {
        let mut c = Checker::new();
        for (text, said) in [
            ("(define m (module (define x int 5))) (define main (lambda () (with m #:relied ((x y) ()) x)))", "its type has no `y`"),
            ("(define y int 1) (define m (module (define x int 5) (define y int 6))) (define main (lambda () (with m #:relied ((x) ()) (+ x y))))", "its type gives `y`, which the program took"),
            ("(define-type t int) (define m (module (define-type t bool))) (define main (lambda () (with m #:relied (() ()) (the t 5))))", "its type gives `t`, which the program took"),
            ("(define m (module (define x int 5) (define y int 6))) (define main (lambda () (with m #:relied ((x) ()) x)))", ""),
        ] {
            let forms = c.read_in(FileId(0), text).expect("reads");
            let (last, before) = forms.split_last().expect("forms");
            for f in before {
                c.top(f).expect("checks");
            }
            // A name no reference asked, the module may give.
            if said.is_empty() {
                c.top_as_shaped(last).expect("checks");
                continue;
            }
            let e = c.top_as_shaped(last).expect_err("refused");
            assert!(e.message.contains("gives other names than were read") && e.message.contains(said), "{}", e.message);
        }
    }
}
