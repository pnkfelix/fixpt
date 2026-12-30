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
//! A pattern's list by ellipsis is a group, one value of the signature's
//! family there (`worlds::Group`); a template's `T ...` a loop over it
//! (`Elab::ellipsis`), rank 2 in where along its binders it is, taking it
//! apart with the family's eliminator; at its end the eliminator's word
//! that two worlds are one (`m-same`) casts what follows.
//!
//! A use of a macro the template writes is its constructor, `u-m`, the
//! macro's signature translated as a kernel form's is (`Macros::use_entries`):
//! each macro is checked once against its own signature, so its uses are
//! taken at it, as Herman's are.
//!
//! A `define-syntax` the template writes (step 2f) is `m-define-syntax`,
//! its transformer as the expansion writes it; each clause of the macro it
//! defines a witness beside the clause, of the type the defined macro's
//! signature gives it, its names from outside it parameters, code of the
//! world where it is defined (`m-from-def`), so checked once for every use
//! (`Elab::define_syntax`, `Macros::inner_macros`).
//!
//! Not yet: descriptions with parts, typed holes, a description's own
//! binders, zips of two groups, uses of macros whose uses define macros, of
//! procedural macros and of aliases of the kernel's forms; each said "not
//! elaborated" and why.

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

/// A name the user wrote (a part's, a template's own binder's, one from
/// outside the macro a template defines), as the witness binds it: `%:`
/// before it, written as the writer writes a symbol (between bars where it
/// would not read back bare). Apart from every name the witness makes and
/// the library defines (`m-…`, `k-…`, `§g`, `§g0`, `q0`, `o0`, a world's),
/// none of which begins `%:`; and one name the user's alone, so that no
/// user's name captures one of them or is captured, whatever it is.
fn user_var(name: &str) -> String {
    fixpt_read::escape_symbol(&format!("§:{name}"))
}

fn user(name: &str) -> Term {
    Term::Var(user_var(name))
}

/// A term: a parameter, a quoted datum, or a constructor applied to its
/// worlds and its arguments.
#[derive(Clone)]
enum Term {
    Var(String),
    Quote(String),
    App(String, Vec<W>, Vec<Term>),
    /// An own binder made, its name, the world it is from, and its own
    /// world, around what is in its scope.
    Fresh(String, W, String, Box<Term>),
    /// A template's `T ...` over a group (ellipses): a function of its
    /// own, `name`, recursive, rank 2 in where along the group's binders
    /// it is (`at`, if they are), of the group's family `scrut` to the
    /// family it builds, `built`; applied to `group` from world `start`.
    Loop { name: String, at: Option<String>, scrut: Ty, built: Ty, start: Option<W>, group: Box<Term>, body: Box<Term> },
    /// A group taken apart (`m-famK-case`), `scrut` of family type `ty`,
    /// for a `built`: each member's arm, its own world (rank 2), its
    /// parameters, and its body.
    Case { ty: Ty, built: Ty, scrut: String, arms: Vec<(Option<String>, Vec<String>, Term)> },
    /// Family value `v` made one of type `ty` (`m-famK-cast`): where `ty`
    /// has world `at`, `v` has `end`, the world the group's binders end
    /// at, which `same` says is it; elsewhere the same world.
    Cast { ty: Ty, end: W, same: String, at: String, v: Box<Term> },
    /// A description of the first world where one of the second is
    /// wanted: itself if they are one as proposed, else `m-desc-moved`.
    Moved(W, W, Box<Term>),
    /// A template's own binder under an ellipsis, made in each repetition
    /// (`Elab::own_loop`), and the form around the list it binds.
    OwnLoop(Box<OwnLoop>),
    /// A list of a use's binders, by ellipsis, placed under the template's
    /// own binders (`Elab::use_loop`), and the form around it.
    UseLoop(Box<UseLoop>),
}

/// `(t ...)` over a group of a use's binders, placed under the template's
/// own binders, `start` an own world: the group's first binder is from a
/// world before it, and placed past them (`m-weaken-binder`), the rest are
/// from the world after the one before, as an ordinary loop has them
/// (`rest`, the group's rest `§rN`, the first's `first`). Where the list
/// ends is the group's, `from`, but where it has no element: there it ends
/// where it starts, an own world, which no type before it says. So the
/// form around the list is told it and that world, `k`, rank 2 in it
/// (`end`), and code of where the group ends made code of it (`§lifteN`):
/// itself where there are elements, else cast to where the group starts
/// (`m-code-cast`, the eliminator's word that they are one) and weakened
/// past the own binders (`lift_empty`).
#[derive(Clone)]
struct UseLoop {
    n: usize,
    end: String,
    start: W,
    from: W,
    scrut: Ty,
    built: Ty,
    answer: Ty,
    group: Term,
    /// The group's members' arms, the end's first or not; the repeated
    /// member's own world and parameters; what the list makes with no
    /// element; the first element, before the rest `§restN`.
    end_first: bool,
    poly: Option<String>,
    params: Vec<String>,
    end_term: Term,
    lift_empty: Term,
    first: Term,
    rest: Term,
    form: Term,
}

/// `(t ... )`, each `t` binding a template's own binder, made new in each
/// repetition, and `form`, the form whose part the list is: a loop rank 2
/// in the world where its repetition is, `at`, each repetition's binder
/// making a world of its own, where the next is (polymorphic recursion),
/// so that the world where the list ends is one no type before it says.
/// So the loop is told what to make of the list and that world, `k`,
/// rank 2 in it, and makes `answer`, `form`'s type, of none of the
/// loop's worlds: its repetitions' `k`s each the repetition around the
/// rest of the list, the first `form`. Each is given the references to
/// the binders made so far, at the world where it is, a list of code
/// (`refs`), each weakened past each binder after it (`§pushN`), which
/// the form's parts after the list place as `t ...`; and code of where
/// the loop starts made code of where it is (`§liftN`, `§lifteN` where
/// the list ends).
#[derive(Clone)]
struct OwnLoop {
    n: usize,
    at: String,
    end: String,
    start: W,
    scrut: Ty,
    built: Ty,
    answer: Ty,
    group: Term,
    /// The group's members' arms, the end's first or not; the repeated
    /// member's parameters; what the list's end makes, at `at`; the
    /// repetition, the rest of the list `§clN`.
    end_first: bool,
    params: Vec<String>,
    end_term: Term,
    arm: Term,
    /// The repetition's own binder: its parameter, and its world.
    var: String,
    world: String,
    /// The family of a list of code, and its constructors, the end's and
    /// the one of a member (`refs`), and whether its end's arm is first.
    refs: String,
    refs_end: String,
    refs_one: String,
    refs_end_first: bool,
    form: Term,
}

/// An own binder's loop being elaborated (`Elab::own_loop`): its number,
/// the binder's name, the worlds where a repetition is and where the
/// list ends, where it starts; how many loops are around its repetition;
/// whether its repetition is being elaborated, and the binder it made.
struct LoopAt {
    n: usize,
    name: String,
    at: String,
    end: String,
    start: W,
    depth: usize,
    in_arm: bool,
    own: Option<usize>,
}

/// A group in scope: its parameter's name, its type, its elements'
/// pattern, and the pattern variables they have.
#[derive(Clone)]
struct Scope {
    name: String,
    ty: Ty,
    elem: Syn,
    vars: Vec<String>,
}

/// The library, indexed: each constructor's entry, by the kernel form or
/// definition it builds (its members in order), or by its family.
pub(crate) struct Lib<'a> {
    entries: &'a [Entry],
    forms: HashMap<String, Vec<usize>>,
    /// The forms of descriptions (`description-forms`), each making one.
    descs: HashMap<String, Vec<usize>>,
    definitions: HashMap<String, Vec<usize>>,
    members: HashMap<String, Vec<(usize, usize)>>,
    fam: Box<dyn Fn(&str) -> String + 'a>,
    families: &'a [(String, STy)],
    /// Each family included in another, by their texts (`worlds::coercions`).
    subs: Vec<(String, String)>,
    /// The constructors of the macros a template uses, by name; and why
    /// each other it uses has none.
    uses: HashMap<String, Vec<usize>>,
    uses_not: HashMap<String, String>,
    /// The macros the template defines (step 2f), by their `define-syntax`
    /// forms: each clause aligned with the defined macro's signature, or
    /// why it is not elaborated (`Macros::inner_macros`).
    inner: HashMap<u64, Result<Vec<Inner>, String>>,
    /// The constructor of the uses of a macro a binder of the `i`th
    /// signature binds (step 2g, `m-macI-use`), by `i`.
    macs: HashMap<usize, usize>,
    /// The words the kernel's signatures write, `(literal else)`, which
    /// its forms read by name where a label may be too: no template's label
    /// fits one (`Macros::literal_word`).
    literals: Vec<String>,
    /// The aliases of kernel's forms, `(define-syntax also-if if)`, by
    /// name: a use of one is the form's.
    aliases: HashMap<String, String>,
}

/// A clause of a macro a template defines (step 2f), aligned with the
/// defined macro's signature: its translation, its groups, and its
/// template, `(... ...)` read as its ellipsis.
pub(crate) struct Inner {
    pub(crate) said: Said,
    pub(crate) groups: Vec<worlds::Group>,
    pub(crate) template: Syn,
    /// Its parameters that bind a macro of a signature (step 2g).
    pub(crate) binders: Vec<(String, crate::heap_syn::Kept)>,
}

impl<'a> Lib<'a> {
    /// The library of constructors `entries`, of `families`, the kernel's
    /// those before `own`, a macro's own after.
    pub(crate) fn new(entries: &'a [Entry], families: &'a [(String, STy)], own: usize, subs: Vec<(String, String)>, uses_not: HashMap<String, String>) -> Lib<'a> {
        let mut forms: HashMap<String, Vec<usize>> = HashMap::default();
        let mut descs: HashMap<String, Vec<usize>> = HashMap::default();
        let mut definitions: HashMap<String, Vec<usize>> = HashMap::default();
        let mut members: HashMap<String, Vec<(usize, usize)>> = HashMap::default();
        let mut uses: HashMap<String, Vec<usize>> = HashMap::default();
        let mut macs: HashMap<usize, usize> = HashMap::default();
        for (i, e) in entries.iter().enumerate() {
            match &e.built {
                Built::Form(n, _) if matches!(ty(&e.said.result, &e.said.families), Ty::Sort(s, _) if s == "desc") => descs.entry(n.clone()).or_default().push(i),
                Built::Form(n, _) => forms.entry(n.clone()).or_default().push(i),
                Built::Definition(n, _) => definitions.entry(n.clone()).or_default().push(i),
                Built::Member(t, j) => members.entry(t.clone()).or_default().push((*j, i)),
                Built::Use(n, _) => uses.entry(n.clone()).or_default().push(i),
                Built::Mac(k) => _ = macs.insert(*k, i),
            }
        }
        for v in forms.values_mut().chain(descs.values_mut()).chain(definitions.values_mut()).chain(uses.values_mut()) {
            // One name's each: by its member's place, as the choice has them.
            v.sort_by_key(|i| place_of(&entries[*i].built));
        }
        for v in members.values_mut() {
            v.sort_unstable();
        }
        Lib { entries, forms, descs, definitions, members, fam: Box::new(worlds::fam_namer(families, own)), families, subs, uses, uses_not, inner: HashMap::default(), macs, literals: Vec::new(), aliases: HashMap::default() }
    }

    /// The macros the template defines, each clause aligned (step 2f).
    pub(crate) fn with_inner(mut self, inner: HashMap<u64, Result<Vec<Inner>, String>>) -> Self {
        self.inner = inner;
        self
    }

    /// The library, the kernel's literal words `literals` known.
    pub(crate) fn with_literals(mut self, literals: Vec<String>) -> Self {
        self.literals = literals;
        self
    }

    /// The library, the aliases of kernel's forms `aliases` known.
    pub(crate) fn with_aliases(mut self, aliases: HashMap<String, String>) -> Self {
        self.aliases = aliases;
        self
    }

    /// Constructor `i`'s name in the library.
    fn ctor(&self, i: usize) -> String {
        match &self.entries[i].built {
            Built::Form(n, p) => p.ctor("k", n),
            Built::Definition(n, p) => p.ctor("kd", n),
            Built::Member(t, j) => format!("{}-{j}", (self.fam)(t)),
            Built::Use(n, p) => p.ctor("u", n),
            Built::Mac(k) => format!("m-mac{k}-use"),
        }
    }

    /// The constructors of macro `h`'s uses that make a `sort` (`code`,
    /// `form`, `desc`); or why it has none.
    fn uses_of(&self, h: &str, sort: &str) -> Result<Vec<usize>, String> {
        // An alias of a kernel's form: the form's constructors, or the
        // definition's.
        if let Some(w) = self.aliases.get(h) {
            let all: Vec<usize> = self.forms.get(w).into_iter().chain(self.definitions.get(w)).flatten().copied().collect();
            if all.is_empty() {
                return Err(format!("a use of a macro, `{h}`: an alias of a form the kernel has no signature for, `{w}`: not yet"));
            }
            let is: Vec<usize> = all.into_iter().filter(|&i| matches!(ty(&self.entries[i].said.result, &self.entries[i].said.families), Ty::Sort(s, _) if s == sort)).collect();
            return if is.is_empty() { Err(format!("a use of a macro, `{h}`, where it makes no {sort}")) } else { Ok(is) };
        }
        match self.uses.get(h) {
            Some(is) => {
                let is: Vec<usize> = is.iter().copied().filter(|&i| matches!(ty(&self.entries[i].said.result, &self.entries[i].said.families), Ty::Sort(s, _) if s == sort)).collect();
                if is.is_empty() { Err(format!("a use of a macro, `{h}`, where it makes no {sort}")) } else { Ok(is) }
            }
            // A refusal as it is (a procedural macro of no contract).
            None => match self.uses_not.get(h) {
                Some(why) if why.starts_with("refused: ") => Err(why.clone()),
                why => Err(format!("a use of a macro, `{h}`: {}", why.map(String::as_str).unwrap_or("not yet"))),
            },
        }
    }
}

/// Syntax `s` written as the FX-26 expander's `show-syn` writes it: a name
/// between bars where it would not read back bare (`|#%fx|`), as the
/// machines' writer writes a symbol, but the unit, which this reader keeps
/// as a name (`#u`); lists with their tails.
pub(crate) fn shown(s: Syn, interner: &Interner) -> String {
    match s.shape() {
        Shape::Symbol(n) if interner.name(n) == fixpt_read::SyntaxProfile::FX26.unit_name => interner.name(n).to_string(),
        Shape::Symbol(n) => fixpt_read::escape_symbol(interner.name(n)),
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
/// The words of descriptions that bind, or name values, in what they hold:
/// those the kernel's `description-forms` has not (`load-moduleof`, a
/// clause apart from its procedure type) place no part under them yet.
const BINDS: [&str; 12] = ["poly", "dlambda", "mu", "dletrec", "moduleof", "select", "globals", "restrict", "load-moduleof", "load-input-moduleof", "requires", "ensures"];

fn head_sym(s: Syn) -> Option<fixpt_read::Sym> {
    s.split().and_then(|(h, _)| h.sym())
}

/// An entry's place among its name's: a choice's member's, its own.
fn place_of(b: &Built) -> worlds::Place {
    match b {
        Built::Form(_, p) | Built::Definition(_, p) | Built::Use(_, p) => *p,
        Built::Mac(_) | Built::Member(..) => worlds::Place::Whole,
    }
}

/// Type text `t` read, its `shapeK`s of `families`, its worlds rigid.
fn ty(t: &str, families: &[(String, STy)]) -> Ty {
    match worlds::tree(t) {
        Tree::Word(w) if worlds::datum_type(&w) => Ty::Datum,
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
            if worlds::SORTS.iter().any(|(n, _, _)| n == h) || worlds::is_mac(h) || worlds::is_mref(h) {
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
    own: Vec<Own>,
    /// The own binders' names that bind descriptions (a description's, a
    /// place's), by the first pass: a description written that names one
    /// refers to it (step 3).
    own_dnames: Vec<String>,
    /// Each use's binder placed past the template's own binders (step 2g):
    /// by its name, the world it is placed at and its term there.
    lifted: HashMap<String, (W, Term)>,
    /// Each use's binder written as a member of a family that binds (a
    /// rib: a `define-rec`'s group, a `lambda`'s parameters), by its name:
    /// the world the rib's scope is.
    rib_of: HashMap<String, W>,
    /// The pattern variables placed once at most (`Said::affine`); and how
    /// many `many` parts of the constructors applied are around what is
    /// elaborated, where none of them may be placed.
    affine: Vec<String>,
    in_many: usize,
    /// Whether this is the first pass, which finds the own binders.
    finding: bool,
    /// The clause's result's type, which `m-fresh` makes.
    result_lib: String,
    /// Why it is not elaborated, found where no error is returned.
    not_yet: Option<String>,
    /// The groups in scope, innermost last; how many loops are made; and
    /// the effect of a clause with any.
    groups: Vec<Scope>,
    loops: usize,
    eff: String,
    /// How many loops are around what is elaborated.
    depth: usize,
    /// Whether the description written is a `sumof`'s or `productof`'s
    /// item, `(label type)`; and the label part placed there, its first.
    in_sum: bool,
    label: Option<String>,
    /// The clause's name; the names from outside it, where it is a clause
    /// of a macro a template defines (step 2f), each code of a world `oK`
    /// of its own; the witnesses of the macros its template defines, and
    /// how many `define-syntax`es it has elaborated.
    name: String,
    outside: Vec<String>,
    witnesses: Vec<String>,
    defined: usize,
    /// The own binders' names bound under an ellipsis, by the first pass;
    /// the loops of them being elaborated, innermost last; and those
    /// elaborated whose form is not yet (`apply_first` makes it).
    loop_names: Vec<String>,
    loops_at: Vec<LoopAt>,
    pending: Vec<Term>,
    /// The families whose values are placed under the template's own
    /// binders, each weakened by its map (`weaken_maps`), in the order met.
    weakens: Vec<String>,
    /// The families of data alone whose values are placed where a datum
    /// is wanted, each made its datum by its map (`datum_map`): the
    /// library's name, and how many worlds it takes, in the order met.
    quoted: Vec<(String, usize)>,
}

/// A family's map to its datum, `m-famK-datum`, for family `x` of `k`
/// worlds, of data alone: what the expansion is made of, unsealed, as a
/// family's cast is; a datum, which binds and names nothing.
fn datum_map(x: &str, k: usize) -> String {
    let ws: Vec<String> = (0..k).map(|i| format!("q{i}")).collect();
    let typed: String = ws.iter().map(|w| format!("({w} type)")).collect::<Vec<_>>().join(" ");
    let ws = ws.join(" ");
    format!("(define* {x}-datum (poly ({typed}) (subr pure (({x} {ws})) datum))\n  (plambda ({typed}) (lambda (§x) ((proj down-{x} {ws}) §x))))\n")
}

/// A template's own binder, bound: its name; the parameter it is in the
/// clause's definition, its name but where a binder of that name is
/// around it (`name/fK`); the world it is from and its own; the sort of
/// the macro it binds, `macI`, if it binds one (step 2g).
#[derive(Clone)]
struct Own {
    name: String,
    var: String,
    from: W,
    world: String,
    mac: Option<String>,
    /// Whether it is made in each repetition of a loop (`OwnLoop`).
    looped: bool,
    /// Its sort: `binder`, a value's; `dbinder`, a description's; or
    /// `pbinder`, a place's, which binds a description and a value of it.
    sort: String,
}

/// A step from a world to the one before it: the binder between them, its
/// sort, and the world before (`Elab::scope`).
struct Step {
    binder: Term,
    sort: String,
    from: W,
    to: W,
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
            if self.in_many > 0 && self.affine.contains(&name) {
                return Err(format!("refused: `{name}` is placed where it may be placed more than once (a `many` part), and an expression in it may do something each time it runs: its signature says `(many …)` if it may"));
            }
            // A label part, where a description is wanted: where a
            // `sumof`'s or `productof`'s item has it, written as it is.
            if let (Some(Ty::Datum), Ty::Sort(h, ws)) = (self.params.get(&name), want)
                && h == "desc"
            {
                if self.label.as_deref() != Some(name.as_str()) {
                    return Err(format!("`{name}`, a part not a description, where a description is wanted: not yet"));
                }
                self.label = None;
                return Ok(Term::App("m-free-desc".into(), vec![ws[0].clone()], vec![user(&name)]));
            }
            if let Some(t) = self.params.get(&name).cloned() {
                // A use's binder of a macro at a use's head (step 2g): a
                // reference, of the world just after it, through the
                // template's own binders.
                if let (Ty::Sort(h, ws), Ty::Sort(k, vs)) = (&t, want)
                    && worlds::is_mac(h)
                    && worlds::is_mref(k)
                    && h[3..] == k[4..]
                {
                    let r = Term::App(format!("m-{h}-ref"), ws.clone(), vec![user(&name)]);
                    return match self.mref_weakened(r, &k[4..], &ws[1], &vs[0]) {
                        Some(t) => Ok(t),
                        None => Err(format!("`{name}`, a use's binder of a macro, used where its signature's rib does not have it: not yet")),
                    };
                }
                // A use's binder bound where it is (step 2g): one bound
                // where its signature's rib does not have it, a rib's order
                // the pattern's, which the template need not keep.
                if let (Ty::Sort(h, ws), Ty::Sort(k, vs)) = (&t, want)
                    && worlds::is_mac(h)
                    && h == k
                    && ws.iter().zip(vs).any(|(a, b)| matches!((self.find(a), self.find(b)), (W::Rigid(x), W::Rigid(y)) if x != y))
                    && !matches!(self.find(&vs[0]), W::Rigid(n) if self.own.iter().any(|o| o.world == n))
                {
                    return Err(format!("`{name}`, a use's binder of a macro, bound where its signature's rib does not have it: not yet"));
                }
                // A part of a sort where a family is wanted (a procedure
                // type's parameter, a description or one named): the member
                // it is, as an own binder's.
                if let (Ty::Sort(..), Ty::Fam(f, ws)) = (&t, want)
                    && self.lib.members.contains_key(f)
                {
                    let (f, ws) = (f.clone(), ws.clone());
                    return self.member(s, &f, &ws);
                }
                return Ok(self.param(&name, &t, want));
            }
            // A name from outside the macro a template defines (step 2f):
            // code of the world where it is defined, which its uses' code
            // may hold whatever their world (`m-from-def`), as the expander
            // resolves it where the `define-syntax` is.
            if let Some(k) = self.outside.iter().position(|o| *o == name) {
                return match want {
                    Ty::Sort(h, ws) if h == "code" => Ok(Term::App("m-from-def".into(), vec![W::Rigid(format!("o{k}")), ws[0].clone()], vec![user(&name)])),
                    _ => Err(format!("`{name}`, from outside the macro a template defines, where no expression is wanted: not yet")),
                };
            }
            if self.groups.iter().any(|g| g.vars.contains(&name) && g.name.starts_with("§refs")) {
                return Err(format!("refused: `{name}` is bound in each repetition of a part, and referred to under fewer ellipses than it is bound: which repetition's it is is not said"));
            }
            if self.groups.iter().any(|g| g.vars.contains(&name)) {
                return Err(format!("`{name}`, a part of a list by ellipsis, placed under fewer ellipses than the pattern has it: not yet"));
            }
            if let Ty::Sort(h, ws) = want
                && h == "binder"
            {
                return self.own_bound(&name, ws, h);
            }
            // A template's own description or place binder (step 3).
            if let Ty::Sort(h, ws) = want
                && (h == "dbinder" || h == "pbinder")
            {
                return self.own_bound(&name, ws, h);
            }
            // A template's own binder of a macro (step 2g), bound.
            if let Ty::Sort(h, ws) = want
                && worlds::is_mac(h)
            {
                let t = self.own_bound(&name, ws, "binder")?;
                if let Some(o) = self.own.last_mut().filter(|o| o.name == name && !self.finding) {
                    o.mac = Some(h.clone());
                }
                return Ok(match t {
                    Term::App(_, ws, args) => Term::App(format!("m-own-{h}"), ws, args),
                    t => t,
                });
            }
            // A use's head, a template's own binder of a macro (step 2g):
            // the innermost of its name where the use is.
            if let Ty::Sort(k, vs) = want
                && worlds::is_mref(k)
            {
                let Some(Ok((i, steps))) = self.scope(&name, &vs[0], false) else {
                    return Err(format!("`{name}`, a template's own binder, used as a macro where its scope is not known: not yet"));
                };
                let o = self.own[i].clone();
                if o.mac.as_deref().map(|m| &m[3..]) != Some(&k[4..]) {
                    return Err(format!("`{name}`, a template's own binder, used as a macro of another signature: not yet"));
                }
                let ev = self.evidence(&o, steps);
                return Ok(Term::App(format!("m-own-mac{}-ref", &k[4..]), vec![o.from.clone(), W::Rigid(o.world.clone()), vs[0].clone()], vec![Term::Var(o.var.clone()), ev]));
            }
            if self.own_names.contains(&name)
                && let Ty::Sort(h, ws) = want
                && h == "code"
            {
                return self.own_ref(&name, &ws[0]);
            }
            // An own description or place binder named in a description.
            if self.own_dnames.contains(&name)
                && let Ty::Sort(h, ws) = want
                && h == "desc"
            {
                return self.own_dref(&name, &ws[0]);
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
                let m = self.interner.name(head_sym(s).expect("a head")).to_string();
                let is = self.lib.uses_of(&m, "desc")?;
                let (_, operands) = s.split().expect("a list");
                self.apply_first(&is, operands, want, &format!("a use of `{m}`"))
            }
            Ty::Sort(h, ws) if h == "desc" && !matches!(s.shape(), Shape::Symbol(_)) && (self.has_dots(s) || self.mentions_param(s) || self.mentions_dref(s)) => self.desc_parts(s, &ws[0]),
            // Written as it is, an ellipsis in it is the transcriber's: a
            // repetition of nothing the pattern repeats, or of a part.
            Ty::Datum if self.has_dots(s) => Err("an ellipsis in a part written as it is: not yet".into()),
            Ty::Sort(h, ws) if h == "desc" => {
                self.moduleof_labels(s)?;
                Ok(Term::App("m-free-desc".into(), vec![ws[0].clone()], vec![Term::Quote(shown(s, self.interner))]))
            }
            Ty::Sort(h, _) if h == "dbinder" => Err("a template's own description binder not a name: not yet".into()),
            Ty::Sort(h, _) if h == "pbinder" => Err("a template's own place binder not a name: not yet".into()),
            Ty::Sort(h, _) if h == "binder" => Err("a template's own binder not a name: not yet".into()),
            // A name the template does not bind, where an identifier is
            // wanted: one of any world, as `m-free`'s code; an own binder
            // there not yet.
            Ty::Sort(h, ws) if h == "ident" && s.sym().is_some() => match self.interner.name(s.sym().expect("a name")) {
                n if self.own_names.iter().any(|o| o == n) => Err(format!("`{n}`, a template's own binder, where an identifier is wanted: not yet")),
                n => Ok(Term::App("m-free-ident".into(), vec![ws[0].clone()], vec![Term::Quote(n.to_string())])),
            },
            Ty::Sort(h, _) => Err(format!("a part of sort `{h}` written: not yet")),
            Ty::Fam(f, ws) => self.member(s, f, ws),
            Ty::Datum => Ok(Term::Quote(shown(s, self.interner))),
            Ty::Other(t) => Err(format!("a part of type `{t}`: not yet")),
        }
    }

    /// `(define-syntax n [σ] (syntax-rules …))`, `s`, a definition from
    /// world `ws[0]` to `ws[1]` (step 2f): the binder `n`, and the
    /// transformer as the expansion writes it (`m-rules`), each name from
    /// the template code of the world where it is defined. Each clause of
    /// the macro it defines is a witness beside it, a definition of the
    /// type the defined macro's signature gives that clause, its names from
    /// outside the defined macro its parameters (`m-from-def`): checked
    /// once, here, for every use.
    fn define_syntax(&mut self, s: Syn, ws: &[W]) -> Result<Term, String> {
        let items = s.list().unwrap_or_default();
        let (n, sig, rules) = match items[..] {
            [_, n, r] => (n, None, r),
            [_, n, sig, r] => (n, Some(sig), r),
            _ => return Err("a `define-syntax` a template writes, not of a name and a transformer: not yet".into()),
        };
        let clauses = match self.lib.inner.get(&s.0.raw()) {
            Some(Ok(cs)) => cs,
            Some(Err(why)) => return Err(why.clone()),
            None => return Err("a macro a template defines: not yet".into()),
        };
        let (a, b) = (ws[0].clone(), ws[1].clone());
        // A use's binder of a macro of a signature (step 2g): defined as one.
        let mac = n.sym().and_then(|x| match self.params.get(self.interner.name(x)) {
            Some(Ty::Sort(h, _)) if worlds::is_mac(h) => Some(h.clone()),
            _ => None,
        });
        let binder = self.elab(n, &Ty::Sort(mac.clone().unwrap_or("binder".into()), vec![a.clone(), b.clone()]))?;
        // A use's part in its transformer, placed where it may be placed
        // more than once (Herman's `rules`, `many`).
        self.in_many += 1;
        let made = self.rules(rules, &a);
        self.in_many -= 1;
        let made = made?;
        let k = self.defined;
        self.defined += 1;
        for (i, c) in clauses.iter().enumerate() {
            // A pattern variable of it the template's name too: the
            // template's transcriber writes the use's part there.
            if let Some((p, _)) = c.said.params.iter().find(|(p, _)| self.params.contains_key(p) || self.own_names.contains(p) || self.outside.contains(p)) {
                return Err(format!("`{p}`, a pattern variable of the macro a template defines, a name of the template too: not yet"));
            }
            // The names from outside it: the clause's parameters', its
            // own binders', and those from outside it, that the defined
            // macro's template writes, in the order it writes them.
            let mut outside: Vec<String> = Vec::new();
            syms_in(c.template, &mut |x| {
                let x = self.interner.name(x).to_string();
                let from = self.params.contains_key(&x) || self.own_names.contains(&x) || self.outside.contains(&x);
                if from && !c.said.params.iter().any(|(p, _)| *p == x) && !outside.contains(&x) {
                    outside.push(x);
                }
            });
            let name = format!("{}-{k}-{i}", self.name);
            self.witnesses.push(clause(self.lib, self.is_macro, &c.said, &c.groups, &name, c.template, self.interner, &outside)?);
        }
        let ctor = match &mac {
            Some(h) => format!("m-{h}-define"),
            None => "m-define-syntax".into(),
        };
        Ok(match sig {
            Some(sig) => Term::App(format!("{ctor}/sig"), vec![a, b], vec![binder, Term::Quote(shown(sig, self.interner)), made]),
            None => Term::App(ctor, vec![a, b], vec![binder, made]),
        })
    }

    /// The sort of the macro binder `h` names where `w` is (step 2g), if it
    /// names one: a use's, or the innermost own binder of its name there.
    fn mac_of(&self, h: &str, w: &W) -> Option<String> {
        match self.params.get(h) {
            Some(Ty::Sort(m, _)) if worlds::is_mac(m) => Some(m.clone()),
            Some(_) => None,
            None => match self.scope(h, w, false) {
                Some(Ok((i, _))) => self.own[i].mac.clone(),
                _ => None,
            },
        }
    }

    /// The own binder named `name` in scope at world `w`, the innermost:
    /// found by the worlds from `w` back, each made by a binder from the
    /// one before, until the own binder's (each step's binder onto the
    /// list, outermost last). Where the worlds do not lead to it, the one
    /// own binder of its name, if one, of no steps known; `Err` if more.
    /// Of descriptions' names if `desc` (a description's or a place's
    /// binder), else values' (a value's or a place's): a binder of the
    /// other only a step.
    fn scope(&self, name: &str, w: &W, desc: bool) -> Option<Result<(usize, Option<Vec<Step>>), ()>> {
        let named = |o: &Own| o.name == name && (o.sort == "pbinder" || (o.sort == "dbinder") == desc);
        let mut steps = Vec::new();
        let mut at = self.find(w);
        loop {
            let W::Rigid(n) = at.clone() else { break };
            // Where a repetition is, or where the list ends: on from where
            // the loop starts, by no binder known (`m-in` says none).
            if let Some(l) = self.loops_at.iter().find(|l| (l.in_arm && l.at == n) || l.end == n) {
                at = self.find(&l.start);
                return match self.scope(name, &at, desc) {
                    Some(Ok((i, _))) => Some(Ok((i, None))),
                    r => r,
                };
            }
            if let Some(i) = self.own.iter().position(|o| o.world == n) {
                if named(&self.own[i]) {
                    return Some(Ok((i, Some(steps))));
                }
                let o = &self.own[i];
                steps.push(Step { binder: Term::Var(o.var.clone()), sort: "own".into(), from: o.from.clone(), to: at.clone() });
                at = self.find(&o.from);
                continue;
            }
            match self.made_by(&n) {
                Some(step) => {
                    at = self.find(&step.from);
                    steps.push(step);
                }
                None => break,
            }
        }
        let mut of = self.own.iter().enumerate().filter(|(_, o)| named(o));
        match (of.next(), of.next()) {
            (Some((i, _)), None) => Some(Ok((i, None))),
            (Some(_), Some(_)) => Some(Err(())),
            (None, _) => None,
        }
    }

    /// The use's binder whose world after it is `n`, a step back.
    fn made_by(&self, n: &str) -> Option<Step> {
        for (p, t) in &self.params {
            let Ty::Sort(h, ws) = t else { continue };
            if !(h == "binder" || worlds::is_mac(h)) || ws.len() != 2 || !matches!(self.find(&ws[1]), W::Rigid(m) if m == n) {
                continue;
            }
            let (from, binder) = match self.lifted.get(p) {
                Some((f, t)) => (f.clone(), t.clone()),
                None => (ws[0].clone(), user(p)),
            };
            return Some(Step { binder, sort: h.clone(), from, to: ws[1].clone() });
        }
        None
    }

    /// That a world is in own binder `o`'s scope, by `steps` (`m-in`); none
    /// known, `o`'s own world, for the checker to say.
    fn evidence(&self, o: &Own, steps: Option<Vec<Step>>) -> Term {
        let f = W::Rigid(o.world.clone());
        let mut ev = Term::App("m-in-refl".into(), vec![f.clone()], vec![]);
        let Some(steps) = steps else { return ev };
        for st in steps.into_iter().rev() {
            let ctor = match st.sort.as_str() {
                "own" => "m-in-own".to_string(),
                "binder" => "m-in-binder".to_string(),
                m => format!("m-in-{m}"),
            };
            ev = Term::App(ctor, vec![f.clone(), st.from, st.to], vec![st.binder, ev]);
        }
        ev
    }

    /// Whether code of world `have` may be placed in `want`: one world, or
    /// one proposed yet, or through the template's own binders after it.
    fn reaches(&self, have: &W, want: &W) -> bool {
        let h = self.find(have);
        let mut w = self.find(want);
        loop {
            if w == h || matches!(w, W::Var(_)) || matches!(h, W::Var(_)) {
                return true;
            }
            let W::Rigid(n) = &w else { return false };
            if let Some(l) = self.loops_at.iter().find(|l| (l.in_arm && l.at == *n) || l.end == *n) {
                w = self.find(&l.start);
                continue;
            }
            match self.own.iter().find(|o| o.world == *n) {
                Some(o) => w = self.find(&o.from),
                None => return false,
            }
        }
    }

    /// Whether use's binder `x`, of world `have` after it, is referred to at
    /// `want` past only binders of its own rib (and the template's own):
    /// Herman's rib, whose names are one each; not yet here.
    fn within_rib(&self, x: &str, have: &W, want: &W) -> bool {
        let Some(rib) = self.rib_of.get(x).map(|w| self.find(w)) else { return false };
        let h = self.find(have);
        let mut w = self.find(want);
        loop {
            if w == h {
                return true;
            }
            let W::Rigid(n) = &w else { return false };
            if let Some(o) = self.own.iter().find(|o| o.world == *n) {
                w = self.find(&o.from);
                continue;
            }
            let Some((p, from)) = self.params.iter().find_map(|(p, t)| match t {
                Ty::Sort(k, ws) if k == "binder" && ws.len() == 2 && self.find(&ws[1]) == w => Some((p.clone(), ws[0].clone())),
                _ => None,
            }) else {
                return false;
            };
            if self.rib_of.get(&p).map(|r| self.find(r)) != Some(rib.clone()) {
                return false;
            }
            w = self.find(&from);
        }
    }

    /// A reference to a use's binder of a macro of the `k`th signature,
    /// `r`, of world `have`, where one of `want` is wanted: the same world,
    /// or through the template's own binders after it; none else.
    fn mref_weakened(&mut self, r: Term, k: &str, have: &W, want: &W) -> Option<Term> {
        let (h, w) = (self.find(have), self.find(want));
        if h == w || matches!(w, W::Var(_)) || matches!(h, W::Var(_)) {
            self.unify(have, want);
            return Some(r);
        }
        let W::Rigid(n) = &w else { return None };
        let o = self.own.iter().find(|o| o.world == *n)?.clone();
        let inner = self.mref_weakened(r, k, have, &o.from)?;
        Some(Term::App(format!("m-weaken-mref{k}"), vec![o.from.clone(), W::Rigid(o.world.clone())], vec![Term::Var(o.var.clone()), inner]))
    }

    /// A use's binder `t`, of sort `h`, from world `have`, placed at `want`,
    /// a template's own world after it: through each own binder between;
    /// none if `want` is no such world. Where it starts not known (the
    /// signature does not say), it starts before them, a world the
    /// clause's type may name.
    fn binder_lifted(&mut self, t: Term, h: &str, have: &W, want: &W, after: &W) -> Option<Term> {
        let (hv, w) = (self.find(have), self.find(want));
        if hv == w {
            return Some(t);
        }
        let W::Rigid(n) = &w else { return None };
        let Some(o) = self.own.iter().find(|o| o.world == *n).cloned() else {
            if matches!(hv, W::Var(_)) {
                self.unify(have, want);
                return Some(t);
            }
            return None;
        };
        let inner = self.binder_lifted(t, h, have, &o.from, after)?;
        let ctor = if h == "binder" { "m-weaken-binder".to_string() } else { format!("m-weaken-{h}") };
        Some(Term::App(ctor, vec![o.from.clone(), W::Rigid(o.world.clone()), after.clone()], vec![Term::Var(o.var.clone()), inner]))
    }

    /// `s`, a use of a macro a binder of sort `m` binds (step 2g), where a
    /// `want` is wanted: its constructor, `m-macI-use`, its binder at its
    /// head; its result of the world just after the binder.
    fn mac_use(&mut self, s: Syn, m: &str, want: &Ty) -> Result<Term, String> {
        let k: usize = m.trim_start_matches("mac").parse().map_err(|_| format!("`{m}` is no macro's binder"))?;
        let Some(&i) = self.lib.macs.get(&k) else { return Err(format!("a use of a macro a binder binds, `{m}`: not yet")) };
        let made = ty(&self.lib.entries[i].said.result, &self.lib.entries[i].said.families);
        match (&made, want) {
            (Ty::Sort(a, _), Ty::Sort(b, _)) if a == b => {}
            _ => return Err(format!("`{}`, a use of a macro a binder binds, where it makes no {}", shown(s, self.interner), match want { Ty::Sort(b, _) => b.as_str(), _ => "such part" })),
        }
        self.apply_first(&[i], s, want, "a use of a macro a binder binds")
    }

    /// Transformer `s` as the expansion writes it, of world `w` (step 2f):
    /// written as it is, but each name from the template, code of `w`
    /// (`m-code-rules`), and `(... ...)` the defined macro's ellipsis.
    fn rules(&mut self, s: Syn, w: &W) -> Result<Term, String> {
        let word = |e: &Self, s: Syn| Term::App("m-rules-word".into(), vec![w.clone()], vec![Term::Quote(shown(s, e.interner))]);
        if let Some(n) = s.sym() {
            let name = self.interner.name(n).to_string();
            if name == "..." {
                return Err("`...` in a macro a template defines, the template's: not yet".into());
            }
            if self.groups.iter().any(|g| g.vars.contains(&name)) {
                return Err(format!("`{name}`, a part of a list by ellipsis, in a macro a template defines: not yet"));
            }
            if self.params.contains_key(&name) || self.own_names.contains(&name) || self.outside.contains(&name) {
                let c = self.elab(s, &Ty::Sort("code".into(), vec![w.clone()]))?;
                return Ok(Term::App("m-code-rules".into(), vec![w.clone()], vec![c]));
            }
            return Ok(word(self, s));
        }
        let Some((items, tail)) = s.parts() else { return Ok(word(self, s)) };
        let items: Vec<Syn> = items.collect();
        let dots = |e: &Self, x: Syn| x.sym().is_some_and(|n| e.interner.name(n) == "...");
        if items.len() == 2 && tail.is_none() && dots(self, items[0]) && dots(self, items[1]) {
            return Ok(Term::App("m-rules-word".into(), vec![w.clone()], vec![Term::Quote("...".into())]));
        }
        let mut found = false;
        syms_in(s, &mut |x| {
            let x = self.interner.name(x);
            found |= x == "..." || self.params.contains_key(x) || self.own_names.iter().any(|o| o == x) || self.outside.iter().any(|o| o == x) || self.groups.iter().any(|g| g.vars.iter().any(|v| v == x));
        });
        if !found {
            return Ok(word(self, s));
        }
        let mut out = match tail {
            Some(t) => self.rules(t, w)?,
            None => Term::App("m-rules-word".into(), vec![w.clone()], vec![Term::Quote("()".into())]),
        };
        for x in items.into_iter().rev() {
            let r = self.rules(x, w)?;
            out = Term::App("m-rules-pair".into(), vec![w.clone()], vec![r, out]);
        }
        Ok(out)
    }

    /// A description `s` the template writes, of world `w`, with parts or
    /// an ellipsis (step 2e): a list of descriptions, a member of the
    /// library's family of them (`worlds::DESCS`), made one (`m-famK-desc`):
    /// each word one written, each part one a use gives, a `T ...` a loop.
    /// Its parts all of `w`, moved as any description part is. But a form
    /// the kernel says the scopes of (`description-forms`: `poly`, `mu`,
    /// `moduleof`, a procedure type, …) is its constructor's, its parts
    /// placed by those scopes, whatever they are. Another that binds, or
    /// names values (`load-moduleof`), around a part not a description is
    /// not yet; nor is a part not a description, but a label as a
    /// `sumof`'s or `productof`'s item has it.
    fn desc_parts(&mut self, s: Syn, w: &W) -> Result<Term, String> {
        self.moduleof_labels(s)?;
        let Some(items) = s.list() else {
            return Err("a dotted description with parts: not yet".into());
        };
        let given = |e: &Self, n: fixpt_read::Sym| {
            let n = e.interner.name(n);
            e.params.contains_key(n) || e.groups.iter().any(|g| g.vars.iter().any(|v| v == n))
        };
        let head = items.first().and_then(|h| h.sym()).filter(|h| !given(self, *h)).map(|h| self.interner.name(h).to_string());
        let whole = self.only_desc_parts(s);
        // A form of descriptions the kernel says the scopes of
        // (`description-forms`): its parts placed by them, whatever they are.
        // Of a world of its own, moved where it is wanted, as any
        // description; or, where it refers to a use's description or place
        // binder, of the world it is wanted at, not moved.
        if let Some(is) = head.as_deref().and_then(|h| self.lib.descs.get(h)).cloned() {
            let h = head.as_deref().expect("a head");
            let (_, operands) = s.split().expect("a list");
            let v = if self.mentions_dref(s) { w.clone() } else { self.fresh() };
            let t = self.apply_first(&is, operands, &Ty::Sort("desc".into(), vec![v.clone()]), &format!("`({h} …)`"))?;
            return Ok(self.desc_moved(t, &v, w));
        }
        if let Some(h) = head.as_deref().filter(|h| BINDS.contains(h) && !whole) {
            return Err(format!("`{h}`, a description that binds or names values, around a part not a description: not yet"));
        }
        if !whole && items.iter().any(|i| i.sym().is_some_and(|n| self.interner.name(n) == ":")) {
            return Err("a procedure type's parameter named, `(x : T)`, around a part not a description: not yet".into());
        }
        let f = worlds::DESCS.to_string();
        let labelled = std::mem::replace(&mut self.in_sum, matches!(head.as_deref(), Some("sumof" | "productof")));
        let outer = self.label.take();
        if labelled && items.len() == 2 {
            self.label = items[0].sym().map(|n| self.interner.name(n).to_string()).filter(|n| matches!(self.params.get(n), Some(Ty::Datum)));
        }
        // Of a world of its own, its parts' (each moved to the first's); or,
        // where it refers to a use's description or place binder, of the
        // world it is wanted at, not moved.
        let v = if self.mentions_dref(s) { w.clone() } else { self.fresh() };
        let made = self.member(s, &f, std::slice::from_ref(&v));
        (self.in_sum, self.label) = (labelled, outer);
        let t = Term::App(format!("{}-desc", (self.lib.fam)(&f)), vec![v.clone()], vec![made?]);
        Ok(self.desc_moved(t, &v, w))
    }

    /// Description `t` of world `have`, where one of `want` is wanted:
    /// moved (`m-desc-moved`) if the worlds proposed are not one, as Herman
    /// places a description part whatever its scope (`Aligner::placed`),
    /// its names resolved where the expansion has it, by FX-26's checker.
    /// A description proposes no world.
    fn desc_moved(&mut self, t: Term, have: &W, want: &W) -> Term {
        Term::Moved(have.clone(), want.clone(), Box::new(t))
    }

    /// Own binder `name` bound, where a binder of sort `sort` from `ws[0]`
    /// to `ws[1]` is wanted: a world of its own after it.
    fn own_bound(&mut self, name: &str, ws: &[W], sort: &str) -> Result<Term, String> {
        // A description's or a place's in each repetition: not yet.
        if self.depth > 0 && sort != "binder" {
            return Err(format!("a template's own {} binder under an ellipsis: not yet", if sort == "dbinder" { "description" } else { "place" }));
        }
        if self.finding {
            if !self.own_names.iter().any(|n| n == name) {
                self.own_names.push(name.to_string());
            }
            if sort != "binder" && !self.own_dnames.iter().any(|n| n == name) {
                self.own_dnames.push(name.to_string());
            }
            if self.depth > 0 && !self.loop_names.iter().any(|n| n == name) {
                self.loop_names.push(name.to_string());
            }
            return Ok(user(name));
        }
        // One in each repetition, each its own world: the repetition's of
        // the loop around it (`own_loop`), one binder in each, as yet.
        let looped = self.depth > 0;
        if looped && !self.loops_at.last().is_some_and(|l| l.in_arm && l.name == name && l.depth == self.depth && l.own.is_none()) {
            // One the first pass did not reach: found now, for the next.
            if !self.loop_names.iter().any(|n| n == name) {
                self.loop_names.push(name.to_string());
            }
            return Err(format!("a template's own binder, `{name}`, under an ellipsis: not yet"));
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
        // Bound again, shadowing: a parameter of its own, of a name no own
        // binder's parameter has and no part's (a name may be `x/f1` itself),
        // nor one from outside.
        let taken = |v: &str| self.own.iter().any(|o| o.var == user_var(v)) || self.params.contains_key(v) || self.outside.iter().any(|o| o == v);
        let mut var = name.to_string();
        while taken(&var) {
            var = format!("{var}/{own}");
        }
        let var = user_var(&var);
        self.own.push(Own { name: name.to_string(), var: var.clone(), from: from.clone(), world: own.clone(), mac: None, looped, sort: sort.to_string() });
        if looped && let Some(l) = self.loops_at.last_mut() {
            l.own = Some(self.own.len() - 1);
        }
        Ok(Term::App(format!("m-own-{sort}"), vec![from, W::Rigid(own)], vec![Term::Var(var)]))
    }

    /// Own binder `name` referred to, code of `w` wanted: the innermost of
    /// its name where `w` is. Through own binders alone, weakened
    /// (`m-weaken`); past a use's binder, by its scope (`m-own-ref`).
    fn own_ref(&mut self, name: &str, w: &W) -> Result<Term, String> {
        // Where a repetition is, before its own binder: the binder of the
        // repetition before, or one around the loop in the first, which
        // its name does not tell apart (Herman's refusal).
        if let W::Rigid(n) = self.find(w)
            && self.loops_at.iter().any(|l| l.in_arm && l.at == n && l.name == name)
        {
            return Err(format!("refused: `{name}` is bound by the repetitions before this one, which its name does not tell apart: a repeated part refers to no binder it repeats in its own scope"));
        }
        let (i, steps) = match self.scope(name, w, false) {
            Some(Ok(found)) => found,
            Some(Err(())) => return Err(format!("a template's own binder, `{name}`, bound twice, referred to where its scope is not known: not yet")),
            None => return Err(format!("a template's own binder, `{name}`, referred to where it is not bound: not yet")),
        };
        let o = self.own[i].clone();
        if let Some(steps) = steps.filter(|st| st.iter().any(|x| x.sort != "own")) {
            let ev = self.evidence(&o, Some(steps));
            return Ok(Term::App("m-own-ref".into(), vec![o.from.clone(), W::Rigid(o.world.clone()), w.clone()], vec![Term::Var(o.var.clone()), ev]));
        }
        let ws = vec![o.from.clone(), W::Rigid(o.world.clone())];
        let r = Term::App("m-ref".into(), ws.clone(), vec![Term::App("m-own-binder".into(), ws, vec![Term::Var(o.var.clone())])]);
        Ok(self.weakened(r, &W::Rigid(o.world), w))
    }

    /// Own description or place binder `name` named in a description of
    /// `w`: the innermost of its name where `w` is, by its scope
    /// (`m-own-dref`); a description of where it is named, not moved, so
    /// that one named outside its scope is refused.
    fn own_dref(&mut self, name: &str, w: &W) -> Result<Term, String> {
        let (i, steps) = match self.scope(name, w, true) {
            Some(Ok(found)) => found,
            Some(Err(())) => return Err(format!("a template's own description binder, `{name}`, bound twice, named where its scope is not known: not yet")),
            None => return Err(format!("a template's own description binder, `{name}`, named where it is not bound: not yet")),
        };
        let o = self.own[i].clone();
        let ev = self.evidence(&o, steps);
        Ok(Term::App("m-own-dref".into(), vec![o.from.clone(), W::Rigid(o.world.clone()), w.clone()], vec![Term::Var(o.var.clone()), ev]))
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
            && let Some(o) = self.own.iter().find(|o| o.world == *n).cloned()
        {
            let inner = self.weakened(t, have, &o.from);
            return Term::App("m-weaken".into(), vec![o.from, W::Rigid(o.world)], vec![Term::Var(o.var), inner]);
        }
        // Where a repetition of an own binder's loop is, or where its list
        // ends: from where it starts, by the loop's lift, if it reaches.
        // Where a use's binders' list placed under own binders ends (its
        // loop of no binder's name): from where the group ends.
        if let W::Rigid(n) = &w
            && let Some((k, lift, start, used)) = self.loops_at.iter().find_map(|l| {
                if l.in_arm && l.at == *n {
                    Some((l.n, "lift", l.start.clone(), l.name.is_empty()))
                } else if l.end == *n {
                    Some((l.n, "lifte", l.start.clone(), l.name.is_empty()))
                } else {
                    None
                }
            })
        {
            if !self.reaches(have, &start) {
                if self.not_yet.is_none() {
                    self.not_yet = Some(if used {
                        "code from before a list of a use's binders by ellipsis, placed past them under the template's own binder: not yet".into()
                    } else {
                        "code of a template's own binder under an ellipsis, placed past the binders of the repetitions after it: not yet".into()
                    });
                }
                return t;
            }
            let inner = self.weakened(t, have, &start);
            return Term::App(format!("§{lift}{k}"), vec![], vec![inner]);
        }
        t
    }

    /// Value `t` of family `f`, of one world, `have`, where one of `want`
    /// is wanted, a template's own world after it: weakened through each
    /// own binder between, by the family's map (`weaken_maps`). `None` if
    /// `want` is no such world; why not, if the family has no map.
    fn fam_weakened(&mut self, t: Term, f: &str, have: &W, want: &W) -> Option<Result<Term, String>> {
        let (h, w) = (self.find(have), self.find(want));
        if h == w || matches!(w, W::Var(_)) || matches!(h, W::Var(_)) {
            self.unify(have, want);
            return Some(Ok(t));
        }
        let W::Rigid(n) = &w else { return None };
        let o = self.own.iter().find(|o| o.world == *n)?.clone();
        if let Err(why) = self.weaken_maps(f, &mut Vec::new()) {
            return Some(Err(why));
        }
        let inner = match self.fam_weakened(t, f, have, &o.from)? {
            Ok(t) => t,
            e => return Some(e),
        };
        if !self.weakens.iter().any(|x| x == f) {
            self.weakens.push(f.to_string());
        }
        Some(Ok(Term::App(format!("{}-weaken", (self.lib.fam)(f)), vec![o.from, W::Rigid(o.world)], vec![Term::Var(o.var), inner])))
    }

    /// Family `f`'s map, `m-famK-weaken`, onto `out` with those of the
    /// families it needs, each once: a value of one world `a` made one of
    /// `b`, a template's own world after it, by taking it apart and making
    /// each member again of its parts weakened (`m-weaken`,
    /// `m-weaken-binder`, `m-desc-moved`, a family's map), those of the
    /// member's own worlds as they are. Checked as any definition is, so
    /// nothing is trusted that `m-weaken` and `m-weaken-binder` are not.
    /// Why not, where a part has no weakening.
    fn weaken_maps(&self, f: &str, out: &mut Vec<(String, String)>) -> Result<(), String> {
        if out.iter().any(|(x, _)| x == f) {
            return Ok(());
        }
        let fam = (self.lib.fam)(f);
        out.push((f.to_string(), String::new()));
        let k = out.len() - 1;
        let mut arms = Vec::new();
        for &(j, i) in self.lib.members.get(f).map(|v| v.as_slice()).unwrap_or(&[]) {
            let said = &self.lib.entries[i].said;
            let Ty::Fam(_, rws) = ty(&said.result, &said.families) else { return Err(format!("`{fam}`'s member not of it")) };
            let [W::Rigid(r)] = &rws[..] else { return Err(format!("`{fam}`'s member of other worlds: not yet")) };
            let xs: Vec<&String> = said.worlds.iter().filter(|w| *w != r).collect();
            let named = |w: &W| match w {
                W::Rigid(n) if n == r => "b".to_string(),
                W::Rigid(n) => xs.iter().position(|x| *x == n).map(|p| format!("x{p}")).unwrap_or_else(|| n.clone()),
                W::Var(_) => String::new(),
            };
            let mut args = Vec::new();
            for (p, (_, t)) in said.params.iter().enumerate() {
                let t = ty(t, &said.families);
                let at_r = |ws: &[W]| ws.iter().any(|w| matches!(w, W::Rigid(n) if n == r));
                args.push(match &t {
                    Ty::Sort(_, ws) | Ty::Fam(_, ws) if !at_r(ws) => format!("p{p}"),
                    Ty::Sort(h, ws) if h == "code" && ws.len() == 1 => format!("((proj m-weaken a b) o p{p})"),
                    Ty::Sort(h, ws) if h == "desc" && ws.len() == 1 => format!("((proj m-desc-moved a b) p{p})"),
                    Ty::Sort(h, ws) if h == "binder" && ws.len() == 2 && !at_r(&ws[1..]) => format!("((proj m-weaken-binder a b {}) o p{p})", named(&ws[1])),
                    Ty::Fam(g, ws) if ws.len() == 1 => {
                        self.weaken_maps(g, out)?;
                        format!("((proj {}-weaken a b) o p{p})", (self.lib.fam)(g))
                    }
                    Ty::Sort(..) | Ty::Fam(..) => return Err(format!("a family's value, `{fam}`, of a part of type `{}`: not yet", said.params[p].1)),
                    _ => format!("p{p}"),
                });
            }
            let ps: Vec<String> = (0..said.params.len()).map(|p| format!("p{p}")).collect();
            let ws: Vec<String> = said.worlds.iter().map(|w| named(&W::Rigid(w.clone()))).collect();
            let body = format!("((proj {fam}-{j} {}){}{})", ws.join(" "), if args.is_empty() { "" } else { " " }, args.join(" "));
            let l = format!("(lambda ({}) {body})", ps.join(" "));
            arms.push(if xs.is_empty() { l } else { format!("(plambda ({}) {l})", (0..xs.len()).map(|p| format!("(x{p} type)")).collect::<Vec<_>>().join(" ")) });
        }
        let eff = "(maxeff (read @globals) spin)";
        out[k].1 = format!("(define* {fam}-weaken (poly ((a type) (b type)) (subr {eff} ((m-own a b) ({fam} a)) ({fam} b)))\n  (plambda ((a type) (b type)) (lambda (o v) ((proj {fam}-case a ({fam} b) {eff}) v {}))))\n", arms.join(" "));
        Ok(())
    }

    /// Pattern variable `name`, of type `t`, where a `want` is wanted.
    fn param(&mut self, name: &str, t: &Ty, want: &Ty) -> Term {
        match (t, want) {
            // A use's binder referred to: code of the world after it.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "binder" && k == "code") => {
                // Past another use's binder (a `define-rec` group's member
                // in the scope of those after it): no weakening crosses
                // one (decision A), not yet.
                if !self.reaches(&ws[1], &vs[0]) && self.within_rib(name, &ws[1], &vs[0]) && self.not_yet.is_none() {
                    self.not_yet = Some(format!("`{name}`, a use's binder, referred to past another use's binder: not yet"));
                }
                let r = Term::App("m-ref".into(), ws.clone(), vec![user(name)]);
                self.weakened(r, &ws[1], &vs[0])
            }
            // A use's place binder referred to as a value (`letrena`'s):
            // code of the world after it, as a binder's.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "pbinder" && k == "code") => {
                let r = Term::App("m-pref".into(), ws.clone(), vec![user(name)]);
                self.weakened(r, &ws[1], &vs[0])
            }
            // A use's description or place binder referred to in a
            // description: one of the world just after it, and not moved,
            // as a description part is, so that a reference outside its
            // scope, or past another binder (Herman's K), is refused.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if ((h == "dbinder" || h == "pbinder") && k == "desc") => {
                let c = if h == "dbinder" { "m-dref" } else { "m-pdref" };
                // Where a loop is, past the binders of its list (its
                // worlds `iK`, `jK`, `eK`), no evidence reaches yet; past
                // other binders, the checker refuses it, as Herman does.
                match (self.find(&ws[1]), self.find(&vs[0])) {
                    (W::Rigid(a), W::Rigid(b)) if a != b && self.not_yet.is_none() => {
                        if self.own.iter().any(|o| o.world == b) {
                            self.not_yet = Some(format!("`{name}`, a use's binder referred to in a description under the template's own binder: not yet"));
                        } else if loop_world(&b) {
                            self.not_yet = Some(format!("`{name}`, a use's binder referred to in a description past the binders of a list by ellipsis: not yet"));
                        }
                    }
                    _ => {}
                }
                self.unify(&ws[1], &vs[0]);
                Term::App(c.into(), ws.clone(), vec![user(name)])
            }
            // An expression part, under the template's own binders.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "code" && k == "code") => self.weakened(user(name), &ws[0], &vs[0]),
            // An identifier part, an expression (Herman's `id`).
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "ident" && k == "code") => {
                let c = Term::App("m-ident-code".into(), ws.clone(), vec![user(name)]);
                self.weakened(c, &ws[0], &vs[0])
            }
            // An expression part where a `lambda` is wanted: Herman's, its
            // use's checked where it is.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "code" && k == "lambda-code") => {
                let c = self.weakened(user(name), &ws[0], &vs[0]);
                Term::App("m-as-lambda".into(), vs.clone(), vec![c])
            }
            // A description part, placed whatever its scope.
            (Ty::Sort(h, ws), Ty::Sort(k, vs)) if (h == "desc" && k == "desc") => self.desc_moved(user(name), &ws[0], &vs[0]),
            // A family's value where one that includes it is wanted: coerced.
            (Ty::Fam(f, ws), Ty::Fam(g, vs)) if f != g && self.lib.subs.iter().any(|(a, b)| a == f && b == g) => {
                let (ws, vs) = (ws.clone(), vs.clone());
                let t = self.param(name, &Ty::Fam(f.clone(), ws), &Ty::Fam(f.clone(), vs.clone()));
                Term::App(format!("{}-as-{}", (self.lib.fam)(f), (self.lib.fam)(g)), vs, vec![t])
            }
            // A use's binder placed past the template's own binders: what
            // is in its scope is the use's, which no code of an own world
            // reaches (step 2g).
            (Ty::Sort(h, ws), Ty::Sort(k, vs))
                if h == k
                    && (h == "binder" || worlds::is_mac(h))
                    && self.find(&ws[0]) != self.find(&vs[0])
                    && matches!(self.find(&vs[0]), W::Rigid(n) if self.own.iter().any(|o| o.world == n)) =>
            {
                let (ws, vs) = (ws.clone(), vs.clone());
                let Some(t) = self.binder_lifted(user(name), h, &ws[0], &vs[0], &ws[1]) else {
                    if self.not_yet.is_none() {
                        self.not_yet = Some(format!("`{name}`, a use's binder, placed under the template's own binder not after its own start: not yet"));
                    }
                    return user(name);
                };
                self.unify(&ws[1], &vs[1]);
                self.lifted.insert(name.to_string(), (vs[0].clone(), t.clone()));
                t
            }
            // A family's value of one world under the template's own
            // binders: weakened by the family's map.
            (Ty::Fam(f, ws), Ty::Fam(g, vs)) if f == g && ws.len() == 1 && self.find(&ws[0]) != self.find(&vs[0]) => {
                let (f, h, w) = (f.clone(), ws[0].clone(), vs[0].clone());
                match self.fam_weakened(user(name), &f, &h, &w) {
                    Some(Ok(t)) => t,
                    Some(Err(why)) => {
                        if self.not_yet.is_none() {
                            self.not_yet = Some(format!("`{name}`, a part under the template's own binder: {why}"));
                        }
                        user(name)
                    }
                    None => user(name),
                }
            }
            // A family's value of data alone (literals, `()`, pairs of
            // them) where a datum is wanted: its datum, by its map, as a
            // literal part is one.
            (Ty::Fam(f, ws), Ty::Datum) if self.lib.families.iter().any(|(t, s)| t == f && worlds::data_only(s)) => {
                let x = (self.lib.fam)(f);
                self.quoted_part(name, &x, ws)
            }
            (Ty::Sort(_, ws), Ty::Sort(_, vs)) | (Ty::Fam(_, ws), Ty::Fam(_, vs)) => {
                let (ws, vs) = (ws.clone(), vs.clone());
                // Only code, and a family's value of one world, is weakened
                // yet: another part under the template's own binders is not
                // elaborated.
                if let (Some(h), Some(w)) = (ws.first(), vs.first())
                    && self.find(h) != self.find(w)
                    && let W::Rigid(n) = self.find(w)
                    && self.own.iter().any(|o| o.world == n)
                    && self.not_yet.is_none()
                {
                    self.not_yet = Some(format!("`{name}`, a part not code, under the template's own binder: not yet"));
                }
                self.unify_all(&ws, &vs);
                user(name)
            }
            _ => user(name),
        }
    }

    /// Part `name`, of family `x` (the library's name) of worlds `ws`, as
    /// its datum.
    fn quoted_part(&mut self, name: &str, x: &str, ws: &[W]) -> Term {
        if !self.quoted.iter().any(|(y, _)| y == x) {
            self.quoted.push((x.to_string(), ws.len()));
        }
        Term::App(format!("{x}-datum"), ws.to_vec(), vec![user(name)])
    }

    /// Whether syntax `s` has an ellipsis in it.
    fn has_dots(&self, s: Syn) -> bool {
        let mut found = false;
        syms_in(s, &mut |n| found |= self.interner.name(n) == "...");
        found
    }

    fn mentions_param(&self, s: Syn) -> bool {
        if let Some(n) = s.sym() {
            let n = self.interner.name(n);
            return self.params.contains_key(n) || self.groups.iter().any(|g| g.vars.iter().any(|v| v == n));
        }
        match s.split() {
            Some((a, d)) => self.mentions_param(a) || self.mentions_param(d),
            None => false,
        }
    }

    /// Whether every part syntax `s` mentions is a description part: no
    /// binder of the use's, nor a family's value, a list by ellipsis or a
    /// datum, nor a template's own description binder, which a form there
    /// might bind again.
    fn only_desc_parts(&self, s: Syn) -> bool {
        if let Some(n) = s.sym() {
            let n = self.interner.name(n);
            return !self.own_dnames.iter().any(|d| d == n)
                && !self.groups.iter().any(|g| g.vars.iter().any(|v| v == n))
                && self.params.get(n).is_none_or(|t| matches!(t, Ty::Sort(h, _) if h == "desc"));
        }
        match s.split() {
            Some((a, d)) => self.only_desc_parts(a) && self.only_desc_parts(d),
            None => true,
        }
    }

    /// Whether syntax `s` mentions a use's description or place binder.
    fn mentions_dref(&self, s: Syn) -> bool {
        if let Some(n) = s.sym() {
            let n = self.interner.name(n);
            return matches!(self.params.get(n), Some(Ty::Sort(h, _)) if h == "dbinder" || h == "pbinder") || self.own_dnames.iter().any(|o| o == n);
        }
        match s.split() {
            Some((a, d)) => self.mentions_dref(a) || self.mentions_dref(d),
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
                if let Some(m) = head.as_deref().and_then(|h| self.mac_of(h, w)) {
                    return self.mac_use(s, &m, &want);
                }
                if let Some(h) = head.as_deref()
                    && !self.params.contains_key(h)
                {
                    // The template's own binder where a form or a macro
                    // reads its name: Herman's refusal, not elaborated.
                    if self.own_names.iter().any(|n| n == h) && ((self.is_macro)(h) || self.lib.forms.contains_key(h)) {
                        return Err(format!("the template's own binder `{h}` written where a form or a macro reads its name: not yet"));
                    }
                    // A use of a macro, before a kernel form of its name.
                    if (self.is_macro)(h) {
                        let is = self.lib.uses_of(h, "code")?;
                        let (_, operands) = s.split().expect("a list");
                        return self.apply_first(&is, operands, &want, &format!("a use of `{h}`"));
                    }
                    if let Some(is) = self.lib.forms.get(h).cloned() {
                        let (_, operands) = s.split().expect("a list");
                        return self.apply_first(&is, operands, &want, &format!("`({h} …)`"));
                    }
                    if super::reserved(h) {
                        return Err(format!("a form the kernel has no signature for, `{h}`: not yet"));
                    }
                }
                // A keyword's construction, its tag written or a label part.
                let (first, _) = s.split().expect("a list");
                let label = matches!(first.shape(), Shape::Keyword(_)) || head.as_deref().is_some_and(|h| matches!(self.params.get(h), Some(Ty::Datum)));
                if label && let Some(is) = self.lib.forms.get("§construct").cloned() {
                    return self.apply_first(&is, s, &want, "a construction");
                }
                let is = self.lib.forms.get("§app").cloned().unwrap_or_default();
                self.apply_first(&is, s, &Ty::Sort("code".into(), vec![w.clone()]), "an application")
            }
            Shape::Nil | Shape::Vector => Err("an expression of `()` or a vector: not yet".into()),
        }
    }

    /// Definitions the template writes, a form from `ws[0]` to `ws[1]`.
    fn form(&mut self, s: Syn, ws: &[W]) -> Result<Term, String> {
        let head = head_sym(s).map(|h| self.interner.name(h).to_string());
        if let Some(m) = head.as_deref().and_then(|h| self.mac_of(h, &ws[0])) {
            return self.mac_use(s, &m, &Ty::Sort("form".into(), ws.to_vec()));
        }
        if let Some(h) = head.as_deref()
            && self.own_names.iter().any(|n| n == h)
            && ((self.is_macro)(h) || self.lib.definitions.contains_key(h))
        {
            return Err(format!("the template's own binder `{h}` written where a form or a macro reads its name: not yet"));
        }
        if let Some(h) = head.as_deref()
            && !self.params.contains_key(h)
            && (self.is_macro)(h)
        {
            let is = self.lib.uses_of(h, "form")?;
            let (_, operands) = s.split().expect("a list");
            return self.apply_first(&is, operands, &Ty::Sort("form".into(), ws.to_vec()), &format!("a use of `{h}`"));
        }
        if head.as_deref() == Some("define-syntax") {
            return self.define_syntax(s, ws);
        }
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
        if let Some((t, d)) = s.split()
            && let Some((dots, rest)) = d.split()
            && dots.sym().is_some_and(|n| self.interner.name(n) == "...")
        {
            return self.ellipsis(&is, s, t, d, rest, f, ws);
        }
        // A member of a family that binds: each use's binder written in it
        // one of its rib, whose scope is the family's first world.
        if ws.len() == 3
            && let Some(&i) = is.iter().find(|&&i| self.fits(&self.lib.entries[i].sig, s, &mut Vec::new()))
        {
            let mut parts = Vec::new();
            self.fits(&self.lib.entries[i].sig, s, &mut parts);
            for x in parts {
                if let Some(n) = x.sym().map(|n| self.interner.name(n).to_string())
                    && matches!(self.params.get(&n), Some(Ty::Sort(h, _)) if h == "binder")
                {
                    self.rib_of.insert(n, ws[0].clone());
                }
            }
        }
        self.apply_first(&is, s, &Ty::Fam(f.to_string(), ws.to_vec()), "a part")
    }

    /// `(t ... . rest)`, `s`, as family `f` of worlds `ws`, its members
    /// `is`, `d` its `(... . rest)`: a loop over the group `t`'s pattern
    /// variables are of, each element's `t` a member of `f` before what
    /// the rest of the group makes, and after the last `rest`; or the group
    /// itself, where `t` is its elements' pattern and `f` its family.
    #[allow(clippy::too_many_arguments)]
    fn ellipsis(&mut self, is: &[usize], s: Syn, t: Syn, d: Syn, rest: Syn, f: &str, ws: &[W]) -> Result<Term, String> {
        let mut names = Vec::new();
        syms_in(t, &mut |n| names.push(self.interner.name(n).to_string()));
        let drivers: Vec<usize> = (0..self.groups.len()).filter(|&k| self.groups[k].vars.iter().any(|v| names.contains(v) && !self.params.contains_key(v))).collect();
        let (gk, g) = match drivers[..] {
            [] => return Err("an ellipsis over no pattern variable under one: not yet".into()),
            [g] => (g, self.groups[g].clone()),
            _ => return Err("a part repeated over two of the pattern's lists by ellipsis together: not yet".into()),
        };
        let Ty::Fam(gf, gws) = g.ty.clone() else { return Err("a group not of a family".into()) };
        // The group itself, where the template writes its elements as the
        // pattern has them, of its family.
        if rest.is_nil() && gf == f && shown(t, self.interner) == shown(g.elem, self.interner) {
            // Under the template's own binders, of one world, weakened by
            // its family's map, as a parameter's (`param`); else not yet.
            if gws.len() == 1 && ws.len() == 1 && self.find(&gws[0]) != self.find(&ws[0]) {
                match self.fam_weakened(Term::Var(g.name.clone()), &gf, &gws[0], &ws[0]) {
                    Some(Ok(t)) => return Ok(t),
                    Some(Err(why)) => return Err(format!("`{}`, a list by ellipsis passed whole, under the template's own binder: {why}", g.name)),
                    None => {}
                }
            }
            if let (Some(h), Some(w)) = (gws.first(), ws.first())
                && self.find(h) != self.find(w)
                && let W::Rigid(n) = self.find(w)
                && self.own.iter().any(|o| o.world == n)
            {
                return Err(format!("`{}`, a list by ellipsis passed whole, under the template's own binder: not yet", g.name));
            }
            self.unify_all(&gws, ws);
            return Ok(Term::Var(g.name.clone()));
        }
        // A template's own binder in each repetition, under no ellipsis
        // within it: its own loop.
        let mut names = Vec::new();
        syms_unrepeated(t, self.interner, &mut |n| names.push(self.interner.name(n).to_string()));
        let looped: Vec<String> = names.iter().filter(|v| self.loop_names.contains(v) && !g.vars.contains(v)).cloned().collect();
        if let Some(name) = looped.first() {
            if looped.iter().any(|v| v != name) {
                return Err(format!("two of a template's own binders, `{name}` and another, in each repetition: not yet"));
            }
            return self.own_loop(is, s, d, rest, f, ws, gk, g, name.clone());
        }
        // A list of a use's binders placed under the template's own
        // binders: where the group's binders start, the list is of an own
        // world.
        let own_world = |e: &Self, w: &W| match e.find(w) {
            W::Rigid(x) if e.own.iter().any(|o| o.world == x) => Some(W::Rigid(x)),
            _ => None,
        };
        let chain = gws.len() == 3;
        if chain && ws.len() == 3 && (0..3).any(|k| own_world(self, &ws[k]).is_some_and(|x| self.find(&gws[k]) == self.find(&gws[1]) && self.find(&gws[k]) != x)) {
            return self.use_loop(is, s, t, d, rest, f, ws, gk, g);
        }
        let n = self.loops;
        self.loops += 1;
        let (at, next) = (format!("i{n}"), format!("j{n}"));
        let scrut_ws: Vec<W> = if chain { vec![gws[0].clone(), W::Rigid(at.clone()), gws[2].clone()] } else { gws.clone() };
        let tws: Vec<W> = ws.iter().map(|_| self.fresh()).collect();
        // Where the list is of the template's own world and the group of
        // one before it, not where its binders start: the group's parts
        // placed there, weakened past the own binders.
        for k in 0..ws.len() {
            if own_world(self, &ws[k]).is_some() && (!chain || self.find(&gws[k]) != self.find(&gws[1])) {
                self.unify(&tws[k], &ws[k]);
            }
        }
        let built = Ty::Fam(f.to_string(), tws.clone());
        let saved = (self.params.clone(), self.groups.clone());
        // Within, the group is taken apart: its elements' parts in scope.
        self.groups.remove(gk);
        let (end, one, poly, mut arm_params, gis) = self.take_apart(&g, &gf, &scrut_ws, &next, n)?;
        let r = format!("§r{n}");
        arm_params.push(r.clone());
        let name = format!("§loop{n}");
        let hole = Term::App(name.clone(), if chain { vec![W::Rigid(next.clone())] } else { vec![] }, vec![Term::Var(r)]);
        self.depth += 1;
        let made = self.apply_hole(is, s, d, &built, hole);
        self.depth -= 1;
        let made = made?;
        let (hole_ws, body) = made;
        // What the rest of the group makes is of the worlds one element on.
        for (k, h) in hole_ws.iter().enumerate() {
            if chain && self.find(&tws[k]) == W::Rigid(at.clone()) {
                self.unify(h, &W::Rigid(next.clone()));
            } else {
                self.unify(h, &tws[k]);
            }
        }
        if tws.iter().any(|w| self.find(w) == W::Rigid(next.clone())) {
            self.params = saved.0;
            self.groups = saved.1;
            return Err("a part repeated whose worlds are an element's own: not yet".into());
        }
        let one_arm = (poly, arm_params, body);
        self.params = saved.0.clone();
        self.groups = saved.1.clone();
        // A list that binds, each element in the scope of those before it,
        // made of one the signature says binds nothing: its binders' worlds
        // do not chain.
        if ws.len() == 3 && !chain {
            return Err("a list by ellipsis that binds, made of one whose signature binds nothing: not yet".into());
        }
        // At the end, `rest`, at the worlds where the group's binders end;
        // made those of the loop, by the eliminator's word that they are one.
        let end_arm = if chain {
            let rws: Vec<W> = tws.iter().map(|w| if self.find(w) == W::Rigid(at.clone()) { gws[2].clone() } else { w.clone() }).collect();
            let r = self.elab(rest, &Ty::Fam(f.to_string(), rws))?;
            let q = format!("q{n}");
            (None, vec![q.clone()], Term::Cast { ty: Ty::Fam(f.to_string(), tws.clone()), end: gws[2].clone(), same: q, at: at.clone(), v: Box::new(r) })
        } else {
            (None, vec![], self.elab(rest, &built)?)
        };
        let arms = if gis.iter().position(|&i| i == end) < gis.iter().position(|&i| i == one) { vec![end_arm, one_arm] } else { vec![one_arm, end_arm] };
        // A loop placed under the template's own binder whose worlds are
        // from outside it (the group's binders the use's, from where it
        // starts): as a list by ellipsis passed whole there, not yet.
        for (k, w) in ws.iter().enumerate() {
            let to = if chain && self.find(&tws[k]) == W::Rigid(at.clone()) { gws[1].clone() } else { tws[k].clone() };
            if let (W::Rigid(a), W::Rigid(b)) = (self.find(w), self.find(&to))
                && a != b
                && self.own.iter().any(|o| o.world == a)
            {
                return Err(format!("`{}`, a list by ellipsis repeated under the template's own binder, its worlds from outside it: not yet", g.name));
            }
        }
        // The loop, from where the group starts, of the worlds wanted.
        for (k, w) in ws.iter().enumerate() {
            if chain && self.find(&tws[k]) == W::Rigid(at.clone()) {
                self.unify(w, &gws[1]);
            } else {
                self.unify(w, &tws[k]);
            }
        }
        let case = Term::Case { ty: Ty::Fam(gf.clone(), scrut_ws.clone()), built: built.clone(), scrut: "§g".into(), arms };
        Ok(Term::Loop { name, at: chain.then_some(at), scrut: Ty::Fam(gf, scrut_ws), built, start: chain.then(|| gws[1].clone()), group: Box::new(Term::Var(g.name)), body: Box::new(case) })
    }

    /// `(t ... . rest)`, `s`, as family `f` of worlds `ws`, each `t`
    /// binding the template's own binder `name` (`OwnLoop`), over group
    /// `g`, the `gk`th: the loop, pending till the form whose part it is
    /// is made (`apply_first`), which is told the list and the references
    /// to its binders; this part, that list, `§clN`. Its family's worlds:
    /// the repeated member's binder's first, where a repetition is
    /// (`at`); those the family's end says are that one, where the list
    /// ends; the rest the list's throughout.
    #[allow(clippy::too_many_arguments)]
    fn own_loop(&mut self, is: &[usize], s: Syn, d: Syn, rest: Syn, f: &str, ws: &[W], gk: usize, g: Scope, name: String) -> Result<Term, String> {
        let not_yet = |why: &str| Err(format!("a template's own binder, `{name}`, under an ellipsis, {why}: not yet"));
        let Ty::Fam(gf, gws) = g.ty.clone() else { return Err("a group not of a family".into()) };
        if gws.len() == 3 {
            return not_yet("over a list that binds");
        }
        if !rest.is_nil() {
            return not_yet("a part after the repetitions");
        }
        let fitting = is.iter().find_map(|&i| {
            let mut parts = Vec::new();
            (self.fits(&self.lib.entries[i].sig, s, &mut parts) && parts.last().is_some_and(|p| shown(*p, self.interner) == shown(d, self.interner))).then_some((i, parts))
        });
        let Some((one, parts)) = fitting else { return not_yet("the family's members not fitting") };
        let (params, result, _) = self.instance(one);
        let Ty::Fam(_, rws) = result else { return not_yet("not a family's member") };
        let bound = parts.iter().zip(&params).find_map(|(p, t)| match t {
            Ty::Sort(h, ws) if h == "binder" && p.sym().is_some_and(|n| self.interner.name(n) == name) => Some((*p, ws[0].clone())),
            _ => None,
        });
        let Some((binder, a)) = bound else { return not_yet("not a binder of the repeated member") };
        let cur: Vec<usize> = (0..rws.len()).filter(|&k| self.find(&rws[k]) == self.find(&a)).collect();
        let Some(&k) = cur.first() else { return not_yet("its world not one of the list's") };
        let ends: Vec<usize> = is.iter().copied().filter(|&i| self.lib.entries[i].said.params.is_empty()).collect();
        let [end_i] = ends[..] else { return not_yet("of a family of no one end") };
        let (_, end_ty, _) = self.instance(end_i);
        let Ty::Fam(_, ews) = end_ty else { return not_yet("not a family's member") };
        let es: Vec<usize> = (0..ews.len()).filter(|&j| !cur.contains(&j) && cur.iter().any(|&c| self.find(&ews[j]) == self.find(&ews[c]))).collect();
        let n = self.loops;
        self.loops += 1;
        let (at, end, next) = (format!("i{n}"), format!("e{n}"), format!("j{n}"));
        // Where the list ends, as the form has it, the world its `k`
        // is told.
        for &j in &es {
            if matches!(self.find(&ws[j]), W::Rigid(x) if x != end) {
                return not_yet("where its list ends a world known");
            }
            self.unify(&ws[j], &W::Rigid(end.clone()));
        }
        let start = ws[k].clone();
        for &j in &cur[1..] {
            self.unify(&ws[j], &start);
        }
        let tws: Vec<W> = (0..ws.len()).map(|j| if cur.contains(&j) { W::Rigid(at.clone()) } else { ws[j].clone() }).collect();
        let built = Ty::Fam(f.to_string(), tws.clone());
        let scrut = Ty::Fam(gf.clone(), gws.clone());
        let saved = (self.params.clone(), self.groups.clone());
        self.groups.remove(gk);
        let (g_end, g_one, poly, mut arm_params, gis) = self.take_apart(&g, &gf, &gws, &next, n)?;
        if poly.is_some() {
            return not_yet("over a list whose member has a world of its own");
        }
        arm_params.push(format!("§r{n}"));
        self.loops_at.push(LoopAt { n, name: name.clone(), at: at.clone(), end: end.clone(), start: start.clone(), depth: self.depth + 1, in_arm: true, own: None });
        self.depth += 1;
        let made = self.apply_hole(is, s, d, &built, Term::Var(format!("§cl{n}")));
        self.depth -= 1;
        let (hole_ws, arm) = made?;
        let l = self.loops_at.last_mut().expect("pushed");
        l.in_arm = false;
        let Some(oi) = l.own else { return not_yet("its binder not made") };
        let o = self.own[oi].clone();
        for (j, h) in hole_ws.iter().enumerate() {
            let to = if cur.contains(&j) { W::Rigid(o.world.clone()) } else { tws[j].clone() };
            self.unify(h, &to);
        }
        // The list's end, where the last repetition's binder is.
        let ews: Vec<W> = tws.iter().map(|w| if matches!(self.find(w), W::Rigid(x) if x == at || x == end) { W::Rigid(at.clone()) } else { w.clone() }).collect();
        let end_term = self.elab(rest, &Ty::Fam(f.to_string(), ews))?;
        self.params = saved.0;
        self.groups = saved.1;
        // The references to the binders, a list of code (`§app`'s operands'
        // family), placed as the group of `name` where the list ends.
        let refs = self.lib.forms.get("§app").and_then(|is| is.first()).and_then(|&i| {
            let said = &self.lib.entries[i].said;
            match said.params.last().map(|(_, t)| ty(t, &said.families)) {
                Some(Ty::Fam(r, _)) => Some(r),
                _ => None,
            }
        });
        let Some(refs) = refs else { return not_yet("no list of code known") };
        let Some(rms) = self.lib.members.get(&refs).cloned() else { return not_yet("no list of code known") };
        let rec = |i: usize| self.lib.entries[i].said.params.is_empty();
        let (Some(&(_, r_end)), Some(&(_, r_one))) = (rms.iter().find(|(_, i)| rec(*i)), rms.iter().find(|(_, i)| !rec(*i))) else { return not_yet("no list of code known") };
        let refs_end_first = rms.iter().position(|(_, i)| *i == r_end) < rms.iter().position(|(_, i)| *i == r_one);
        let end_first = gis.iter().position(|&i| i == g_end) < gis.iter().position(|&i| i == g_one);
        self.groups.push(Scope { name: format!("§refs{n}"), ty: Ty::Fam(refs.clone(), vec![W::Rigid(end.clone())]), elem: binder, vars: vec![name] });
        self.pending.push(Term::OwnLoop(Box::new(OwnLoop {
            n, at, end, start, scrut, built, answer: Ty::Datum, group: Term::Var(g.name.clone()),
            end_first, params: arm_params, end_term, arm, var: o.var, world: o.world,
            refs_end: self.lib.ctor(r_end), refs_one: self.lib.ctor(r_one), refs, refs_end_first, form: Term::Var(String::new()),
        })));
        Ok(Term::Var(format!("§cl{n}")))
    }

    /// `(t ... . rest)`, `s`, as family `f` of worlds `ws`, over group `g`,
    /// the `gk`th, of a use's binders, the list placed under the
    /// template's own binders ([`UseLoop`], which says how): pending till
    /// the form whose part it is is made (`apply_first`), which is told the
    /// list, this part, `§clN`. Its family's worlds: the repeated member's
    /// binder's first, where the list starts, an own world; those the
    /// family's end says are that one, where the list ends; the rest the
    /// list's throughout.
    #[allow(clippy::too_many_arguments)]
    fn use_loop(&mut self, is: &[usize], s: Syn, t: Syn, d: Syn, rest: Syn, f: &str, ws: &[W], gk: usize, g: Scope) -> Result<Term, String> {
        let not_yet = |why: &str| Err(format!("`{}`, a list by ellipsis repeated under the template's own binder, {why}: not yet", g.name));
        let Ty::Fam(gf, gws) = g.ty.clone() else { return Err("a group not of a family".into()) };
        let fitting = is.iter().find_map(|&i| {
            let mut parts = Vec::new();
            (self.fits(&self.lib.entries[i].sig, s, &mut parts) && parts.last().is_some_and(|p| shown(*p, self.interner) == shown(d, self.interner))).then_some((i, parts))
        });
        let Some((one, parts)) = fitting else { return not_yet("the family's members not fitting") };
        let (params, result, _) = self.instance(one);
        let Ty::Fam(_, rws) = result else { return not_yet("not a family's member") };
        let bound = parts.iter().zip(&params).find_map(|(p, t)| match t {
            Ty::Sort(h, ws) if h == "binder" && p.sym().is_some_and(|n| g.vars.iter().any(|v| v == self.interner.name(n))) => Some(ws[0].clone()),
            _ => None,
        });
        let Some(a) = bound else { return not_yet("its binder not the group's") };
        let cur: Vec<usize> = (0..rws.len()).filter(|&k| self.find(&rws[k]) == self.find(&a)).collect();
        let Some(&k) = cur.first() else { return not_yet("its binder's world not one of the list's") };
        let ends: Vec<usize> = is.iter().copied().filter(|&i| self.lib.entries[i].said.params.is_empty()).collect();
        let [end_i] = ends[..] else { return not_yet("of a family of no one end") };
        let (_, end_ty, _) = self.instance(end_i);
        let Ty::Fam(_, ews) = end_ty else { return not_yet("not a family's member") };
        let es: Vec<usize> = (0..ews.len()).filter(|&j| !cur.contains(&j) && cur.iter().any(|&c| self.find(&ews[j]) == self.find(&ews[c]))).collect();
        let start = ws[k].clone();
        if !matches!(self.find(&start), W::Rigid(x) if self.own.iter().any(|o| o.world == x)) {
            return not_yet("where it starts not the template's own world");
        }
        let n = self.loops;
        self.loops += 1;
        let (end, next) = (format!("e{n}"), format!("j{n}"));
        for &j in &es {
            if matches!(self.find(&ws[j]), W::Rigid(x) if x != end) {
                return not_yet("where it ends a world known");
            }
            self.unify(&ws[j], &W::Rigid(end.clone()));
        }
        for &j in &cur[1..] {
            self.unify(&ws[j], &start);
        }
        let built = Ty::Fam(f.to_string(), ws.to_vec());
        let saved = (self.params.clone(), self.groups.clone(), self.lifted.clone());
        self.groups.remove(gk);
        let (g_end, g_one, poly, mut arm_params, gis) = self.take_apart(&g, &gf, &gws, &next, n)?;
        let (_, _, one_ps) = self.arm_types(g_one, &gws, &next);
        let Some(rest_ty) = one_ps.last().cloned() else { return not_yet("of a member of no rest") };
        let r = format!("§r{n}");
        arm_params.push(r.clone());
        // The first element, where the list starts, before the rest; its
        // binder placed past the own binders.
        let first_ws: Vec<W> = (0..ws.len()).map(|j| if es.contains(&j) { gws[2].clone() } else { ws[j].clone() }).collect();
        self.depth += 1;
        let made = self.apply_hole(is, s, d, &Ty::Fam(f.to_string(), first_ws), Term::Var(format!("§rest{n}")));
        self.depth -= 1;
        let (hole_ws, first) = made?;
        // The rest, an ordinary loop over the group's rest, from the world
        // after the first binder.
        self.params = saved.0.clone();
        self.lifted = saved.2.clone();
        self.groups = saved.1.clone();
        self.groups[gk] = Scope { name: r, ty: rest_ty, elem: g.elem, vars: g.vars.clone() };
        let rest_term = self.ellipsis(is, s, t, d, rest, f, &hole_ws);
        (self.params, self.groups, self.lifted) = saved;
        let rest_term = rest_term?;
        // No element: where the list ends, where it starts.
        let ews: Vec<W> = (0..ws.len()).map(|j| if es.contains(&j) { start.clone() } else { ws[j].clone() }).collect();
        let end_term = self.elab(rest, &Ty::Fam(f.to_string(), ews))?;
        let cast = Term::App("m-code-cast".into(), vec![gws[2].clone(), gws[1].clone()], vec![Term::Var(format!("q{n}")), Term::Var("§c".into())]);
        let lift_empty = self.weakened(cast, &gws[1], &start);
        let end_first = gis.iter().position(|&i| i == g_end) < gis.iter().position(|&i| i == g_one);
        self.loops_at.push(LoopAt { n, name: String::new(), at: String::new(), end: end.clone(), start: gws[2].clone(), depth: self.depth, in_arm: false, own: None });
        self.pending.push(Term::UseLoop(Box::new(UseLoop {
            n, end, start, from: gws[2].clone(), scrut: Ty::Fam(gf, gws), built, answer: Ty::Datum, group: Term::Var(g.name.clone()),
            end_first, poly, params: arm_params, end_term, lift_empty, first, rest: rest_term, form: Term::Var(String::new()),
        })));
        Ok(Term::Var(format!("§cl{n}")))
    }

    /// Group `g`, of family `gf`, its value of worlds `scrut_ws`, taken
    /// apart in a loop's arms (the `n`th loop), the repeated member's own
    /// world, if any, named `next`: its end member and its repeated one,
    /// that one's own world and parameters (the pattern variables of the
    /// group's elements put in scope, each the part it is), and the
    /// group's members.
    fn take_apart(&mut self, g: &Scope, gf: &str, scrut_ws: &[W], next: &str, n: usize) -> Result<(usize, usize, Option<String>, Vec<String>, Vec<usize>), String> {
        // The group's members: one of no part, its end, and one with the
        // rest of the group last.
        let Some(gms) = self.lib.members.get(gf).cloned() else { return Err(format!("a family the kernel has not, `{gf}`: not yet")) };
        let gis: Vec<usize> = gms.into_iter().map(|(_, i)| i).collect();
        let recursive = |e: &Elab, i: usize| e.lib.entries[i].said.params.last().is_some_and(|(_, t)| matches!(ty(t, &e.lib.entries[i].said.families), Ty::Fam(h, _) if h == gf));
        let (ends, ones): (Vec<usize>, Vec<usize>) = gis.iter().partition(|&&i| !recursive(self, i));
        let ([end], [one]) = (&ends[..], &ones[..]) else { return Err(format!("a list by ellipsis of a family of {} members: not yet", gis.len())) };
        let (end, one) = (*end, *one);
        if !self.lib.entries[end].said.params.is_empty() {
            return Err("a list by ellipsis whose end has parts: not yet".into());
        }
        // The element's arm: its own world, its parameters, each pattern
        // variable of the element's pattern the part it is.
        let (poly, sames, params) = self.arm_types(one, scrut_ws, next);
        if params.is_empty() {
            return Err("a list by ellipsis whose member has two worlds of its own: not yet".into());
        }
        let mut sig = self.lib.entries[one].sig.clone();
        while let STy::Import(x, _) | STy::Export(x, _) = &sig {
            sig = (**x).clone();
        }
        let STy::Pair(car, _) = &sig else { return Err("a list by ellipsis whose member is not a pair: not yet".into()) };
        let mut parts = Vec::new();
        if !self.fits(car, g.elem, &mut parts) || parts.len() + 1 != params.len() {
            return Err(format!("`{}`, a list by ellipsis's elements, the family's member does not fit: not yet", shown(g.elem, self.interner)));
        }
        let mut arm_params: Vec<String> = (0..sames.len()).map(|k| format!("q{n}_{k}")).collect();
        for (p, pt) in parts.iter().zip(&params) {
            if let Some(v) = p.sym() {
                let v = self.interner.name(v).to_string();
                arm_params.push(user_var(&v));
                self.params.insert(v, pt.clone());
            } else if let (Some((x, dd)), Ty::Fam(..)) = (p.split(), pt)
                && let Some((dots, tail)) = dd.split()
                && dots.sym().is_some_and(|d| self.interner.name(d) == "...")
                && tail.is_nil()
            {
                let name = format!("§e{n}_{}", arm_params.len());
                let mut vars = Vec::new();
                syms_in(x, &mut |v| {
                    let v = self.interner.name(v).to_string();
                    if g.vars.contains(&v) {
                        vars.push(v);
                    }
                });
                arm_params.push(name.clone());
                self.groups.push(Scope { name, ty: pt.clone(), elem: x, vars });
            } else {
                return Err(format!("`{}`, a part of a list by ellipsis's elements: not yet", shown(*p, self.interner)));
            }
        }
        Ok((end, one, poly, arm_params, gis))
    }

    /// The arm of member `i` of a family whose value is of worlds `ws`, as
    /// the library's eliminator writes it (`worlds::family_tools`): its own
    /// world, named `own`, if it has one; the worlds it is told are one;
    /// and its parts' types.
    fn arm_types(&self, i: usize, ws: &[W], own: &str) -> (Option<String>, Vec<(W, W)>, Vec<Ty>) {
        let said = &self.lib.entries[i].said;
        let Tree::List(r) = worlds::tree(&said.result) else { return (None, vec![], vec![]) };
        let mut sigma: Vec<(String, W)> = Vec::new();
        let mut sames = Vec::new();
        for (k, w) in r[1..].iter().enumerate() {
            let Tree::Word(w) = w else { continue };
            match sigma.iter().find(|(x, _)| x == w) {
                Some((_, to)) => sames.push((ws[k].clone(), to.clone())),
                None => sigma.push((w.clone(), ws[k].clone())),
            }
        }
        let mut poly = None;
        for w in &said.worlds {
            if !sigma.iter().any(|(x, _)| x == w) {
                // One world of its own, at most, as yet.
                if poly.is_some() {
                    return (None, vec![], vec![]);
                }
                poly = Some(own.to_string());
                sigma.push((w.clone(), W::Rigid(own.to_string())));
            }
        }
        let map = |ws: Vec<W>| ws.into_iter().map(|w| match w {
            W::Rigid(n) => sigma.iter().find(|(x, _)| *x == n).map(|(_, to)| to.clone()).unwrap_or(W::Rigid(n)),
            v => v,
        }).collect();
        let params = said.params.iter().map(|(_, t)| match ty(t, &said.families) {
            Ty::Sort(h, ws) => Ty::Sort(h, map(ws)),
            Ty::Fam(f, ws) => Ty::Fam(f, map(ws)),
            t => t,
        }).collect();
        (poly, sames, params)
    }

    /// [`Elab::apply_first`], the part `d` the rest's, `hole`: the term,
    /// and the worlds of what the rest makes.
    fn apply_hole(&mut self, is: &[usize], s: Syn, d: Syn, want: &Ty, hole: Term) -> Result<(Vec<W>, Term), String> {
        let mut hole = Some(hole);
        for &i in is {
            let mut parts = Vec::new();
            // The rest, `(... . rest)`, the member's last part, its family's.
            if !self.fits(&self.lib.entries[i].sig, s, &mut parts) || parts.last().is_none_or(|p| shown(*p, self.interner) != shown(d, self.interner)) {
                continue;
            }
            let (params, result, fresh) = self.instance(i);
            if let (Ty::Fam(_, a), Ty::Fam(_, b)) = (&result, want) {
                self.unify_all(a, b);
            }
            let Some(Ty::Fam(_, hole_ws)) = params.last().cloned() else { continue };
            let mut args = Vec::new();
            let k = parts.len() - 1;
            self.labels_written(&self.lib.entries[i].sig, &parts[..k])?;
            let many = many_parts(&self.lib.entries[i].sig);
            for (j, (p, t)) in parts.into_iter().take(k).zip(&params).enumerate() {
                args.push(self.elab_part(p, t, many.get(j).copied().unwrap_or(false))?);
            }
            args.push(hole.take().expect("once"));
            return Ok((hole_ws, Term::App(self.lib.ctor(i), fresh, args)));
        }
        Err(format!("a part repeated the family's members do not fit: `{}`", shown(s, self.interner)))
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
            // A family's member whose last part is the rest of the family
            // (`(x . rest)`): the worlds the rest's constructors say first,
            // which say those the member's parts are in (a `letrec`'s
            // bindings, the inner one), before a part is placed by a world
            // not known yet.
            if let (Some(Ty::Fam(f, _)), Ty::Fam(g, _)) = (params.last(), want)
                && f == g
                && let Some(&last) = parts.last()
            {
                self.tail_worlds(last, &params[params.len() - 1]);
            }
            let mut args = Vec::new();
            self.labels_written(&self.lib.entries[i].sig, &parts)?;
            let many = many_parts(&self.lib.entries[i].sig);
            let pending = self.pending.len();
            for (j, (p, t)) in parts.into_iter().zip(&params).enumerate() {
                args.push(self.elab_part(p, t, many.get(j).copied().unwrap_or(false))?);
            }
            let term = Term::App(self.lib.ctor(i), fresh, args);
            return self.own_loops_made(term, &result, pending);
        }
        Err(format!("{what} the kernel's signatures do not fit: `{}`", shown(s, self.interner)))
    }

    /// Form `term`, of type `result`, a part of it a list an own binder's
    /// loop makes (`own_loop`), those after `pending`: made, each loop told
    /// to make it, the first outermost; or, `result` a family's, left for
    /// the form around it.
    fn own_loops_made(&mut self, term: Term, result: &Ty, pending: usize) -> Result<Term, String> {
        let Ty::Sort(_, rws) = result else { return Ok(term) };
        if self.pending.len() == pending {
            return Ok(term);
        }
        let ns: Vec<(String, String)> = self.pending[pending..].iter().map(|t| match t {
            Term::OwnLoop(o) => (o.at.clone(), o.end.clone()),
            Term::UseLoop(u) => (u.end.clone(), u.end.clone()),
            _ => (String::new(), String::new()),
        }).collect();
        if rws.iter().any(|w| matches!(self.find(w), W::Rigid(x) if ns.iter().any(|(a, e)| *a == x || *e == x))) {
            return Err("a form whose type is of where its own binders' list ends: not yet".into());
        }
        let mut term = term;
        let loops: Vec<Term> = self.pending.drain(pending..).collect();
        for l in loops.into_iter().rev() {
            term = match l {
                Term::OwnLoop(mut o) => {
                    let n = o.n;
                    self.groups.retain(|g| g.name != format!("§refs{n}"));
                    self.loops_at.retain(|l| l.n != n);
                    o.form = term;
                    o.answer = result.clone();
                    Term::OwnLoop(o)
                }
                Term::UseLoop(mut u) => {
                    let n = u.n;
                    self.loops_at.retain(|l| l.n != n);
                    u.form = term;
                    u.answer = result.clone();
                    Term::UseLoop(u)
                }
                _ => term,
            };
        }
        Ok(term)
    }

    /// The worlds of family part `s`, where a `want` is wanted, as the
    /// constructors that fit it say, and those of its family parts: the
    /// equalities any elaboration of it has, made before it is elaborated
    /// (`apply_first`). No part elaborated, and nothing of a repetition's,
    /// whose worlds are its loop's.
    fn tail_worlds(&mut self, s: Syn, want: &Ty) {
        let Ty::Fam(f, _) = want else { return };
        let Some(ms) = self.lib.members.get(f).cloned() else { return };
        if let Some((_, d)) = s.split()
            && let Some((dots, _)) = d.split()
            && dots.sym().is_some_and(|n| self.interner.name(n) == "...")
        {
            return;
        }
        for (_, i) in ms {
            let mut parts = Vec::new();
            if !self.fits(&self.lib.entries[i].sig, s, &mut parts) {
                continue;
            }
            let (params, result, _) = self.instance(i);
            if let (Ty::Fam(_, a), Ty::Fam(_, b)) = (&result, want) {
                self.unify_all(a, b);
            }
            for (p, t) in parts.into_iter().zip(&params) {
                if matches!(t, Ty::Fam(..)) {
                    self.tail_worlds(p, t);
                }
            }
            return;
        }
    }

    /// Parts `parts` of a form of signature `t`: each its signature says is
    /// a tag or label a keyword, or a pattern variable, as Herman's aligner
    /// has it, the transcriber renaming the template's names and no
    /// keyword.
    fn labels_written(&self, t: &STy, parts: &[Syn]) -> Result<(), String> {
        let labels = label_parts(t);
        // What follows a `define-generative`'s two labels.
        if labels.iter().filter(|l| **l).count() == 2
            && let Some(rest) = parts.last().and_then(|p| p.list())
            && rest.iter().any(|s| matches!(s.shape(), Shape::Keyword(k) if self.interner.name(k) == "invariant"))
        {
            return Err("refused: a template's `define-generative` has no `#:invariant` yet".into());
        }
        for (p, label) in parts.iter().zip(labels) {
            if !label {
                continue;
            }
            match p.shape() {
                Shape::Keyword(_) => {}
                Shape::Symbol(n) if self.given(n) => {}
                Shape::Symbol(n) => return Err(format!("refused: a tag or label in a template is a keyword: `#:{0}`, not `{0}`", self.interner.name(n))),
                _ => return Err(format!("refused: `{}` is not a tag or label", shown(*p, self.interner))),
            }
        }
        Ok(())
    }

    /// Description `s` the template writes: each `moduleof`'s labels in it
    /// keywords, or pattern variables, as Herman's aligner has it
    /// (`typed-macros.md`, "a `moduleof`'s label and binder written apart").
    fn moduleof_labels(&self, s: Syn) -> Result<(), String> {
        let Some(items) = s.list() else { return Ok(()) };
        if items.first().and_then(|h| h.sym()).is_some_and(|h| self.interner.name(h) == "moduleof") {
            for m in &items[1..] {
                let parts = m.list().unwrap_or_default();
                if parts.len() < 2 {
                    continue;
                }
                let binds = parts[0].sym().is_some_and(|h| matches!(self.interner.name(h), "abs" | "desc"));
                let keyword = matches!(parts[1].shape(), Shape::Keyword(_));
                let given = parts[1].sym().is_some_and(|n| self.given(n));
                if !keyword && !given {
                    return Err(match (binds, parts[1].sym()) {
                        (_, None) => "refused: a list of names in a template's `moduleof`: not yet".into(),
                        (true, Some(_)) => "refused: a template's `abs` or `desc` writes its label as a keyword, its binder after it: `(abs #:t t type)`".into(),
                        (false, Some(_)) => "refused: a template's `val` writes its label as a keyword: `(val #:x type)`".into(),
                    });
                }
            }
        }
        for x in items {
            self.moduleof_labels(x)?;
        }
        Ok(())
    }

    /// Whether `n` is a pattern variable's name, of the clause's or a
    /// group's.
    fn given(&self, n: fixpt_read::Sym) -> bool {
        let n = self.interner.name(n);
        self.params.contains_key(n) || self.groups.iter().any(|g| g.vars.iter().any(|v| v == n))
    }

    /// A constructor's part `p`, where a `t` is wanted, inside a `many`
    /// part if `many`.
    fn elab_part(&mut self, p: Syn, t: &Ty, many: bool) -> Result<Term, String> {
        self.in_many += usize::from(many);
        let r = self.elab(p, t);
        self.in_many -= usize::from(many);
        r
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
            STy::Literal(w) | STy::Mark(w, _) => s.sym() == Some(*w),
            // A binder is a name: `(x T)` is no untyped parameter; so is an
            // identifier.
            STy::Bvar | STy::Dvar | STy::Id if s.sym().is_none() => false,
            // A label is no word the kernel's forms read by name.
            STy::Label if s.sym().is_some_and(|n| self.lib.literals.iter().any(|l| l == self.interner.name(n))) => false,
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

    /// World `w` as proposed, onto `open` if left open.
    fn world_open(&self, w: &W, open: &mut Vec<String>) -> String {
        let n = self.type_world(w);
        if n.starts_with('v') && !open.contains(&n) {
            open.push(n.clone());
        }
        n
    }

    /// [`Elab::lib_ty`], its worlds left open onto `open`.
    fn lib_ty_open(&self, t: &Ty, open: &mut Vec<String>) -> String {
        if let Ty::Sort(_, ws) | Ty::Fam(_, ws) = t {
            for w in ws {
                self.world_open(w, open);
            }
        }
        self.lib_ty(t)
    }

    /// Each world left open where `t` moves a description (outermost
    /// first), proposed: the world on the move's other side. After all
    /// else is proposed, a description proposes only what nothing else has.
    fn settle(&mut self, t: &Term) {
        match t {
            Term::Var(_) | Term::Quote(_) => {}
            Term::Moved(have, want, inner) => {
                if matches!(self.find(have), W::Var(_)) || matches!(self.find(want), W::Var(_)) {
                    self.unify(have, want);
                }
                self.settle(inner);
            }
            Term::Fresh(_, _, _, inner) | Term::Cast { v: inner, .. } => self.settle(inner),
            Term::Loop { group, body, .. } => {
                self.settle(body);
                self.settle(group);
            }
            Term::Case { arms, .. } => arms.iter().for_each(|(_, _, b)| self.settle(b)),
            Term::App(_, _, args) => args.iter().for_each(|a| self.settle(a)),
            Term::OwnLoop(o) => {
                for t in [&o.form, &o.group, &o.end_term, &o.arm] {
                    self.settle(t);
                }
            }
            Term::UseLoop(u) => {
                for t in [&u.form, &u.group, &u.end_term, &u.lift_empty, &u.first, &u.rest] {
                    self.settle(t);
                }
            }
        }
    }

    /// [`OwnLoop`] `o` written (`render`).
    fn render_own_loop(&self, o: &OwnLoop, open: &mut Vec<String>) -> String {
        let (n, eff, at, en) = (o.n, &self.eff, &o.at, &o.end);
        let rf = (self.lib.fam)(&o.refs);
        let (r0, r1) = (&o.refs_end, &o.refs_one);
        let s = self.world_open(&o.start, open);
        let answer = self.lib_ty_open(&o.answer, open);
        let scrut = self.lib_ty_open(&o.scrut, open);
        let built = self.lib_ty_open(&o.built, open);
        let (pa, pf) = (format!("pa{n}"), format!("pf{n}"));
        let push_end = format!("(lambda () ((proj {r1} {pf}) ((proj m-ref {pa} {pf}) ((proj m-own-binder {pa} {pf}) §t)) ((proj {r0} {pf}))))");
        let push_one = format!("(lambda (§c §rest) ((proj {r1} {pf}) ((proj m-weaken {pa} {pf}) §t §c) ((proj §push{n} {pa} {pf}) §t §rest)))");
        let push_arms = if o.refs_end_first { format!("{push_end} {push_one}") } else { format!("{push_one} {push_end}") };
        let push = format!("(§push{n} (poly (({pa} type) ({pf} type)) (subr {eff} ((m-own {pa} {pf}) ({rf} {pa})) ({rf} {pf}))) (plambda (({pa} type) ({pf} type)) (lambda (§t §rs) ((proj {rf}-case {pa} ({rf} {pf}) {eff}) §rs {push_arms}))))");
        let lift = |w: &str| format!("(subr {eff} ((m-code {s})) (m-code {w}))");
        let k_ty = format!("(poly (({en} type)) (subr {eff} ({built} ({rf} {en}) {}) {answer}))", lift(en));
        let go_ty = format!("(poly (({at} type)) (subr {eff} ({scrut} {} ({rf} {at}) {k_ty}) {answer}))", lift(at));
        let Ty::Fam(gf, gws) = &o.scrut else { return String::new() };
        let gws: Vec<String> = gws.iter().map(|w| self.type_world(w)).collect();
        let (v, fk) = (&o.var, &o.world);
        let end_arm = format!("(lambda () ((proj §k{n} {at}) {} §refs{n} §lift{n}))", self.render(&o.end_term, open));
        let then = format!("(plambda (({en} type)) (lambda (§cl{n} §refs{n} §lifte{n}) ((proj §k{n} {en}) {} §refs{n} §lifte{n})))", self.render(&o.arm, open));
        let next = format!("((proj §go{n} {fk}) §r{n} (lambda (§c) ((proj m-weaken {at} {fk}) {v} (§lift{n} §c))) ((proj §push{n} {at} {fk}) {v} §refs{n}) {then})");
        let one_arm = format!("(lambda ({}) ((proj m-fresh {at} {answer}) (plambda (({fk} type)) (lambda (({v} (m-own {at} {fk}))) {next}))))", o.params.join(" "));
        let arms = if o.end_first { format!("{end_arm} {one_arm}") } else { format!("{one_arm} {end_arm}") };
        let case = format!("((proj {}-case {} {answer} {eff}) §g {arms})", (self.lib.fam)(gf), gws.join(" "));
        let go = format!("(§go{n} {go_ty} (plambda (({at} type)) (lambda (§g §lift{n} §refs{n} §k{n}) {case})))");
        let form = self.render(&o.form, open);
        let group = self.render(&o.group, open);
        format!("(letrec ({push} {go}) ((proj §go{n} {s}) {group} (lambda (§c) §c) ((proj {r0} {s})) (plambda (({en} type)) (lambda (§cl{n} §refs{n} §lifte{n}) {form}))))")
    }

    /// [`UseLoop`] `u` written (`render`).
    fn render_use_loop(&self, u: &UseLoop, open: &mut Vec<String>) -> String {
        let (n, eff, en) = (u.n, &self.eff, &u.end);
        let answer = self.lib_ty_open(&u.answer, open);
        let built = self.lib_ty_open(&u.built, open);
        let from = self.world_open(&u.from, open);
        let start = self.world_open(&u.start, open);
        let k_ty = format!("(poly (({en} type)) (subr {eff} ({built} (subr {eff} ((m-code {from})) (m-code {en}))) {answer}))");
        let Ty::Fam(gf, gws) = &u.scrut else { return String::new() };
        let gws: Vec<String> = gws.iter().map(|w| self.type_world(w)).collect();
        let end_arm = format!("(lambda (q{n}) ((proj §k{n} {start}) {} (lambda (§c) {})))", self.render(&u.end_term, open), self.render(&u.lift_empty, open));
        let rest = self.render(&u.rest, open);
        let first = self.render(&u.first, open);
        let one = format!("(lambda ({}) ((proj §k{n} {from}) (let ((§rest{n} {rest})) {first}) (lambda (§c) §c)))", u.params.join(" "));
        let one = match &u.poly {
            Some(p) => format!("(plambda (({p} type)) {one})"),
            None => one,
        };
        let arms = if u.end_first { format!("{end_arm} {one}") } else { format!("{one} {end_arm}") };
        let group = self.render(&u.group, open);
        let case = format!("((proj {}-case {} {answer} {eff}) {group} {arms})", (self.lib.fam)(gf), gws.join(" "));
        let form = self.render(&u.form, open);
        format!("((lambda ((§k{n} {k_ty})) {case}) (plambda (({en} type)) (lambda (§cl{n} §lifte{n}) {form})))")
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
            Term::Loop { name, at, scrut, built, start, group, body } => {
                let sig = format!("(subr {} ({}) {})", self.eff, self.lib_ty_open(scrut, open), self.lib_ty_open(built, open));
                let body = self.render(body, open);
                let group = self.render(group, open);
                match (at, start) {
                    (Some(at), Some(start)) => {
                        let start = self.type_world(start);
                        format!("(letrec (({name} (poly (({at} type)) {sig}) (plambda (({at} type)) (lambda (§g) {body})))) ((proj {name} {start}) {group}))")
                    }
                    _ => format!("(letrec (({name} {sig} (lambda (§g) {body}))) ({name} {group}))"),
                }
            }
            Term::Case { ty, built, scrut, arms } => {
                let Ty::Fam(f, ws) = ty else { return String::new() };
                let ws: Vec<String> = ws.iter().map(|w| self.type_world(w)).collect();
                let built = self.lib_ty_open(built, open);
                let arms: Vec<String> = arms.iter().map(|(poly, ps, b)| {
                    let b = self.render(b, open);
                    let l = format!("(lambda ({}) {b})", ps.join(" "));
                    match poly {
                        Some(p) => format!("(plambda (({p} type)) {l})"),
                        None => l,
                    }
                }).collect();
                format!("((proj {}-case {} {built} {}) {scrut} {})", (self.lib.fam)(f), ws.join(" "), self.eff, arms.join(" "))
            }
            Term::Cast { ty, end, same, at, v } => {
                let Ty::Fam(f, to) = ty else { return String::new() };
                let v = self.render(v, open);
                let to: Vec<String> = to.iter().map(|w| self.world_open(w, open)).collect();
                let end = self.world_open(end, open);
                let from: Vec<String> = to.iter().map(|w| if w == at { end.clone() } else { w.clone() }).collect();
                let sames: Vec<String> = to.iter().map(|w| if w == at { same.clone() } else { format!("((proj m-refl {w}))") }).collect();
                format!("((proj {}-cast {} {}) {} {v})", (self.lib.fam)(f), from.join(" "), to.join(" "), sames.join(" "))
            }
            Term::OwnLoop(o) => self.render_own_loop(o, open),
            Term::UseLoop(u) => self.render_use_loop(u, open),
            Term::Moved(have, want, t) => {
                let (h, w) = (self.type_world(have), self.type_world(want));
                if h == w {
                    return self.render(t, open);
                }
                let (h, w) = (self.world_open(have, open), self.world_open(want, open));
                format!("((proj m-desc-moved {h} {w}) {})", self.render(t, open))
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
///
/// A pattern variable placed more often than its signature lets it be
/// (`Said::affine`) is refused, `refused: ` and why, as Herman's count
/// refuses it (problem 4): placed twice or under more ellipses than its
/// pattern has it, before the template is elaborated; inside a `many` part
/// of a constructor, as it is.
#[allow(clippy::too_many_arguments)]
pub(crate) fn clause(lib: &Lib, is_macro: &dyn Fn(&str) -> bool, said: &Said, groups: &[worlds::Group], name: &str, template: Syn, interner: &Interner, outside: &[String]) -> Result<String, String> {
    placed_once(template, 0, &said.affine, &mut Vec::new(), interner)?;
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
    let mut own_dnames: Vec<String> = Vec::new();
    let mut loop_names = Vec::new();
    let (e, term, order, result) = loop {
        let finding = own_names.is_empty();
        let mut e = Elab { lib, is_macro, params: HashMap::default(), vars: Vec::new(), interner, own_names: own_names.clone(), own: Vec::new(), own_dnames: own_dnames.clone(), lifted: HashMap::default(), rib_of: HashMap::default(), affine: said.affine.iter().map(|(n, _)| n.clone()).collect(), in_many: 0, finding, result_lib: String::new(), not_yet: None, groups: Vec::new(), loops: 0, eff: String::new(), depth: 0, in_sum: false, label: None, name: name.to_string(), outside: outside.to_vec(), witnesses: Vec::new(), defined: 0, loop_names: loop_names.clone(), loops_at: Vec::new(), pending: Vec::new(), weakens: Vec::new(), quoted: Vec::new() };
        let mut order = Vec::new();
        for (n, t) in &said.params {
            let mut t = ty(t, &said.families);
            // Where it starts the template says; the world after it is its own
            // (decision A: a use's binder makes a world related to no other).
            if said.loose.contains(n) {
                match &mut t {
                    Ty::Sort(_, ws) => ws[0] = e.fresh(),
                    Ty::Fam(_, ws) if ws.len() == 3 => ws[1] = e.fresh(),
                    _ => {}
                }
            }
            order.push((n.clone(), t.clone()));
            match groups.iter().zip(&said.groups).find(|(_, (g, _))| g == n) {
                Some((g, _)) => {
                    let vars = g.vars.iter().map(|v| interner.name(*v).to_string()).collect();
                    e.groups.push(Scope { name: n.clone(), ty: t, elem: g.elem, vars });
                }
                None => {
                    e.params.insert(n.clone(), t);
                }
            }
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
            own_dnames = e.own_dnames;
            loop_names = e.loop_names;
            continue;
        }
        // An own binder the first pass did not reach (it stops where it
        // fails): found now, so elaborated again, until none is new, so
        // that no name of one is read as free before it.
        let (before, dbefore) = (own_names.len(), own_dnames.len());
        for o in &e.own {
            if !finding && !own_names.contains(&o.name) {
                own_names.push(o.name.clone());
            }
            if !finding && o.sort != "binder" && !own_dnames.contains(&o.name) {
                own_dnames.push(o.name.clone());
            }
        }
        // And one bound under an ellipsis, which the loop around it is to
        // make (`own_loop`).
        let grown = e.loop_names.len() > loop_names.len();
        if grown {
            loop_names = e.loop_names.clone();
            for n in &loop_names {
                if !own_names.contains(n) {
                    own_names.push(n.clone());
                }
            }
        }
        if own_names.len() > before || own_dnames.len() > dbefore || grown {
            continue;
        }
        let term = term?;
        if let Some(why) = e.not_yet {
            return Err(why);
        }
        if !e.pending.is_empty() {
            return Err("a list of a template's own binders, by ellipsis, in no form: not yet".into());
        }
        break (e, term, order, result);
    };
    // Each own binder made around its scope, the first outermost.
    let mut term = term;
    for o in e.own.iter().rev().filter(|o| !o.looped) {
        term = Term::Fresh(o.var.clone(), o.from.clone(), o.world.clone(), Box::new(term));
    }
    let mut e = e;
    e.settle(&term);
    e.result_lib = e.lib_ty(&result);
    // A clause with loops reads them, and may not end, as the checker
    // sees it (each a recursion through an eliminator).
    e.eff = if e.own.is_empty() { "(maxeff (read @globals) spin)".into() } else { "(maxeff (read @globals) gensym spin)".into() };
    let mut open = Vec::new();
    let body = e.render(&term, &mut open);
    let lib_params: Vec<String> = order.iter().map(|(_, t)| e.lib_ty(t)).collect();
    let result_lib = e.result_lib.clone();
    // An own binder's world in the clause's type: what a use defines, the
    // template's own name (renamed where it is expanded).
    for t in order.iter().map(|(_, t)| t).chain([&result]) {
        if let Ty::Sort(_, ws) | Ty::Fam(_, ws) = t
            && ws.iter().any(|w| matches!(e.find(w), W::Rigid(n) if e.own.iter().any(|o| o.world == n)))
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
    // Each name from outside, code of a world of its own (step 2f).
    let all: Vec<String> = (0..outside.len()).map(|k| format!("o{k}")).chain(all).collect();
    let lib_params: Vec<String> = (0..outside.len()).map(|k| format!("(m-code o{k})")).chain(lib_params).collect();
    let ws = all.iter().map(|w| format!("({w} type)")).collect::<Vec<_>>().join(" ");
    // A group's name the witness's own (`§gN`); a part's and one from
    // outside the user's.
    let grouped = |n: &str| said.groups.iter().any(|(g, _)| g == n);
    let names = outside.iter().map(|n| user_var(n)).chain(said.params.iter().map(|(n, _)| if grouped(n) { n.clone() } else { user_var(n) })).collect::<Vec<_>>().join(" ");
    // Making an own binder's name is an effect.
    let effect = match (e.own.is_empty(), e.loops == 0) {
        (true, true) => "pure",
        (false, true) => "(maxeff gensym spin)",
        _ => e.eff.as_str(),
    };
    // Each family's map a value placed under own binders needs.
    let mut maps = Vec::new();
    for f in &e.weakens {
        e.weaken_maps(f, &mut maps)?;
    }
    let effect = if maps.is_empty() { effect } else { e.eff.as_str() };
    let witnesses = e.witnesses.concat() + &maps.into_iter().map(|(_, m)| m).collect::<String>() + &e.quoted.iter().map(|(x, k)| datum_map(x, *k)).collect::<String>();
    Ok(format!("{witnesses}(define* {name} (poly ({ws}) (subr {effect} ({}) {result_lib}))\n  (plambda ({ws}) (lambda ({names}) {body})))\n", lib_params.join(" ")))
}

/// Whether world `w` is one a loop makes (`Elab::ellipsis`, `own_loop`):
/// where a repetition is, the next's, where an own binder's list ends.
fn loop_world(w: &str) -> bool {
    w.len() > 1 && matches!(w.as_bytes()[0], b'i' | b'j' | b'e') && w[1..].bytes().all(|c| c.is_ascii_digit())
}

/// Each name in syntax `s` under no ellipsis in it, in order, to `f`.
fn syms_unrepeated(s: Syn, interner: &Interner, f: &mut dyn FnMut(fixpt_read::Sym)) {
    if let Some(n) = s.sym() {
        f(n);
        return;
    }
    if let Some((a, d)) = s.split() {
        let repeated = d.split().is_some_and(|(x, _)| x.sym().is_some_and(|x| interner.name(x) == "..."));
        if !repeated {
            syms_unrepeated(a, interner, f);
        }
        syms_unrepeated(d, interner, f);
    }
}

/// Each name in syntax `s`, in order, to `f`.
fn syms_in(s: Syn, f: &mut dyn FnMut(fixpt_read::Sym)) {
    if let Some(n) = s.sym() {
        f(n);
        return;
    }
    if let Some((a, d)) = s.split() {
        syms_in(a, f);
        syms_in(d, f);
    }
}

/// For each part [`Elab::fits`] finds of signature `t`, in order, whether
/// the signature says it is `many`: placed where it may run more than once.
fn many_parts(t: &STy) -> Vec<bool> {
    fn onto(t: &STy, out: &mut Vec<bool>) {
        match t {
            STy::Pair(a, d) => {
                onto(a, out);
                onto(d, out);
            }
            STy::Import(t, _) | STy::Export(t, _) => onto(t, out),
            STy::Nil | STy::Literal(_) | STy::Mark(..) => {}
            STy::Many(_) => out.push(true),
            _ => out.push(false),
        }
    }
    let mut out = Vec::new();
    onto(t, &mut out);
    out
}

/// Template `s`, at `depth` ellipses, its placements of the pattern
/// variables `affine` names (each placed once at most, with the ellipses
/// its pattern has it under), those placed before `uses`: refused if one
/// is placed under more ellipses than its pattern has it, or twice. A
/// vector is not looked into, as `split` does not.
fn placed_once(s: Syn, depth: usize, affine: &[(String, usize)], uses: &mut Vec<String>, interner: &Interner) -> Result<(), String> {
    if let Some(n) = s.sym() {
        let name = interner.name(n);
        if let Some((_, d)) = affine.iter().find(|(a, _)| a == name) {
            if depth > *d {
                return Err(format!("refused: `{name}` is placed under more ellipses than the pattern has it, so in each repetition, and an expression in it may do something each time it runs: its signature says `(many …)` if it may"));
            }
            if uses.iter().any(|u| u == name) {
                return Err(format!("refused: `{name}` is placed twice, and an expression in it may do something each time it runs: its signature says `(many …)` if it may"));
            }
            uses.push(name.to_string());
        }
        return Ok(());
    }
    let mut rest = s;
    while let Some((a, mut d)) = rest.split() {
        let mut k = 0;
        while let Some((dots, r)) = d.split()
            && dots.sym().is_some_and(|x| interner.name(x) == "...")
        {
            k += 1;
            d = r;
        }
        placed_once(a, depth + k, affine, uses, interner)?;
        rest = d;
    }
    if rest.sym().is_some() {
        placed_once(rest, depth, affine, uses, interner)?;
    }
    Ok(())
}

/// For each part [`Elab::fits`] finds of signature `t`, in order, whether
/// the signature says it is a tag or label.
fn label_parts(t: &STy) -> Vec<bool> {
    fn onto(t: &STy, out: &mut Vec<bool>) {
        match t {
            STy::Pair(a, d) => {
                onto(a, out);
                onto(d, out);
            }
            STy::Import(t, _) | STy::Export(t, _) => onto(t, out),
            STy::Nil | STy::Literal(_) | STy::Mark(..) => {}
            STy::Label => out.push(true),
            _ => out.push(false),
        }
    }
    let mut out = Vec::new();
    onto(t, &mut out);
    out
}
