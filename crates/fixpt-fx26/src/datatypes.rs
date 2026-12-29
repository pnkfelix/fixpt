//! `define-datatype` and `define-datatypes` (FX-91's sugar, and `TODO.md`
//! §374): read, and expanded as they are read into the forms they stand
//! for. A structural datatype is a `define-type` of a sum of products; a
//! generative one, `#:generative`, a member of a group of new types made
//! together, `(§datatypes (head rep word…) …)`, a form no program writes,
//! whose words name what may see inside the type: `#:seal n` and `#:unseal
//! n`, its conversions, and `#:makes n …`, its constructors. Either way a
//! constructor per variant follows. As `parser-datatypes.fx`'s.

use crate::ast::{DVar, Ty, TyId, D};
use crate::check::Checker;
use crate::error::{FxError, R};
use crate::heap_syn::{Syn, V};
use fixpt_read::{Span, Sym};

/// The form a group of generative datatypes is read as.
pub(crate) const GROUP: &str = "§datatypes";

const USAGE: &str = "`(define-datatype name (tag type …) …)`";
const GROUP_USAGE: &str = "`(define-datatypes #:generative (name (tag type …) …) …)`";
const PARAMETER: &str = "a parameter is `(name kind)`, `(name kind +)` or `(name kind -)`";

/// A member of a [`GROUP`] form: its head, its representation, its
/// conversions named, if they are, and its constructors.
pub(crate) struct Member {
    pub head: Syn,
    pub rep: Syn,
    pub seal: Option<Sym>,
    pub unseal: Option<Sym>,
    pub makes: Vec<Sym>,
}

/// A datatype as written: its head, whether it is said generative, its
/// conversions' names, and its variants; at its place.
struct Written {
    span: Span,
    head: Syn,
    seal: Option<Syn>,
    unseal: Option<Syn>,
    variants: Vec<Syn>,
}

/// How a datatype's constructors make its values.
enum Made {
    /// The sum itself.
    Structural,
    /// The sum, checked inside the type (`Checker::inside`).
    Inside,
    /// The sum, given to the seal: a module's, whose types are abstract.
    Sealed(Syn),
}

impl Checker {
    /// `form`'s expansion onto `out`, if it is a datatype's, or an
    /// `import`'s; else `form`. `module` if it is a module's item.
    pub(crate) fn expand_datatype(&mut self, form: Syn, module: bool, out: &mut Vec<Syn>) -> R<()> {
        let listed = form.list();
        let head = listed.as_deref().and_then(|items| items.first()?.sym());
        let several = match head.map(|h| self.interner.name(h)) {
            Some("import") => return self.expand_import(&form, out),
            Some("define-datatype") => false,
            Some("define-datatypes") => true,
            _ => {
                out.push(form);
                return Ok(());
            }
        };
        let items = listed.as_deref().unwrap_or_default();
        let span = form.span();
        let usage = if several { GROUP_USAGE } else { USAGE };
        let mut generative = false;
        let mut rest = &items[1..];
        let mut said = false;
        // What a group is, said first; one datatype's, after its name.
        let kind = |c: &Self, s: &Syn| match s.view() {
            V::Keyword(k) => match c.interner.name(k) {
                "generative" => Some(true),
                "structural" => Some(false),
                _ => None,
            },
            _ => None,
        };
        let members = if several {
            if let Some(g) = rest.first().and_then(|s| kind(self, s)) {
                (generative, rest) = (g, &rest[1..]);
            }
            let mut members = Vec::new();
            for m in rest {
                let listed = m.list();
                let parts = listed.as_deref().unwrap_or_default();
                let [head, parts @ ..] = parts else { return Err(FxError::at(m.span(), usage)) };
                members.push(self.datatype_written(m.span(), head, parts, generative, usage)?);
            }
            members
        } else {
            let Some((head, mut parts)) = rest.split_first() else { return Err(FxError::at(span, usage)) };
            while let Some(g) = parts.first().and_then(|s| kind(self, s)).filter(|_| !said) {
                (generative, parts, said) = (g, &parts[1..], true);
            }
            vec![self.datatype_written(span, head, parts, generative, usage)?]
        };
        if members.is_empty() {
            return Err(FxError::at(span, usage));
        }
        if !generative {
            for m in &members {
                let (head, rep, ctors, _) = self.datatype_forms(m, false, &Made::Structural)?;
                let define_type = Syn::named(m.span, "define-type", &mut self.interner);
                out.push(Syn::lst(m.span, vec![define_type, head, rep]));
                out.extend(ctors);
            }
            return Ok(());
        }
        let mut group = vec![Syn::named(span, GROUP, &mut self.interner)];
        let mut after = Vec::new();
        let mut names: Vec<Sym> = Vec::new();
        let mut types: Vec<Sym> = Vec::new();
        for m in &members {
            let name = self.datatype_name(m, usage)?;
            let shown = self.interner.name(name).to_string();
            if types.contains(&name) {
                return Err(FxError::at(m.head.span(), format!("`{shown}` is defined twice in this group")));
            }
            types.push(name);
            // A module's are always named, to make its values by.
            let named = |c: &mut Self, given: &Option<Syn>, how: &str| match given {
                Some(n) => Some(*n),
                None if module => Some(Syn::named(m.span, &format!("§{how}:{shown}"), &mut c.interner)),
                None => None,
            };
            let (seal, unseal) = (named(self, &m.seal, "seal"), named(self, &m.unseal, "unseal"));
            let made = match &seal {
                Some(s) if module => Made::Sealed(*s),
                _ => Made::Inside,
            };
            let (head, rep, ctors, tags) = self.datatype_forms(m, true, &made)?;
            let mut member = vec![head, rep];
            for (word, n) in [("seal", &seal), ("unseal", &unseal)] {
                if let Some(n) = n {
                    member.extend([self.keyword_at(m.span, word), *n]);
                }
            }
            member.push(self.keyword_at(m.span, "makes"));
            member.extend(tags.iter().copied());
            for n in [&m.seal, &m.unseal].into_iter().flatten().chain(&tags) {
                let s = n.sym().expect("a name");
                if names.contains(&s) {
                    return Err(FxError::at(n.span(), format!("`{}` is defined twice in this group", self.interner.name(s))));
                }
                names.push(s);
            }
            if !module {
                self.datatype_conversions(m, &head, &rep, &mut after);
            }
            group.push(Syn::lst(m.span, member));
            after.extend(ctors);
        }
        out.push(Syn::lst(span, group));
        out.extend(after);
        Ok(())
    }

    fn keyword_at(&mut self, span: Span, word: &str) -> Syn {
        let k = self.interner.intern(word);
        Syn::new(span, V::Keyword(k), &self.interner)
    }

    /// The datatype of head `head`, its words and variants `parts`.
    fn datatype_written(&mut self, span: Span, head: &Syn, parts: &[Syn], generative: bool, usage: &str) -> R<Written> {
        let (mut seal, mut unseal) = (None, None);
        let mut rest = parts;
        while let Some(V::Keyword(k)) = rest.first().map(|s| s.view()) {
            let slot = match self.interner.name(k) {
                "seal" => &mut seal,
                "unseal" => &mut unseal,
                _ => return Err(FxError::at(rest[0].span(), usage)),
            };
            if !generative {
                return Err(FxError::at(rest[0].span(), "`#:seal` and `#:unseal` name a generative datatype's conversions: say `#:generative` before them"));
            }
            match rest.get(1) {
                Some(n) if n.sym().is_some() && slot.is_none() => *slot = Some(*n),
                _ => return Err(FxError::at(rest[0].span(), usage)),
            }
            rest = &rest[2..];
        }
        let w = Written { span, head: *head, seal, unseal, variants: rest.to_vec() };
        self.datatype_name(&w, usage)?;
        if w.variants.is_empty() {
            return Err(FxError::at(span, usage));
        }
        Ok(w)
    }

    /// The name of datatype `m`: its head, or its head's first.
    fn datatype_name(&self, m: &Written, usage: &str) -> R<Sym> {
        let name = m.head.sym().or_else(|| m.head.list().as_deref()?.first()?.sym());
        name.ok_or_else(|| FxError::at(m.span, usage))
    }

    /// Datatype `m`'s parameters, if it has any, as binders, a generative
    /// one's variance left out, and the type as it is used, `name` or
    /// `(name param …)`.
    fn datatype_used(&self, m: &Written, generative: bool) -> R<(Option<Vec<Syn>>, Syn)> {
        let listed = m.head.list();
        let Some([name, ps @ ..]) = listed.as_deref().filter(|l| !l.is_empty()) else { return Ok((None, m.head)) };
        let (mut binders, mut used) = (Vec::new(), vec![*name]);
        for p in ps {
            match p.list().as_deref() {
                Some([n, _]) if n.sym().is_some() => binders.push(*p),
                Some([n, k, _]) if generative && n.sym().is_some() => binders.push(Syn::lst(p.span(), vec![*n, *k])),
                _ => return Err(FxError::at(p.span(), if generative { PARAMETER } else { "a parameter is `(name kind)`" })),
            }
            used.push(p.list().expect("matched")[0]);
        }
        Ok((Some(binders), Syn::lst(m.span, used)))
    }

    /// Type `ty` under datatype `m`'s binders, if it has parameters.
    fn datatype_poly(&mut self, m: &Written, binders: &Option<Vec<Syn>>, ty: Syn) -> Syn {
        match binders {
            Some(ps) => {
                let poly = Syn::named(m.span, "poly", &mut self.interner);
                let ps = if ps.is_empty() { Syn::nil(m.span) } else { Syn::lst(m.span, ps.clone()) };
                Syn::lst(m.span, vec![poly, ps, ty])
            }
            None => ty,
        }
    }

    /// Datatype `m`'s conversions, those it names, onto `out`: each the
    /// identity, as a `define-generative`'s.
    fn datatype_conversions(&mut self, m: &Written, head: &Syn, rep: &Syn, out: &mut Vec<Syn>) {
        let (binders, used) = self.datatype_used(&Written { span: m.span, head: *head, seal: None, unseal: None, variants: Vec::new() }, true).expect("read already");
        for (name, from, to) in [(&m.seal, rep, &used), (&m.unseal, &used, rep)] {
            let Some(name) = name else { continue };
            let mut sym = |s: &str| Syn::named(m.span, s, &mut self.interner);
            let (define, subr, pure, lambda, x) = (sym("define"), sym("subr"), sym("pure"), sym("lambda"), sym("x"));
            let ty = Syn::lst(m.span, vec![subr, pure, Syn::lst(m.span, vec![*from]), *to]);
            let ty = self.datatype_poly(m, &binders, ty);
            let identity = Syn::lst(m.span, vec![lambda, Syn::lst(m.span, vec![x]), x]);
            out.push(Syn::lst(m.span, vec![define, *name, ty, identity]));
        }
    }

    /// Datatype `m`'s head, its representation, a sum of products, its
    /// constructors' definitions, and their names: a constructor `tag` for
    /// each variant `(tag member …)`, whose members the product labels 1,
    /// 2, …
    fn datatype_forms(&mut self, m: &Written, generative: bool, made: &Made) -> R<(Syn, Syn, Vec<Syn>, Vec<Syn>)> {
        let span = m.span;
        let (binders, used) = self.datatype_used(m, generative)?;
        let name = self.datatype_name(m, USAGE)?;
        let mut sym = |s: &str| Syn::named(span, s, &mut self.interner);
        let (define, sumof, productof, subr, pure) = (sym("define"), sym("sumof"), sym("productof"), sym("subr"), sym("pure"));
        let (lambda, sum, product) = (sym("lambda"), sym("sum"), sym("product"));
        let int = |n: usize| Syn::datum(span, V::Number(fixpt_read::Num::Int(n as i64)));
        let list = |items: Vec<Syn>| {
            if items.is_empty() { Syn::nil(span) } else { Syn::lst(span, items) }
        };
        let mut arms = vec![sumof];
        let (mut ctors, mut tags) = (Vec::new(), Vec::new());
        for v in &m.variants {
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
                let n = self.interner.name(name);
                return Err(FxError::at(v.span(), crate::parse::variant_type_form(&t, n)));
            }
            if generative && self.states_its_type(members) {
                return Err(FxError::at(v.span(), "a variant that states its own result type, `(tag type … => (name type …))`, or binds types of its own, is not in the language yet"));
            }
            let mut prod = vec![productof];
            let mut params = Vec::new();
            let mut fields = vec![product];
            for (i, m) in members.iter().enumerate() {
                prod.push(list(vec![int(i + 1), *m]));
                let x = Syn::named(span, &format!("§x{}", i + 1), &mut self.interner);
                params.push(x);
                fields.push(list(vec![int(i + 1), x]));
            }
            arms.push(list(vec![*tag, list(prod)]));
            let ty = list(vec![subr, pure, list(members.to_vec()), used]);
            let ty = self.datatype_poly(m, &binders, ty);
            // At its variant: no two constructors' bodies at one place, as
            // the compilers tell lambdas apart by where their bodies are.
            let mut body = Syn::lst(v.span(), vec![sum, *tag, list(fields)]);
            if let Made::Sealed(seal) = made {
                body = Syn::lst(v.span(), vec![*seal, body]);
            }
            ctors.push(list(vec![define, *tag, ty, list(vec![lambda, list(params), body])]));
            tags.push(*tag);
        }
        Ok((m.head, list(arms), ctors, tags))
    }

    /// Whether a variant's `members` say more than types: `=>`, or a first
    /// of binders, `((b type) …)`. Kept for constructors that refine their
    /// type (`TODO.md` §83).
    fn states_its_type(&self, members: &[Syn]) -> bool {
        members.iter().any(|m| m.sym().is_some_and(|s| self.interner.name(s) == "=>"))
            || members.first().and_then(|m| m.list()).is_some_and(|l| l.first().is_some_and(|f| f.list().is_some_and(|l| !l.is_empty())))
    }

    /// The members of [`GROUP`] form `items`, as the expansion wrote them.
    pub(crate) fn group_members(&self, items: &[Syn], span: Span) -> R<Vec<Member>> {
        let bad = || FxError::at(span, GROUP_USAGE);
        let mut out = Vec::new();
        for m in &items[1..] {
            let listed = m.list();
            let Some([head, rep, words @ ..]) = listed.as_deref() else { return Err(bad()) };
            let mut member = Member { head: *head, rep: *rep, seal: None, unseal: None, makes: Vec::new() };
            let mut words = words.iter();
            while let Some(w) = words.next() {
                let V::Keyword(k) = w.view() else { return Err(bad()) };
                match self.interner.name(k) {
                    "seal" => member.seal = Some(words.next().and_then(|n| n.sym()).ok_or_else(bad)?),
                    "unseal" => member.unseal = Some(words.next().and_then(|n| n.sym()).ok_or_else(bad)?),
                    "makes" => member.makes = words.by_ref().map(|n| n.sym().ok_or_else(bad)).collect::<R<_>>()?,
                    _ => return Err(bad()),
                }
            }
            out.push(member);
        }
        Ok(out)
    }

    /// The names of the types [`GROUP`] form `form` makes, each as its
    /// head; none of another form.
    pub(crate) fn group_heads(&self, form: &Syn) -> Vec<Syn> {
        let listed = form.list();
        let items = listed.as_deref().unwrap_or_default();
        if items.first().and_then(|h| h.sym()).is_none_or(|h| self.interner.name(h) != GROUP) {
            return Vec::new();
        }
        items[1..].iter().filter_map(|m| m.list().as_deref()?.first().copied()).collect()
    }

    /// The representation of `t`, if it is a generative datatype known here
    /// (its variants, which a `tagcase` takes apart): of the type's own
    /// parameters, not of what `t` gives them.
    pub(crate) fn datatype_rep(&self, t: TyId) -> Option<TyId> {
        let abstracted = |v: DVar| self.datatypes.iter().rev().find(|(w, _)| *w == v).map(|(_, r)| *r);
        match self.arena.get(self.arena.resolve(t)) {
            Ty::Named { which, .. } => Some(&self.generatives[*which as usize]).filter(|g| g.datatype).map(|g| g.rep),
            Ty::Var(v) => abstracted(*v),
            Ty::App { fun, .. } => match self.arena.get(self.arena.resolve(*fun)) {
                Ty::Var(v) => match self.arena.get(abstracted(*v)?) {
                    Ty::Lam { body: D::Type(t), .. } => Some(*t),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// `t`, a generative datatype known here, as its representation, of
    /// what `t` gives its parameters.
    pub(crate) fn datatype_view(&mut self, t: TyId) -> Option<TyId> {
        let rep = self.datatype_rep(t)?;
        match self.arena.get(self.arena.resolve(t)).clone() {
            Ty::Named { which, args } => Some(self.unfold(which, &args)),
            Ty::App { fun, args } => {
                let Ty::Var(v) = *self.arena.get(self.arena.resolve(fun)) else { return None };
                let whole = self.datatypes.iter().rev().find(|(w, _)| *w == v)?.1;
                let Ty::Lam { params, .. } = self.arena.get(whole).clone() else { return None };
                let map = params.iter().map(|(p, _)| *p).zip(args).collect();
                Some(self.subst(rep, &map))
            }
            _ => Some(rep),
        }
    }
}
