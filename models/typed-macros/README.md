# μFX: one checker for values and macros, a Redex model

The user's question, 2026-12-17, of bridge item 4 of
`docs/requests/macros-as-typed-procedures.md`: the goal is a unified
system, where today's is two (types for values; `expr`, `bind`, `export`
and the rest for syntax, with a checker of their own). Can the proposed
type system be prototyped on its own? And: "I've been expecting the
evaluation of definitions to become an effect."

This model is that prototype. Nothing in Fixpt depends on it.

## Running it

```
raco test models/typed-macros/examples.rkt     # the request's programs, 119 checks
racket models/typed-macros/random.rkt 6000     # random templates against the claims
racket models/typed-macros/random-sr.rkt 3000  # random `syntax-rules` templates
racket models/typed-macros/examples26.rkt      # the library declared in μFX-26: the matrix
raco test models/typed-macros/examples26.rkt   # its checks, every extension on
```

Racket 8.2 with Redex, as installed. `fx.rkt` is the language, the
judgment and the reduction relation; `expand.rkt` the expander.
`GADTS.md` lists what the model asks of GADTs as it is met.
`EMBEDDING.md` asks what FX-26 would need to declare the model's types
itself; `fx26-probes/` holds the FX-26 programs it ran. `fx26.rkt` is
μFX-26, a model of FX-26's type system as it is, with the extensions as
switches; `macro26.rkt` declares the term types in it, with an expander;
`examples26.rkt` runs the examples under every setting.

## The calculus

**Definitions are an effect.** The judgment is `Γ ⊢ e : T ! E ⊣ X`: beside
a type and an effect (`pure` or `io`), a form gives the bindings `X` it
defines. `(seq e1 e2 …)` checks what follows `e1` with `X1` added: the
effect is indexed, taking the scope from `Γ` to `Γ+X1`. `(block e)`, a
`let`'s body and a `λ`'s body mask it, as a handler does. A `seq` is
associative (one in a `seq`'s place is spliced in).

**A macro is a procedure over code indexed by worlds**, after Pouillard and
Pottier, "A fresh look at programming with names and binders" (ICFP 2010):

| type | meaning |
|---|---|
| `(code W)` | an expression whose free names are world `W`'s |
| `(binder σ W1 W2)` | a name of sort `σ` that, bound, takes code from `W1` to `W2` |
| `(desc σ W)` | a type, region or effect (`σ` is `ty`, `rgn`, `eff`) whose free names are `W`'s |
| `(form W1 W2)` | code that, run in `W1`, leaves `W2`: definitions as an effect, one level up |
| `(all (w world) T)` | hygiene: the template is checked for every world, so names none it was not given |

- A world is abstract. `W1 ⊆ W2` holds by a chain of binders in `Γ`, and
  is the only weakening. It is subtyping, and free: names at run time are
  never shifted, as de Bruijn indices would be.
- `(fresh σ (w b) W e)` makes a world and its binder, as `letregion` makes
  a region, and `w` may not escape `e`'s type.
- `(c-let b init body)`: `init` in `b`'s first world, `body` in its second.
  `(c-define b e)` is a `(form W1 W2)`; `(c-seq f1 f2)` meets `f1`'s end
  to `f2`'s start; `(c-block f)` masks.

**A binder is bound at most once on any path** (the user's choice,
2026-12-17, made now because migrating to it later would break every
template that rebinds). The judgment's last output, `U`, is the binders an
expression may bind.
- Siblings in the code made may each bind one. These are an `if`'s arms,
  an operator's operands, and a `let`'s init beside its body.
- A `let`'s body may not bind its own binder again. Nor may a binder be
  bound in a world that already includes it.
- Sequencing at the meta level shares none: a call's operands, a `let`, a
  `seq`, and `c-seq`, whose second form is in the scope of what the first
  defines.
- A `λ` may bind only the binders it is given, since a closure may be
  called twice.

This is an affine discipline for binders alone; references (`c-ref`) are
free.

A template may bind the use's binder in a world wider than its source,
one with the template's own binders in it, so that a temporary can be
bound first. It may not bind it in a world that already has it.

**Clause lists** come in two kinds:
- `(rib W0 W1 W2)`: inits of `W0`'s code, binders chained from `W1` to
  `W2`, as in a parallel `let`. Hygiene keeps each init from seeing the
  new names, since they are renamed apart.
- `(tele W1 W2)`: each init in the world its clause starts at, as in
  `let*`.

`(rib-case r T nil ((w x c rest) cons))` takes them apart. The empty case
learns `W1 = W2`, the refinement a GADT's `tagcase` would give. The cons
case gets a new world `w`, the clause's binder from `W1` to `w`, its init,
and the rest from `w`. `(fix (f T) e)` recurs at the type given, so at a
new world each step: polymorphic recursion.

**Descriptions.** A binder has a sort: `val` for a value; `ty`, `rgn` and
`eff` for a type, region and effect variable. One world holds names of
every sort, so code of `W` may name any of them, each in its place, and
inclusion is unchanged. Code binds them with `(c-Λ σ b e)`,
`(c-letregion b e)`, and `(c-λ x D e)`, whose annotation `D` is a
`(desc ty W1)`: it cannot name the value it annotates. Descriptions are
built by `d-ref` (a binder of a description's sort), `d-int`, `d-bool`,
`d-pure`, `d-io`, `d-box` and `d-arrow`. The value level gained what they
describe: `Λ` over regions and effects, `letregion` (the body's type may
not name its region), `new` and `get`, and effect variables in arrows.

**Layer 3: code that knows its type.** `(tcode W D E)` is code of world
`W` whose object type is `D` and whose effect is at most `E`. `D` is a
description at the type level: `int`, `bool`, `(box R D)`,
`(-> (D …) E D)`, `(dall W D)`, or a variable. A variable is named by the
world its binder made, `(tvar W)`, `(rvar W)` or `(evar W)`, so a type
never names a term. `D` must name only `W`'s worlds, so a region whose
binder is inside the code cannot appear in its type: a region's escape is
a world's.
- A value's binder may say its type, `(binder (val D) W1 W2)`. A reference
  to it is code of type `D`, and it may be bound only to code of type `D`.
- A signature is polymorphic in an operand's type with
  `(all (τ (dty W)) …)`: τ is a description of `W`'s names.
- There is one set of constructors. Each makes typed code when its parts
  are typed and agree, and Layer 2's `(code W)` otherwise; a
  `(tcode W D E)` is a `(code W)`. Layer 2 is Layer 3 with the type
  forgotten. A typed signature refuses a template whose result fell back.
- `c-Λ` gives `(dall W2 D)`, the type over the variable that made `W2`;
  `c-inst` substitutes for it.
- Forms are not typed: `c-define`, `c-seq` and `c-block` give Layer 2's
  types.

**Code taken apart.** An operand is a code value: the expander makes
literals, `+`, `<`, `if` and a call of one argument into constructors,
and anything else an opaque leaf. `(code-case e T arm … (else e))` takes
one apart. An arm names a constructor (`int-lit`, `bool-lit`, `plus`,
`less`, `if`, `(app (σ) f a)`) and its parts, which are code of the same
world.
- On typed code an arm learns what its constructor says of the type: in
  `plus`'s, a scrutinee of type τ has τ = `int`, in Γ and in `T`. This is
  GADT refinement.
- `app`'s argument type σ is existential, the arm's own.
- An arm whose constructor cannot have the scrutinee's type (a `plus` of a
  `bool`, or of a rigid `(tvar W)`) is checked against `T` with the type
  forgotten, so for scoping alone.
- Only one arm runs, so arms are siblings for binding once.
- There is no arm for a binding form (`GADTS.md`, entry 12).

**Names of the definition site, and keywords.** A template may name a
binding of the place it is defined only by evidence its signature asks
for: `(has W x)`, that `x` as bound there may be named in code of `W`.
`(c-name h)` is that name, as code of `W`. The parameter takes no operand.
The expander resolves `x` in the definition's scope, hands the renamed
name over, and refuses the definition if `x` is not defined there. So a
template's free references are in its signature, like imports, and a
use's own `x` cannot capture them. A `(kw x)` parameter takes an operand
that must be the identifier `x`, meaning at the use what it meant at the
definition (both unbound, or the same binding); an `else` bound by a
`let` at the use is not the keyword.

**Several shapes.** `(alt (tag P …) …)` is an operand read by the first
alternative it fits, as `syntax-rules` tries its rules in order:
- an alternative fits when the number of operands is right, each name
  place holds an identifier, each keyword is the keyword (by binding), and
  its nested parts fit;
- what binders it reads are renamed as any;
- `(alt-case e T ((tag x …) e) …)` takes it apart, and its arms are
  siblings.

A sole `alt` parameter reads the whole use, so each alternative is a
rule. `(list-of P)`, last among the parameters, takes the operands left,
each read as `P`, and `list-case` takes it apart. These are ordinary sums
and lists; nothing about worlds is learnt from them. FX-26 has sums and
lists, so their embedding needs nothing new (not run in μFX-26).

**`syntax-rules`.** `(define-syntax m SIG (syntax-rules (lit …) ((_ pat …)
template)))` is elaborated into a transformer over code, and checked by
the one judgment. This is the request's bridge items 3 (quotation) and 4
(a written signature elaborates to a type). The signature says what each
pattern variable is. The template's syntax becomes constructors:
- a `let` of a pattern binder becomes `c-let`, with the body at the
  binder's second world; `λ`, `Λ` and `letregion` likewise;
- a `let` of the template's own name becomes a `fresh` binder, typed
  `(val D)` when its init is a typed operand;
- a free identifier becomes evidence: `(has w0 x)` is added to the
  signature, and the type printed says so;
- a keyword in the pattern is the signature's `(kw x)`.

The elaborator (`elaborate` in `expand.rkt`) is not trusted: what it makes
is checked as every transformer is. A mistake in it can only refuse a
macro or make one that is checked; it cannot make an unsound one. Several
rules are elaborated against a sole `alt` parameter, one alternative per
rule, into an `alt-case`. Ellipses are not done.

The one judgment, `types`, checks a transformer at its definition and the
program its uses expand to.

**The expander** (`expand.rkt`) reads a use by its transformer's type,
`(all (w0 world) … (-> (P …) pure R))`:
- a `(binder W1 W2)` parameter takes an identifier, renamed fresh;
- a `(code W)` parameter takes an expression of `W`'s names, expanded
  first;
- a `(desc σ W)` parameter takes a type, region or effect of `W`'s names;
- a `(has W x)` parameter takes no operand; a `(kw x)` parameter takes the
  keyword;
- a `(tcode W D E)` or `(tdesc D)` parameter is read as `(code W)` or a
  description; a `(dty W)` parameter is erased. The operand's type is not
  checked at the use; the expansion is (see "Claims", 4);
- a `(rib W0 W1 W2)` or `(tele W1 W2)` parameter takes clauses
  `((x e) …)`;
- `R = (code w0)` is an expression. `R = (form w0 Wn)` defines what `Wn`
  has past `w0`, and the enclosing `seq` (the handler) gives those names to
  the forms after the use.

Every binder of the program, of every sort (`λ`, `let`, `define`, `Λ`,
`letregion`, an `all` in an annotation), is renamed apart, and a
transformer's own are made fresh as it runs, so no two binders share a
name.

A `(define-syntax m T e)` checks `e` against signature `T`. A signature is
a type, and `define-syntax` without one prints the type it found.

## Claims, and what was tested

1. **Scoping.** An accepted template expands every use to a term whose free
   names are the use's own.
2. **Exports are honest.** A `(form w0 Wn)` defines exactly what `Wn` says,
   so the forms after a use see those names.
3. **Sorts are kept.** An accepted template uses every name at its sort: a
   value where a value goes, a type, region or effect variable where one
   of those does.
4. **Types are kept (Layer 3).** At a typed signature, if each operand has
   its parameter's type, an accepted template's expansion type-checks, at
   the type the signature says. So a type error in an expansion is an
   operand's, and can be reported at the use.

`random.rkt` draws templates: half from Redex's generator, half from
hand-written ones biased toward chains of definitions (forms) or toward
binding descriptions and then values annotated with them (`poly`,
`poly3`). Binders of every sort are drawn, so sorts get confused often.
Each is checked at five signatures:
- an expression's (`let1`'s);
- a definition form's (`define-chain`'s);
- `poly`: `poly-λ`'s, which binds a type variable, then a value; the use's
  body names the type variable;
- `typed`: an `int` expression binding an `int` and then a `bool`, with
  `int` and `bool` operands;
- `poly3`: the identity over a type variable, typed, instantiated at `int`
  by the use;
- `mod`: `let1`'s binders and operands with evidence for `u`, used inside a
  `let` that binds `u` to `#t`. "Ill-scoped" here also counts an
  expansion in which the use's `u` appears, which no operand names: a
  capture;
- `fold`: code taken apart, polymorphic in the operand's type, used at
  `int` and `bool` operands. Its templates come from a generator of nested
  `code-case`s with arms of every kind.

In 6000 draws (seed 26):

| signature | distinct | accepted | ill-scoped | missorted | rebinding | of another type | refused | well-scoped unchecked | expansion checks |
|---|---|---|---|---|---|---|---|---|---|
| expression | 3819 | 139 | **0** | **0** | **0** | | 3680 | 439 | 270 |
| forms | 4138 | 13 | **0** | **0** | **0** | | 4125 | 30 | 25 |
| `poly` | 4132 | 92 | **0** | **0** | **0** | | 4040 | 546 | 296 |
| `typed` | 3852 | 52 | **0** | **0** | **0** | **0** | 3800 | 501 | 137 |
| `poly3` | 4060 | 4 | **0** | **0** | **0** | **0** | 4056 | 713 | 11 |
| `mod` | 3766 | 162 | **0** | **0** | **0** | | 3604 | — | — |
| `fold` | 5973 | 21 | **0** | **0** | **0** | **0** | 5952 | 5952 | 483 |

For `mod`, 92 accepted templates name `u`. The last two columns are not
measured for it: evidence needs the definition's scope, which only the
checking expander keeps.

The last two columns count refused templates. "Well-scoped unchecked"
means that, run without the checker, the template made a term with no
free names. "Expansion checks" means that term also type-checked, at the
signature's type where it says one. The generator changed with each
stage, so rows are not comparable across commits.

`fold`'s generator makes no binders, so every template is well-scoped
unchecked. Its accepted templates use the refinement: a `plus` arm
returning its part, code of `int`, where τ is wanted, or a `bool-lit` arm
returning its literal. Its refusals whose expansion checks, those
sampled, annotate a `code-case` as `int` code where the signature says τ;
this use happens not to expose the lie.

`poly3`'s four accepted templates are each the identity, `(c-Λ ty z1
(c-λ z2 (d-ref z1) bo))`, alone or under an unused `fresh`.

Of `typed`'s refusals whose expansion checks at `int`, those sampled are
sort errors, ill-formed `fresh`es, and one over-strict refusal:
`(c-op + (c-lit 0) (c-seq (c-lit 0) (c-lit 0)))`. Forms are not typed, so
the `c-seq` falls back to `(code W)`, and the sum with it. Of `poly3`'s,
most nest a `fresh` reusing the world name `w` (a limit of the model, as
below); one is `∀a. a → int`, which the use's `int` happens to fit.

Of the refusals whose expansion checks, those sampled break the
signature, not the one program: a value binder bound as a type or region
(`(c-Λ ty z2 …)`), a binder bound before the one it follows, definitions
in another order. The use happened not to depend on it.

Of the accepted templates, 24 (expression) and 13 (`poly`) make a program
that does not type-check: an `int` as an `if`'s condition, a value of one
type passed where another is wanted. Scoping and sorts are what Layer 2
promises; types are Layer 3's, where no accepted template did.

Before the binding-once rule, 5 accepted templates rebound. Against the
checker without that rule (commit 21a13524's generator):
- 7 templates are now refused; 6 of them rebind.
- The seventh binds `z1` with a `let` in a `c-seq`'s first form and
  defines it in the second. That is not nested; it's `c-seq`'s
  conservative rule, the one known over-strict spot.
- One more is accepted: it binds the template's own fresh binder in the
  use's world (the wider `c-let`).

Without the checker, every draw is run as written.

The examples (`examples.rkt`) are the request's targets 1–3:
- `let1`, and its wrong template refused at the definition;
- `my-or`, whose binder is made fresh and not captured by a use's `t`;
- `define-two` and `define-chain`, macros that define. Wrong orders and
  self-reference are refused.
- `my-let` (parallel) and `my-let*` over any number of clauses, each one
  transformer, recursive at a new world per clause. Swapping `x` and `y`
  gives 5 in parallel and 6 in sequence. A clause that names a later
  binder is refused at the use. A template that drops a clause's binder, or
  binds one twice, is refused at the definition (target 2).
- Binding once: a nested rebinding is refused, directly, through a `let`'d
  code value, or through a procedure given the binder twice. Siblings (the
  body copied into both arms) are fine. The rewrite with a temporary of
  the template's own is accepted.
- A broken contract is refused when defined.
- A transformer that is not pure, or not the type it says, is refused.
- Descriptions: `typed-let1` takes a type operand, read in the use's
  world, so it may name the use's type variables. `poly-λ` binds a type
  variable and then a value of it; in the wrong order it is refused. Sorts
  confused (a type variable as a value, a value in a type, a type
  variable as a region) are refused at the definition. `with-region` binds
  the use's region; `scratch` binds one of its own, which the use cannot
  name and which is distinct from a use's region of the same name.
  `eff-λ` binds an effect variable in an annotation's arrow.
- Layer 3: `my-or` typed, whose `int` arm is refused at the definition,
  where at Layer 2 the same template is accepted and its use fails; a
  temporary of the wrong type refused; `let1` polymorphic in its
  operands' types, with the swapped and mixed templates refused; `scratch`
  typed, accepted, and `scratch3-escapes`, which returns a box in its own
  region, refused at the definition; `poly-λ` typed, giving the identity's
  type, with an annotation of another type refused; a template's own type
  variable kept from the result.
- Code taken apart: `fold1` folds `(+ 1 2)` to `3`, by refinement;
  `fold*` folds everywhere, recurring at `int`, `bool`, τ and the `app`
  arm's existential type, so `(if (< 1 2) (+ 1 (+ 2 3)) 0)` becomes `6`.
  An arm returning code of the wrong refined type is refused. An arm that
  cannot be reached is checked for scoping only: an `int` literal there is
  accepted, and a template's own binder out of scope there is refused.
- `syntax-rules`: `let1`, its wrong template and the broken contract (target
  3), `my-or`'s hygiene, `my-or` typed with its `int` arm refused,
  `define-chain` and its wrong order, `inc` (its type printed with
  `(has s step)`), `my-if`'s keywords, `with-region`, `scratch` typed and
  its escape refused, `poly-λ`. Each is the same template as above,
  written as a pattern and a template, and refused or accepted the same.
- Several shapes: `my-let1` of two rules, one binding and one not, takes
  the alternative each use fits, and a use that fits none is refused.
  `my-cond` takes any number of clauses, each a test or `else`, the
  keyword compared by binding: an `else` the use has bound is a test.
  `my-or` of three rules, written as `syntax-rules`. Its rules are
  elaborated one to an alternative, and a count of rules that is not the
  count of shapes is refused.
- Definition site: `inc` adds `step` as defined where `inc` is, and a
  use's `let`-bound `step` does not capture it; defined before `step`,
  it is refused; with no evidence, it cannot name `step` at all. `my-if`
  takes the keywords `then` and `else`: another word, or an `else` the use
  has bound, is refused at the use.

`random-sr.rkt` draws `syntax-rules` templates over `let1`'s two binders'
shape, with the template's own names and free names, used inside a `let`
that binds `step` again. It compares the elaborated macro with a naive
one, which puts the operands into the template as text. Of 1692 distinct
templates (3000 draws, seed 26):

| accepted | ill-scoped | capturing | rebinding | refused | refused, fine naively |
|---|---|---|---|---|---|
| 56 | **0** | **0** | **0** | 1636 | 6 |

Naively, 43 templates have their `step` captured by the use's. Each of
the 6 refused-but-fine binds `y` without `x`, which the signature orders
after it.

## Findings

- **Weakening is free.** With worlds in place of nested de Bruijn types,
  placing code under more binders is inclusion of worlds. The quadratic
  cost of shifting (gap 9 of the answer of 2026-12-17) goes away. The
  price is that names at run time must be distinct, which the expander
  provides by renaming apart.
- **Definitions as an effect fit at both levels.** At the value level, `X`
  and the `seq` rule. At the code level, `(form W1 W2)`. A defining
  macro's signature says what it defines, as a world. No existential
  scope is needed.
- **The signature orders definitions.** A chain `s → s1 → s2` is a
  telescope (`let*`, `define*`). Templates that define the same names in
  another order were refused even when well-scoped (most of the 34). A
  parallel rib needs a signature of its own: `(rib W0 W1 W2)`, built for
  `let`. A rib of definitions (`define-values`) is not modelled yet.
- **Binding once is cheap to check.** It needs no linear types in
  general: an affine rule for binders, and union, not disjointness, where
  parts of the code made are siblings. Clause lists are affine too, and
  walking them by recursion costs nothing extra: each `rest` is consumed
  once.
- **Clause lists need two things FX-26 lacks in general:** refinement in
  a case's empty arm (`W1 = W2`), and polymorphic recursion at the index
  (FX-26 has the latter where a type is said). The model builds them in
  for clause lists alone. FX-26 would get them from GADTs
  (`docs/research/gadts.md`) or as built-in clause types, which is the
  request's "standard term type" question again.
- **One world for every sort.** Mixed-sort scopes needed no index per
  sort. A binder's sort is in its type, and a description's sort in
  `desc`'s. Worlds, inclusion and hygiene are unchanged.
- **A region's escape is found late at Layer 2, early at Layer 3.**
  `scratch-escapes` binds its own region and returns a box in it. At
  Layer 2 the template checks, because a `(code W)` says nothing of its
  type, and every use of it is refused when the expansion is checked. At
  Layer 3 its result's type names the region's world, which the result's
  world does not include, so the result falls back to `(code s)` and the
  definition is refused. No new rule: it is the check that a world may not
  escape (`GADTS.md`, entry 7).
- **Layer 2 is Layer 3 with the type forgotten.** One set of constructors
  serves both; typed code is a subtype of code. The two layers are one
  term type, as the user's "a unified system" asks.
- **Taking code apart needs GADT refinement, and is sound with erased
  types.** The refinement is driven by the code value's constructor, not
  by the type argument, which the expander erases (instantiating τ with
  `int`). Scoping holds for any operands, because unreachable arms are
  still checked for it.
- **One checker for `syntax-rules` too.** A pattern macro elaborates to a
  typed transformer, so it has a type that can be printed, its free names
  are in that type, and it is checked by the judgment that checks values.
  The separate macro checker is not needed for the shapes the elaborator
  covers.
- **A misuse is an operand's.** Claim 4 is what lets the error be put at
  the use, about the operand. The model does not report it there: the
  expander checks no operand at the use, and the expansion's check gives
  no location (messages are not modelled).
- **Most refused-but-well-scoped templates are honest refusals.** They
  include:
  - a form where an expression was wanted, which is what the signature
    said;
  - code of incomparable worlds joined;
  - a name defined twice;
  - a world variable reused in a nested `fresh`, a limit of the model only
    (it renames nothing in the checker).

## Not yet modelled (the gaps, in order)

1. Done: binders of descriptions, at Layer 2 (scoping and sorts). Not
   done: a template taking a description apart, polymorphism over sorts,
   a description's `all` written by a template.
2. Done: keywords as trailmarks (`kw`). Not done: alternatives chosen by a
   keyword (`cond`'s `else` clause), which need sums of shapes as
   operands.
3. Datum transformers given an environment `(env w)`. Hygiene by
   parametricity; only a parse failure is left for the use.
4. Done: `syntax-rules` of one rule or several, elaborated; `cond`'s
   `else`, by a choice among shapes in a list. Not done: ellipses, which
   over a clause list would elaborate to the recursion `my-let` is (`fix`
   and `rib-case`), and over a `list-of` to `my-cond`'s; `many`;
   messages.
5. Layer 3, begun: typed code built, and taken apart for a few
   constructors. Not done: taking binding forms apart (`GADTS.md`,
   entry 12); typed forms and clause lists; effect- and
   region-polymorphic signatures; reporting a misuse at the use.
6. Done: a template's references to its definition site's bindings, by
   evidence (`has`). Not done: their types at Layer 3 (`c-name` gives
   untyped code); a template naming another macro, whose use it makes
   (the expander does not expand a template's output again).
