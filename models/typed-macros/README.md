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
raco test models/typed-macros/examples.rkt     # the request's programs, 54 checks
racket models/typed-macros/random.rkt 6000     # random templates against the claims
```

Racket 8.2 with Redex, as installed. `fx.rkt` is the language, the
judgment and the reduction relation; `expand.rkt` the expander.
`GADTS.md` lists what the model asks of GADTs as it is met.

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

The one judgment, `types`, checks a transformer at its definition and the
program its uses expand to.

**The expander** (`expand.rkt`) reads a use by its transformer's type,
`(all (w0 world) … (-> (P …) pure R))`:
- a `(binder W1 W2)` parameter takes an identifier, renamed fresh;
- a `(code W)` parameter takes an expression of `W`'s names, expanded
  first;
- a `(desc σ W)` parameter takes a type, region or effect of `W`'s names;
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

`random.rkt` draws templates: half from Redex's generator, half from
hand-written ones biased toward chains of definitions (forms) or toward
binding descriptions and then values annotated with them (`poly`). Binders
of every sort are drawn, so sorts get confused often. Each is checked at
three signatures: an expression's (`let1`'s), a definition form's
(`define-chain`'s), and `poly-λ`'s, which binds a type variable, then a
value. The `poly` use's body names the type variable. In 6000 draws (seed
26):

| signature | distinct | accepted | ill-scoped | missorted | rebinding | refused | well-scoped unchecked | expansion checks |
|---|---|---|---|---|---|---|---|---|
| expression | 3767 | 129 | **0** | **0** | **0** | 3638 | 441 | 269 |
| forms | 4069 | 14 | **0** | **0** | **0** | 4055 | 24 | 19 |
| `poly` | 4535 | 94 | **0** | **0** | **0** | 4441 | 607 | 345 |

The last two columns count refused templates. "Well-scoped unchecked"
means that, run without the checker, the template made a term with no
free names. "Expansion checks" means that term also type-checked. The
generator changed with descriptions, so these rows are not comparable to
those of commit 7c2ffbe5 (192 accepted of 2947 for expressions).

Of the refusals whose expansion checks, those sampled break the
signature, not the one program: a value binder bound as a type or region
(`(c-Λ ty z2 …)`), a binder bound before the one it follows, definitions
in another order. The use happened not to depend on it.

Of the accepted templates, 24 (expression) and 15 (`poly`) make a program
that does not type-check: an `int` as an `if`'s condition, a value of one
type passed where another is wanted. Scoping and sorts are what Layer 2
promises; types are Layer 3's.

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
- **A region's escape is found late at Layer 2.** `scratch-escapes` binds
  its own region and returns a box in it. The template checks, because a
  `(code W)` says nothing of its type, and every use of it is refused when
  the expansion is checked. That is the request's sharpest case for
  Layer 3. With code indexed by a type that is a description of a world,
  the escape would be `fresh`'s check that a world may not escape
  (`GADTS.md`, entry 8).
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
2. Keywords and trailmarks: evidence `(has w else)`, handed by the
   expander.
3. Datum transformers given an environment `(env w)`. Hygiene by
   parametricity; only a parse failure is left for the use.
4. Quotation, and `syntax-rules` elaborated into this core. When that
   works, the separate macro checker is not needed.
5. Layer 3: code indexed by its type as well, with GADT refinement. The
   region escape above is its first case.
6. A template's free references to its own module's definitions
   (`#%fx`-qualified names); only primitives today.
