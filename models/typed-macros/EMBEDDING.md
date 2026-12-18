# The model's types written as FX-26 types

The user, 2026-12-17: "I want a better understanding of the type system
extensions necessary to get even this far in the model with direct
embedding into fx types."

The question here: if `code`, `binder`, `rib` and the rest were written as
ordinary FX-26 declarations rather than built into the checker, what would
FX-26 need beyond what it has? `GADTS.md` lists what the model asks for.
This note checks each against FX-26 as `docs/fx26.md` describes it today.
That is more than `docs/research/gadts.md` assumed when it was written
(2026-09-27):
- higher kinds, from 2026-10-04 ("Higher kinds");
- rank-2 polymorphism, a parameter of `poly` type, as `handle` uses it
  (`docs/research/conditions.md`);
- bounded effect variables, compared by F<:'s rule (2026-11-09);
- lemmas that relate nominal families (N3);
- size indices refined in `null?`'s branches (N5b).

## The answer in one table

| # | What the model uses | FX-26 today | Needed |
|---|---|---|---|
| 1 | Hygiene: a transformer `poly` over its worlds | `poly` over a phantom kind (the request's model does it) | nothing |
| 2 | `code`, `binder`, `form`, `desc` | `define-generative` families, sealed | nothing, given 3 |
| 3 | Worlds: an index kind with no values | phantom `type`s do, loosely | **small**: a kind `world`, as `place` and `size` are kinds |
| 4 | Inclusion `W1 ⊆ W2`; code covariant in it (weakening, free) | bounded *effect* variables, F<:'s rule | **small**: bounded world variables, `(s1 world (above s))` |
| 5 | `fresh`: a new world that may not escape | rank 2: a `plambda` argument, as `handle` makes a region | nothing (run: `fresh-ok.fx`, `fresh-escape.fx`) |
| 6 | Clause lists: the cons arm's world is existential | no existentials in variants; rank 2 instead | nothing, with an eliminator taking a `plambda` (CPS) |
| 7 | Clause lists: the empty arm learns `W1 = W2` | no refinement (N4). Leibniz equality: the kind exists, but a parameter of `poly` type over an arrow-kinded binder is refused (run: `rank2-arrow.fx`) | **N4**, or **a fix**: rank 2 over arrow kinds, then casts by hand (both run in μFX-26: `my-let/gadt`, `my-let/leibniz`) |
| 8 | Polymorphic recursion at a world, a type | at a type said | nothing |
| 9 | Binding once (affine binders) | no affine or linear types | **large**: an affine discipline for binders, with borrowing, and additive pairs for alternatives (see "In the Redex model") |
| 10 | Layer 3: object types as indices, `(tvar w)`, `dall`, `inst`, effect join | `dlambda` and beta, `maxeff`, an abstract `(=> (world) type)` | nothing, given 3 |
| 11 | Layer 3: an index scoped by another, `D` of `W`'s names | kinds are not indexed | **medium**: a well-formedness rule, or indexed kinds (μFX-26's `scoped`; one example needs it) |
| 12 | `code-case`: an arm learns `τ = int` | none (N4) | as 7, with constructors polymorphic in the covariant indices; an unreachable arm goes unchecked (μFX-26: `fold*`, `unreachable-escapes`) |
| 13 | `code-case`: `app`'s argument type existential | none | nothing, with rank 2 (as 6) |
| 14 | Typed code is code: `(tcode W D E) ≤ (code W)` | lemmas between nominal families (N3) | nothing (run: `lemma-forget.fx`) |
| 15 | Evidence of a definition-site name, `(has W x)` | — | nothing: a labelled `(code W)` parameter the expander fills |
| 16 | Keywords, `(kw x)` | — | nothing: a `unit` parameter; the comparison is the expander's |
| 17 | Definitions as an effect: `X`, `(form W1 W2)` | `seq`'s definitions; a two-index family | nothing |
| 18 | Transformers pure and ending, walking code | `pure`, size-change through generative conversions | nothing |

So, written directly, the model needs:
- **Two small extensions, with precedent:** a kind `world` (3), and
  bounded world variables (4).
- **One medium extension:** a world-scoped well-formedness rule for
  Layer 3's type index (11).
- **One large extension:** affine binders (9).
- **Refinement (7, 12), one of two ways:**
  - N4;
  - or a fix to rank 2 over arrow-kinded binders, which today's checkers
    refuse (found running this note's probes). With it, Leibniz equality
    stands in for N4, at the cost of a cast by hand in every refining arm.

Every other entry is FX-26 as it is.

## The entries

**1, 2. Families and hygiene.** `(define-generative (code (w world +))
datum ...)` is a code family; `binder`, `form`, `desc`, `rib` and `tele`
likewise, with their constructors the sealed conversions' clients. Four
binder types (`vbinder`, `tbinder`, `rbinder`, `ebinder`) do instead of
a sort index (`GADTS.md` 4 and 6): no template is polymorphic in a sort.
`poly ((s world) …)` is the hygiene, as the request's model has it.

**3. A kind `world`.** A phantom `type` would do, but a template could
then instantiate a world with `int`. A kind of its own, as `place` and
`size` are, keeps them apart. A generative family's parameter of kind
`world` must be allowed `+` (today a region or place parameter is always
invariant): `code` is covariant in its world. That is sound by E8's
condition only because `code`'s world is never refined. Refined indices
(`rib`'s, `tcode`'s type) stay invariant.

**4. Bounded world variables.** Every inclusion fact in the model comes
from a binder, and every binder arrives with the variable for its second
world: a signature's `(binder s s1)`, `fresh`'s `w`, `rib-case`'s cons
world. So a bound on that variable, `(s1 world (above s))`, says all the
model's `incl?` uses. Subtyping is then `code`'s `+` and F<:'s rule over
the bounds, decidable as the effect bounds' is. A world has no structure,
so it is reachability in a graph. Without this extension, weakening is an
explicit coercion handed out with each binder, the identity at run time,
and linear in the number of uses: cheaper than the request's nested
types, but written by hand.

**5, 6, 13. Existentials by rank 2.** `fresh` is a procedure taking a
`plambda` over the new world:
```
(poly ((s world) (t type))
  (subr pure ((poly ((w world (above s))) (subr pure ((vbinder s w)) t))) t))
```
`t` is chosen outside, so it cannot name `w`: the world's escape check is
parametricity, as `handle`'s region's is. `rib-case`'s cons arm and
`code-case`'s `app` arm are callbacks of the same shape. This costs
`conditions.md`'s note: inference stops at a rank-2 argument, so
instantiations are written (`proj`).

**7, 12. Refinement, or Leibniz.** The empty clause list's `W1 = W2`, and
`code-case`'s `τ = int`, are equations an arm is checked under. N4 would
check the arm with the equation substituted, as the model does.
Without N4, the eliminator could give the arm a proof:
```
(poly ((f (=> (type) type))) (subr pure ((f int)) (f τ)))
```
The arm returns `((proj eq (dlambda ((t type)) (tcode s t io))) lit)`
where it means `lit`. `gadts.md`'s E2 found Leibniz equality "needs a kind
`type → type`"; that kind has existed since 2026-10-04. It is sound, but
every refined arm then carries a cast written by hand, and a rank-2 one
at that. `fold*` would have six. N4 removes them, so the two ways would
differ in convenience, not in what can be said.

**But it does not check today.** Both checkers refuse:
- a parameter whose type is a `poly` over an arrow-kinded binder, as the
  proof's is (`fx26-probes/rank2-arrow.fx`). The message shows the
  expected type with the `poly` gone: "argument 1 is a (poly ((f (=>
  (type) type))) …), where a (subr pure ((f int)) (f int)) is expected".
- the same `poly` as a generative type's representation, sealed
  (`leibniz-wrapped.fx`). There `up-leq`'s parameter is taken as a `poly`
  to instantiate: "`f` cannot be inferred … Use `proj`".

The same over a `type` binder checks and runs (`rank2-type.fx`), so the
fault is the arrow kind. It is not in `TODO.md`. Until it is fixed,
refinement needs N4.

**8, 18.** Polymorphic recursion needs the type written, as `fix` in the
model has it. A walk of a code value's parts descends through the sealed
conversions, which size-change sees as the identity.

**9. Binding once.** This is the one place FX-26 has nothing to build on.
The model's `U` is an affine discipline for the `binder` types:
- a binder may be bound once on a path, siblings excepted;
- a closure may consume only its own parameters;
- references are free.

Written directly, FX-26 would need affine types at least for those
families, with branches joined by union and sequencing by disjoint union.
The request names "lollipop arrows for 2027". The model shows that
binders alone suffice today. `GADTS.md` entry 12 shows that taking a
binding form apart would need it for code values too.

**10. Layer 3's index as FX-26 types.** `tcode`'s index can be FX-26's own
types:
- `int` is `int`;
- an object type variable is `(tvar w)`, with `tvar` an abstract
  `(=> (world) type)`, distinct from every other type;
- a polymorphic object type is a `dlambda`, and `c-inst` is beta;
- the effect join is `maxeff`.

So `GADTS.md` entry 9, functions on indices, is not a gap: FX-26's
type-level functions are enough.

**11. An index scoped by another.** `(tcode W D E)` is well-formed only if
`D` names only `W`'s worlds. Without that rule, a signature could say
`(tcode s (box (rvar s1) τ) io)`, a result naming a region of the use's
binder. It would be accepted, and the escape would be found in the
expansion again. A template's own region is safe without it (5's
parametricity). So the rule only moves blame for use-binder regions into
the template, which is the point of `GADTS.md` entry 7. Two ways to get
it:
- **A well-formedness rule** that a declared family may state for its
  parameters. That is a new kind of declaration, but a local check.
- **Indexed kinds** `(dty W)` (`GADTS.md` 8). They are more general, and
  they are kind-level dependency, which FX-26 does not have.

**14. Forgetting.** `(proves (poly ((w world) (d type) (e effect)) (<=
(tcode w d e) (code w))))` is a lemma between nominal families (N3,
decision 3), implicit once in scope. The model's fallback, "typed when the
parts agree", is then the checker choosing the more precise constructor
type when it can, which a bidirectional checker does.

**15, 16. Evidence and keywords** need no types of their own:
- `has` is a `(code W)` parameter the expander fills, labelled so the
  printed signature says the name;
- `kw` is a `unit` parameter, and the comparison by binding is the
  expander's.

## In the Redex model

The user, 2026-12-17: "Maybe incorporate the current type system into
your Redex model, so that the conversation is concrete."

`fx26.rkt` is μFX-26, a model of FX-26's type system as `docs/fx26.md`
describes it, restricted to what a library of term types touches:
- kinds, including arrow kinds;
- `poly` with bounds compared by F<:'s rule, `plambda`, `proj`, rank 2;
- first-order inference of a direct call's binders, and none through a
  `poly` argument ("use `proj`");
- `dlambda` and beta, families with variance, lemmas used implicitly;
- effects as sets, `sumof`, `tupleof`, boxes at regions, `letregion`.

The extensions are switches:
- `world`: the kind, `empty`, bounds `(above …)`, and the join of
  worlds in inference;
- `affine`: affine families, `(borrow D)` parameters;
- `refine`: N4, `define-gadt` and refinement in `tagcase`;
- `scoped`: entry 11's rule;
- the arrow-kind fault, reproduced as `rank2-arrow-today` and fixed by
  turning it off.

μFX-26 reproduces the six probes of `fx26-probes/`.

`macro26.rkt` declares the term types as a library in μFX-26: families,
lemmas, GADTs (under `refine`), and primitives with μFX-26 types. Its
expander reads a transformer's μFX-26 type, as `expand.rkt` reads μFX's,
and its elaborator turns a `syntax-rules` rule into calls of the library.
`examples26.rkt` writes 60 of examples.rkt's programs against it and runs
each under all 32 settings of `world`, `affine`, `refine`, `scoped` and
the arrow-kind fix. The programs cover Layer 2, clause lists,
descriptions, Layer 3, code taken apart, evidence, keywords and
`syntax-rules`. A cell agrees when μFX-26 does what μFX does: the same
value, or a refusal for the same reason.

```
example                 today  +world +w+aff +w+ref +w+scp all     as μFX at
let1                      ✓      ✓      ✓      ✓      ✓      ✓     {}
let1-shadow               ✓      ✓      ✓      ✓      ✓      ✓     {}
let1-wrong                ✓      ✓      ✓      ✓      ✓      ✓     {}
my-or                     ·      ✓      ✓      ✓      ✓      ✓     (world)
my-or-escapes             ✓      ✓      ✓      ✓      ✓      ✓     {}
define-two                ·      ✓      ✓      ✓      ✓      ✓     (world)
define-two-wrong          ✓      ✓      ✓      ✓      ✓      ✓     {}
define-self               ✓      ✓      ✓      ✓      ✓      ✓     {}
define-chain              ✓      ✓      ✓      ✓      ✓      ✓     {}
contract-broken           ·      ✓      ✓      ✓      ✓      ✓     (world)
impure                    ✓      ✓      ✓      ✓      ✓      ✓     {}
rebind                    ·      ·      ✓      ·      ·      ✓     (world affine)
rebind-via-let            ·      ·      ✓      ·      ·      ✓     (world affine)
rebind-via-call           ·      ·      ✓      ·      ·      ✓     (world affine)
both-arms                 ·      ✓      ·      ✓      ✓      ·     (world)
rebind-rewritten          ·      ·      ·      ·      ·      ·     never
my-let/gadt               ·      ·      ·      ✓      ·      ✓     (world refine)
my-let*/gadt              ·      ·      ·      ✓      ·      ✓     (refine)
my-let/leibniz            ·      ·      ·      ·      ·      ✓     (world rank2-fixed)
my-let*/leibniz           ·      ·      ·      ·      ·      ✓     (rank2-fixed)
my-let-empty              ·      ·      ·      ✓      ·      ✓     (world refine)
my-let*-later             ·      ·      ·      ✓      ·      ✓     (refine)
drops-binder              ·      ·      ·      ✓      ·      ✓     (refine)
binds-twice               ·      ·      ·      ·      ·      ✓     (world affine refine)
typed-let1                ✓      ✓      ✓      ✓      ✓      ✓     {}
poly-λ                    ✓      ✓      ✓      ✓      ✓      ✓     {}
sort-value                ·      ✓      ✓      ✓      ✓      ✓     (world)
sort-region               ·      ✓      ✓      ✓      ✓      ✓     (world)
with-region               ✓      ✓      ✓      ✓      ✓      ✓     {}
with-region-escapes       ✓      ✓      ✓      ✓      ✓      ✓     {}
scratch                   ·      ✓      ✓      ✓      ✓      ✓     (world)
scratch-escapes-use       ·      ✓      ✓      ✓      ✓      ✓     (world)
eff-λ                     ·      ✓      ✓      ✓      ✓      ✓     (world)
my-or3                    ·      ✓      ✓      ✓      ✓      ✓     (world)
my-or3-int-arm            ✓      ✓      ✓      ✓      ✓      ✓     {}
let1-3                    ✓      ✓      ✓      ✓      ✓      ✓     {}
let1-3-bool               ✓      ✓      ✓      ✓      ✓      ✓     {}
let1-3-wrong              ✓      ✓      ✓      ✓      ✓      ✓     {}
scratch3                  ·      ✓      ✓      ✓      ✓      ✓     (world)
with-region3-escapes      ·      ·      ·      ·      ✓      ✓     (world scoped)
poly-λ3                   ✓      ✓      ✓      ✓      ✓      ✓     {}
poly-λ3-int               ✓      ✓      ✓      ✓      ✓      ✓     {}
fold1                     ·      ·      ·      ✓      ·      ✓     (world refine)
fold1-var                 ·      ·      ·      ✓      ·      ✓     (world refine)
fold-wrong                ·      ·      ·      ✓      ·      ✓     (world refine)
unreachable-escapes       ·      ·      ·      ·      ·      ·     never
fold*                     ·      ·      ·      ✓      ·      ✓     (world refine)
inc                       ✓      ✓      ✓      ✓      ✓      ✓     {}
inc-shadowed              ✓      ✓      ✓      ✓      ✓      ✓     {}
inc-undefined             ✓      ✓      ✓      ✓      ✓      ✓     {}
my-if                     ✓      ✓      ✓      ✓      ✓      ✓     {}
my-if-bound-else          ✓      ✓      ✓      ✓      ✓      ✓     {}
let1-sr                   ✓      ✓      ✓      ✓      ✓      ✓     {}
let1-sr-wrong             ✓      ✓      ✓      ✓      ✓      ✓     {}
contract-sr               ·      ✓      ✓      ✓      ✓      ✓     (world)
my-or-sr                  ·      ✓      ✓      ✓      ✓      ✓     (world)
define-chain-sr           ✓      ✓      ✓      ✓      ✓      ✓     {}
inc-sr                    ✓      ✓      ✓      ✓      ✓      ✓     {}
my-if-sr                  ✓      ✓      ✓      ✓      ✓      ✓     {}
scratch-sr                ·      ✓      ✓      ✓      ✓      ✓     (world)
```

The columns:
- "today" is FX-26 as it is;
- "+w+scp" is `world` and `scoped`;
- "all" is every extension, with the fault fixed;
- the last column lists the least settings that agree.

What it shows:
- **Today, 28 of the 60 do as μFX does.** In the last column:

  | least settings | programs |
  |---|---|
  | none | 28 |
  | `world` | 14 |
  | `refine`, with or without `world` | 10 |
  | `world` and `affine` | 3 |
  | the arrow-kind fix, with or without `world` | 2 |
  | `world`, `affine` and `refine` | 1 |
  | `world` and `scoped` | 1 |
  | never | 2 |

  The 28 never put an operand's code under a template's binder and use
  no constant, or are refusals that need only the signature: `let1`,
  `define-chain`, `poly-λ`, `with-region`, `let1-3`, `poly-λ3`, `inc`,
  `my-if`, most of the `syntax-rules` ones.
- **`world` is the first extension**, and nearly every other row needs it.
  It covers two things: inclusion, to weaken an operand's code under a
  template's binder, and `empty`, the world of a constant. Without it,
  the template is not refused for what μFX refuses it for; it cannot be
  stated. `my-or` is refused because `(c-if (c-ref t) (c-ref t) b)` mixes
  code of `s1` and of `s`.
- **Affine binders catch rebinding (`rebind`, three ways), but refuse
  `both-arms`.** In μFX, an `if`'s arms in the code made are siblings, and
  each may bind `x`. In the library, `c-if` is a procedure, and its arms
  are a call's operands: affine typing counts `x` twice. A declared library
  needs a way to say a procedure's parameters are alternatives (linear
  logic's additive pair, `&`). FX-26 has nothing like it.
- **Affine binders also need borrowing.** `c-ref` names a binder without
  binding it, so its parameter is `(borrow (binder a b))`. Without that,
  `my-or`'s `(c-ref t)` and `(c-let t …)` would count `t` twice.
- **`rebind-rewritten` is never accepted.** μFX's wider `c-let` binds the
  use's binder in a world with the template's temporary, but never in one
  that already has the binder. That is a negative bound, "`r` not above
  `b`", which no `poly` bound says. Without it, the wider `c-let` would let
  rebinding through, as μFX's own random tests found.
- **Clause lists need refinement, either way.** `my-let` and `my-let*` check
  and run, 5 and 6, either by a GADT's `tagcase` (`refine`) or by the
  eliminator's Leibniz equality (the fault fixed). The Leibniz way is the
  longer template: each use of the equality is a `proj` at a `dlambda`.
  `my-let*` needs no `world`, as each init is in its own clause's world.
- **Templates are longer.** `fresh` takes a `poly` argument, so it is always
  `(proj fresh s (code s) pure)`: inference stops there, as
  `conditions.md` says of rank 2. The recursion is `(proj (fix …) s)`. μFX
  has neither.
- **Layer 3 needs less than Layer 2.**
  - `let1` typed and polymorphic in its operands' types (`let1-3`), and
    `poly-λ` typed (`poly-λ3`), work today.
  - Typed `my-or` and `scratch` need only `world`.
  - Object types are FX-26's own types: `(tvar w)` is a family applied to
    a world, and a `Λ`'s type is a `poly` made by a `dlambda`.
  - But `t-Λ` cannot infer that `dlambda` (first-order inference), so the
    template says it: `(proj t-Λ s s1 (dlambda ((x type)) (subr pure (x)
    x)))`.
- **`scoped` is needed once:** for a signature that names a region of the
  use's binder in its result (`with-region3-escapes`). A template's own
  region is kept in by rank 2, with no extension.
- **Code taken apart needs `refine`.** `fold1`, `fold-wrong` and `fold*` take
  typed code apart by a GADT's `tagcase`. The `plus` arm refines τ to
  `int`, and `fold*` recurs at the `app` arm's existential type. No
  Leibniz version was written. It would be `my-let/leibniz`'s shape, with
  six casts in `fold*`.
- **A GADT's covariant indices must be its constructors' binders.** Typed
  code is covariant in its world and its effect. If a literal were
  `(tcode empty int pure)`, an arm on `(tcode s int io)` would unify `pure`
  with `io`, find it impossible, and skip the arm though a literal reaches
  it. So each constructor is polymorphic in the world and the effect:
  `(tlit ((w world) (e effect)) (int) => (tcode w int e))`. This is E8's
  rule, met in practice: refine only invariant indices.
- **An unreachable arm is not checked (`unreachable-escapes`, never).** N4,
  as `gadts.md` plans it, skips an arm whose equations cannot hold. μFX
  checks such an arm for scoping (`GADTS.md`, entry 11), so that an
  accepted template is well-scoped for any operands. With N4 alone, a
  template's own binder may escape in dead code. The expansion is still
  checked, so an ill-typed operand reaching the arm is refused there.
- **Evidence and keywords need nothing.** `has` is a `(code w)` parameter
  the expander fills, and `kw` is a `unit`. Both are checked as such.
- **`syntax-rules` elaborates to the library and agrees wherever the
  library does.** Its templates' own binders become
  `(proj fresh …)` with a `plambda`, written by the elaborator.
- **Messages get worse.** `my-or3-int-arm`'s `if` with an `int` arm is
  reported as "`u` cannot be inferred … Use `proj`": the `if` cannot be
  typed, so `t-let`'s result type is never learnt. μFX says the transformer
  is not the type it says.

## Herman and Wand, in FX-26 as it is

The user, 2026-12-17: "All I'm trying to do is figure out if we can reach
what Herman and Wand (and I guess Adams) define as the key criteria for
correct expansion within a direct embedding into our existing type
system, or a small extension thereof." And: "I had thought one could
confirm it of a definition prior to expansion."

**What Herman and Wand prove** ("A Theory of Hygienic Macros", ESOP 2008,
`~/Dev/LangPlay/papers/`):
- A macro's binding structure is part of its interface, written as a
  shape type.
- §4: the type checker confirms "that each macro definition conforms to
  its specification and that each use of a macro conforms to its
  interface". This happens before expansion.
- Theorem 4, type soundness: a well-typed program expands to a fully
  expanded, well-typed one.
- Theorem 6, hygiene: if `⊢ e₀ : expr` and `e₀ =α e₀′`, their full
  expansions are α-equivalent.

So both well-formedness and α-respect are guaranteed of a checked
definition, for every conforming use. Their α-equivalence of a program
with macros is defined by the shapes, so it needs no expansion. Adams
("Towards the Essence of Hygiene", POPL 2015, from memory) instead reads
the input's binding structure off the expansion, so his criterion needs
no declared shapes.

**How the model's design meets it.** Two parts do the work:
- **The expander renames every binder of the use apart, by the
  signature**, and makes the template's own binders fresh. This does
  Herman and Wand's variable conventions (`hygienic`, `transparent`): no
  name can be captured.
- **The template check (worlds) makes every use's output well-formed.**
  This is their Theorem 4.

Together they give Theorem 6, checked at the definition.

Measured on μFX's expander (`racket alpha.rkt`) with random templates
used twice under α-variant names: every well-scoped output was α-equivalent to its twin,
150 of 150. That includes 81 templates the checker refuses: the renaming
alone stops capture. The check's remaining job is well-formedness.

**Why the renaming gives α-respect: a sketch.** Take two uses that are
α-equivalent by the signature's binding structure.
1. The expander maps the use's binders one to one onto fresh names, and
   resolves each reference in an operand by the signature's shape. So the
   transformer is given the same values in both, up to a bijection π on
   those fresh names. The alternative a choice among shapes takes is
   decided by the number of operands, by which places hold identifiers,
   and by keywords compared by binding. None of these changes under
   α-renaming.
2. The transformer is pure, but for `gensym`, whose choices are fresh
   names too. Its only operation on names is equality, which π preserves.
   So its output for the second use is π applied to its output for the
   first, up to the fresh names `gensym` chose.
3. Every other name in the output is the same in both. A name of the
   definition site is resolved the same way, and outer names were renamed
   by the enclosing expansion.

So the outputs differ by a renaming of fresh names, and are α-equivalent
wherever they are well-formed.

The assumption that matters is step 2: **a template may observe a name by
equality and no other way.** That is a property of what the library's
binder type exports, not of the type system. In FX-26 it would fail if a
binder could reach:
- `symbol->string`, or printing;
- `symbol-hash`, or anything that orders by it, such as a table keyed by
  binders and walked in order;
- `data->bytes`.

Checking that is the library's obligation when it is written; a model
cannot. The random measurement above only confirms that the model was
built to this argument.

**The model is looser than their checker.** Their rule T-PBody wants a
body under exactly its declared pattern binders, in order. Their shadow
restriction (§4.1, the aliasing of `(K x x)`) forbids naming a pattern
binder past another one. Both stand in for renaming, which their
expansion does not do per binder. With renaming apart:
- an operand may sit under binders it was not declared under (weakening);
- `(K x x)` expands as intended, the two `x`s renamed separately;
- binding a binder twice is no hygiene matter (see above, on bind-once).

Their `K′` rewrite, with a temporary, is `rebind-rewritten`.

**In FX-26 as it is**, the definition-time check needs no extension.
The ingredients:
- worlds as phantom `type`s;
- a library of sealed generative types (`code`, `binder`, `rib`);
- `weaken`, given the binder linking two worlds, in place of inclusion;
- a coercion handed to an arm, in place of refinement;
- `fresh` by rank 2.

`fx26-probes/hygiene-*.fx`, run in both checkers:
- `hygiene-my-or.fx` checks and runs to `(5 7)`. The `7` is a use whose
  operand names `t`, given its own `t`, not the template's.
- `hygiene-my-or-escapes.fx`, the template's own binder escaping, is
  refused at the definition: "a (code s) is expected here, and this is a
  (code s1)".
- `hygiene-my-or-unweakened.fx`, the use's code put under the template's
  binder without `weaken`, is refused at the definition.
- `hygiene-my-let.fx`, a parallel `let` of any number of clauses, one
  recursive template, checks and runs to 5.

What it costs, against μFX or the extensions:
- **`weaken` calls** where μFX has inclusion. The `world` extension removes
  them.
- **Coercions in arms** where μFX refines. N4 removes them.
- **Effects to write.** A callback's effect lists every global its calls
  read, the library's own included (`define-effect cb …`). That is
  FX-26's bookkeeping, as `conditions.md` found.
- **`gensym`.** Making a name is FX-26's `gensym` effect, so a template
  with its own binders is not `pure`. The criterion needs expansion to be
  deterministic only up to α, which `gensym` is.
- **`spin`.** `my-let`'s recursion goes through the eliminator's callback,
  and FX-26 cannot see it end. Herman and Wand's theorem is conditional on
  expansion ending too.
- **Sealing.** The probes keep the conversions at top level, in reach. A
  library would keep them in a module, which is what makes the
  coercions sound.

## What this says about the "standard term type" question

**Declared by users.** Written directly, the model's term types need, in
order of size:
- a kind `world`;
- bounded world variables;
- a scoped-index rule;
- affine binders.

Everything else is FX-26 as it is, with rank-2 callbacks and Leibniz
casts where N4 would be more convenient. The affine binders are the one
large piece, and they are what the user's bind-once rule costs, whichever
way the term types come.

**Built in.** The checker special-cases these types, as the model does
and as size refinement already is for `nlist`. Then none of the four is
user-visible, and N4 is not needed at all. Affinity is then a rule on
one built-in family, not a type system feature.

**Ordering.** Built in first, then declared once the four extensions and
refinement exist, changes no template's meaning: the declared types would
say what the built-in ones do. The reverse order costs the four
extensions up front.

## What was run, and what was not

`fx26-probes/` holds FX-26 programs for the entries that rest on what
FX-26 has. Each was run with `fixpt check`, so both checkers, and
`fixpt eval`, at main's 7aacd692, with worlds as phantom `type`s:

| program | entry | result |
|---|---|---|
| `fresh-ok.fx` | 5, 6, 13 | checks; runs to 7 |
| `fresh-escape.fx` | 5 | refused: "a (code s) is expected here, and this is a (code w)" |
| `lemma-forget.fx` | 14 | checks; runs to 9, a `tcode` passed as `code` |
| `rank2-type.fx` | 7 | checks; runs to 5 |
| `rank2-arrow.fx` | 7, 12 | refused (above) |
| `leibniz-wrapped.fx` | 7, 12 | refused (above) |
| `hygiene-lib.fx` | Herman and Wand | the library alone; checks |
| `hygiene-my-or.fx` | Herman and Wand | checks; runs to (5 7) |
| `hygiene-my-or-escapes.fx` | Herman and Wand | refused: "a (code s) is expected here, and this is a (code s1)" |
| `hygiene-my-or-unweakened.fx` | Herman and Wand | refused: "a (code s1) is expected here, and this is a (code s)" |
| `hygiene-my-let.fx` | Herman and Wand | checks; runs to 5 |

Not run, only read from `docs/fx26.md`:
- **2, 8, 10, 15–18.**
- **Bounded world variables (4):** whether FX-26's bounds would carry over
  to a new kind as easily as to effects. The effect bounds are sets;
  worlds are a preorder.
- **Variance (3):** whether allowing `+` on a non-type parameter is the
  only change `define-generative`'s variance check needs.
