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
| 7 | Clause lists: the empty arm learns `W1 = W2` | no refinement (N4). Leibniz equality: the kind exists, but a parameter of `poly` type over an arrow-kinded binder is refused (run: `rank2-arrow.fx`) | **N4**, or **a fix**: rank 2 over arrow kinds, then casts by hand |
| 8 | Polymorphic recursion at a world, a type | at a type said | nothing |
| 9 | Binding once (affine binders) | no affine or linear types | **large**: an affine discipline, at least for binders |
| 10 | Layer 3: object types as indices, `(tvar w)`, `dall`, `inst`, effect join | `dlambda` and beta, `maxeff`, an abstract `(=> (world) type)` | nothing, given 3 |
| 11 | Layer 3: an index scoped by another, `D` of `W`'s names | kinds are not indexed | **medium**: a well-formedness rule, or indexed kinds |
| 12 | `code-case`: an arm learns `τ = int` | none (N4) | as 7 |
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

Not run, only read from `docs/fx26.md`:
- **2, 8, 10, 15–18.**
- **Bounded world variables (4):** whether FX-26's bounds would carry over
  to a new kind as easily as to effects. The effect bounds are sets;
  worlds are a preorder.
- **Variance (3):** whether allowing `+` on a non-type parameter is the
  only change `define-generative`'s variance check needs.
