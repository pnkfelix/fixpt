# What the model asks of GADTs

The user, 2026-12-17: "keep track of the GADT characteristics you
encounter. Maybe this will force that issue." The model builds in each of
these for its own types, where FX-26 would need them from a general
mechanism or as built-in term types (the request's "standard term type"
question, bridge item 1). `docs/research/gadts.md` is the plan they are
compared against; its decisions are cited as G1–G7.

Each entry says where the model met it, what it builds in, and whether the
plan covers it.

## Met

**1. Refinement by an equation on an index.** `rib-case`'s empty arm
learns `W1 = W2`: clauses from `W1` to `W2` with none in them mean the
two worlds are one (`fx.rkt`, `refine`). `my-let`'s empty case returns the
body, of `W2`, where `(code W1)` is wanted, and checks only because of it.
- Built in: the equation is substituted in Γ and in the type wanted.
- Plan: G4's "refinement: a `tagcase` arm checks with the equalities its
  constructor states". Covered, for type variables. Here the index is a
  world, not a type (entry 4).
- Without it: the request's model stores an identity coercion in the
  constructor, sound only while the constructors are sealed.

**2. Polymorphic recursion at the index.** `my-let`'s helper is
`(fix (go (all (a world) …)) …)`, called at the clause's new world `w`
each time round.
- Built in: `fix` at a type said.
- Plan: E6 (`nest-polyrec.fx`); FX-26 has it today where the type is
  written. Covered.

**3. An existential in a constructor.** A non-empty clause list from `W1`
to `W2` is a binder from `W1` to some `w`, an init, and the rest from `w`
to `W2`. `w` is existential: the arm gets it fresh, and it may not leave
the arm (`rib-case`'s last premise).
- Built in: the cons arm's `x_w`.
- Plan: G4, "existentials in variants"; E4. Covered, including "may not
  leave its arm, as a `letregion`'s region may not".

**4. Indices that are not types.** Worlds are an index kind of their own:
abstract, with no constructors but `empty`, and ordered. A second index
kind arrived with descriptions: `(binder σ W1 W2)` and `(desc σ W)` carry a
sort `σ ∈ {val, ty, rgn, eff}`, a closed enumeration.
- Built in: kinds `world` (and, in the grammar only, `σ`).
- Plan: G5 makes sizes "their own sort, with a decision procedure of
  their own". The precedent fits worlds: their procedure is inclusion
  (entry 5). Sorts are a closed set of constants, like promoted data
  constructors in Haskell's DataKinds. Not in the plan.

**5. Facts about indices beyond equality, with values as evidence.**
`W1 ⊆ W2` holds when Γ has a binder from `W1` to `W2`, or clauses through
it. The inclusion is not declared; holding the binder is the proof
(`incl?`). Code is covariant in its world by it, and that is weakening.
- Built in: `incl?` and `sub?`'s code rule.
- Plan: G3's lemmas are "existence in scope is the proof", the same shape.
  But G2 makes indices invariant by default, and a covariant one needs
  Scherer and Rémy's upward closure (E8). `code`'s world is covariant and
  is never refined (Layer 2 takes no code apart); `rib`'s worlds are
  refined, and the model keeps them invariant. So the model is consistent
  with E8, by keeping the covariant index and the refined ones apart. Not
  in the plan as such: an index ordered by evidence in scope.

**6. Constructors at a fixed index.** `d-int` is a `(desc ty empty)`,
`d-pure` a `(desc eff empty)`, and `d-box` takes a `rgn` and a `ty`.
Templates only build descriptions, never take them apart, so no
refinement on `σ` was needed.
- Built in: typing rules per constructor.
- Plan: G4's "constructors with their own result types". For building
  alone, phantom indices with sealed constructors would do (E7 explains
  why they are then transparent unless nominal, G1).

**7. An index that is itself scoped syntax** (Layer 3). Code is
`(tcode W D E)`: of world `W`, of object type `D`, of effect at most `E`.
`D` is type-level data: `int`, `(box R D)`, `(-> (D) E D)`,
`(dall W D)`, and variables named by the world their binder made,
`(tvar W)`. It has a binder (`dall`), and it is scoped: `D` must name only
`W`'s worlds. A region's escape is then a world's (`scratch3-escapes` is
refused at its definition, where at Layer 2 each use failed).
- Built in: grammar `D`, `wf-desc?`, `desc-in?`.
- Plan: nothing. Indices in G4 are types. Here an index is a term of a
  datatype with binders, promoted to the type level, whose scoping is
  checked as the index's well-formedness.

**8. A kind indexed by an index.** A signature is polymorphic in an
operand's type with `(all (τ (dty s)) …)`: τ ranges over descriptions of
`s`'s names. The kind names a world bound before it, and is weakened
along inclusion (a `(dty s)` is usable in `s1`).
- Built in: kind `(dty W)`.
- Plan: nothing; FX-26's kinds are not indexed.

**9. Functions on indices.** The result's index is computed from the
operands': `c-inst` substitutes a description for a variable,
`D[w := A]`, and every constructor joins effects. Matching such a result
against a signature needs the computation done at the type level.
- Built in: `subst-desc`, `join-eff`, in the rules.
- Plan: nothing. In GHC terms, these are type families.

**10. An index forgotten is an existential.** Layer 2's `(code W)` is
Layer 3's `(tcode W D E)` with `D` and `E` hidden, `∃D E. (tcode W D E)`.
The model makes it a subtype, and each constructor falls back to it when
its typed parts disagree. So Layer 2 and Layer 3 are one term type, not
two.
- Built in: `sub?`, and each rule's fallback.
- Plan: G4's existentials would give the packing; the implicit subtyping
  is the model's.

**11. Refinement on taking typed code apart.** `code-case` on code of
type τ: the `plus` arm learns `τ = int`, `less`'s `τ = bool`, and the
literals' arms the same. `fold1` folds `(+ 1 2)` to `3`, and returns a
literal where code of τ is wanted, which checks only by the refinement.
In a scratch copy with the refinement switched off, `fold1` and `fold*`
are refused. This is the plan's E1, the typed evaluator, with a world as
well.
- Built in: `refine-desc` and `arm-env` in `fx.rkt`.
- Plan: G4, covered for the equation itself. Three things beyond it:
  - **The equation is on a description variable**, an index of entry 7's
    kind, and `(tvar W)` is rigid: an arm needing `(tvar W) = int` cannot
    be reached.
  - **An arm that cannot be reached is still checked, for scoping.** GADT
    checkers usually skip such an arm. Here it is checked against the
    wanted type with the object type forgotten (entry 10). So an accepted
    template is well-scoped whatever its operands are, and well-typed when
    they are (`unreachable-escapes` is refused).
  - **The `app` arm's argument type is existential** (entry 3, at a
    description), and `fold*` recurs at it: polymorphic recursion
    (entry 2) at `int`, `bool`, τ, `(-> (σ) io τ)` and σ.
- Refined indices are invariant: `tcode`'s `D` is compared by equality.
  Its effect index is covariant and never refined. That is G2 and E8's
  rule, kept.

**14. Evidence indexed by a name.** `(has W x)` is indexed by a world and
by an identifier, and its one value is the name `x` resolves to at the
definition. It is a singleton type whose index is a name. Nothing is
refined by it; it is entry 5's kind of evidence (a value in scope that
proves something about worlds), for a name instead of a binder.
- Built in: the type and `c-name`.
- Plan: nothing on names as indices.

## Expected, not met yet

**12. Taking a binding form apart.** A `let` arm would hand the template
the operand's binder, its init and its body, with an existential world
and an existential type for the init (entries 3 and 7). But the binder is
already bound, inside the scrutinee. A template that keeps the scrutinee
and binds the binder again around it rebinds on a path. Binding once is
then about code values, not only binders: the scrutinee would have to be
consumed by the case. That is linearity of code, the "lollipop arrows"
the request names. Not modelled.

**13. Refinement on the sort.** A template that takes a description apart,
for instance to print a record's fields by their types, would learn
`σ = ty` in `d-box`'s arm. That is entry 1 over a closed kind, which is
easier than over types.
