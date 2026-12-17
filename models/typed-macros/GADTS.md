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

## Expected, not met yet

**7. Refinement on the sort.** A template that takes a description apart,
for instance to print a record's fields by their types, would learn
`σ = ty` in `d-box`'s arm. That is entry 1 over a closed kind, which is
easier than over types.

**8. An index that is itself scoped syntax.** Layer 3 is code indexed by
its type as well, `(code W D)`, where `D` names variables of `W`. A
template wrapping `letregion` returns code whose type must not name the
region it bound. With `D` a description of a world, that is the check
`fresh` already makes, that a world may not escape. Then the region
escape that Layer 2 finds only in the expansion (`scratch-escapes` in
`examples.rkt`) would be found at the definition. The index is no longer
a type or an abstract world, but a type-level term with binders in it.
The plan has nothing on this, and it is the case most likely to force the
issue.
