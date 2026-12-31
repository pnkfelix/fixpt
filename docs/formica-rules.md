# The rules of Formica

What Formica's kernel must do, as numbered rules, for every stage. The design
and its reasons are in `docs/research/formica.md`; this file is what both
kernels, the Rust one and the FX-26 one, are written from. **No kernel exists
yet, so no rule here has been run.**

- **A rule's number stands in both sources beside its code**, and in a test
  that names it. Numbers are never reused; a new rule takes the next one.
- **When the kernels disagree, the rules settle it.** Where they do not, the
  rules are mended first (`research/formica.md`, §9).
- `← T4.1` names the row of AnTT's theory that a rule restates: `theory.md`,
  `theory-data.md`, `theory-universe.md` and `theory-index.md` in
  `antt/docs/kernel/` of `anthropics/rattle` at `3237c1496` (Apache-2.0).
  `← ours` marks what AnTT does not say, or says otherwise; §15 lists those.
- `[Kind]` is the refusal when a premise fails.

**Notation.** `G` is a context. `T[r/i]` puts `r` for `i` in `T`, renaming
binders so that nothing is captured. `x …` is a row, perhaps empty; `x_k` its
`k`-th member; `x_<k` those before it. `G, phi |- …` is a judgment under an
assumed cofibration (CF.10). `bottom` is `#f`, `top` is `#t`. In §9 to §12,
`com` is written for its expansion (KA.4).

## 1. Terms and items

**Kernel terms.** This replaces the grammar of `research/formica.md`, §3; what
changed is in §15.

```
level  ::= n | a | (+ level n) | (max level level …)
dim    ::= 0 | 1 | i
cof    ::= (= dim dim) | (and cof …) | (or cof …) | #t | #f | a

binder ::= (x : T) | (i : dim) | (a : cof) | (holds cof)
bound  ::= x | (i : dim) | (a : cof) | (holds cof)

T, t, u ::=
    x | (the T t) | (let ((x : T t)) u)
  | (Type level)
  | (-> (binder binder …) T) | (lambda (bound bound …) t) | (t arg arg …)
  | (productof part …) | (product (f t) …) | (extract t f)
  | (ext (i i …) T (cof u) …) | (cube (i i …) t) | (at t dim dim …)
  | (sub T (cof u) …) | (in-sub t) | (out-sub t)
  | (system (cof t) …)
  | (coe dim dim (i) T t)
  | (hcom dim dim T ((cof (j) t) …) u)
  | c | (inst c level …)
  | (c t …)                                      ; a point constructor, all its fields
  | (eliminator X level …)
  | (fcoe dim dim (i) T t) | (tcoe dim dim (i) T (t …) t)
  | (V dim T T t) | (vin dim T T t t t) | (vproj dim T T t t)
  | (box dim dim T ((cof (j) T t) …) t) | (cap dim dim T ((cof (j) T) …) t)

arg    ::= t | dim | cof | holds
part   ::= (f T) | (f x T)                       ; f a name or a number
```

**Items**, in order, each naming only earlier ones:

```
(define (c a …) T t)
(axiom  (c a …) T)
(record (R a …) ((p : T) …) (Type level) part …)
(data   (X a …) ((p : T) …) ((q : T) …) (Type level) con …)
(data-group (a …) ((p : T) …) (Type level) ((X (q : T) …) …) con …)

con    ::= (c field … (i : dim) … (target t …) (cof t) …)     ; or no target: TM.9
field  ::= (x : T)
```

- **TM.1** Rows abbreviate nesting. `(-> (b1 b2 …) T)` is `(-> (b1) (-> (b2 …)
  T))`; `lambda`, `cube` and application likewise. `ext`, `at`, `productof`
  and `product` do not nest: `(ext (i j) T)` has arity 2, and is not
  `(ext (i) (ext (j) T))`. ← section 8, P1, P4
- **TM.2** Terms are compared up to the names of bound variables. The names of
  a product's fields are not bound variables: they are part of its type.
  ← F6, P3
- **TM.3** A field `(f x T)` is called `x` in the types of the later fields.
  `x` is a bound variable like any other, and no part of the type. The short
  `(f T)` calls it `f`, or by nothing if `f` is a number. ← P3, M1; `x` is ours
- **TM.4** A field may be named by a number, as in FX-26. ← ours, after AnTT's
  positional records
- **TM.5** `holds` is the one proof of whatever cofibration holds. It stands
  only as an argument: `(u holds)`. `(holds phi)` binds no name. ← C2, J0.p
- **TM.6** A binder named `_` binds nothing. ← ours (AnTT's text has the same)
- **TM.7** The nearest binding of a name is meant: variables, then items. The
  words of the grammar are never names. ← ours
- **TM.8** Between `(data …)`'s parentheses, `X` alone means `X` at the
  declaration's own level parameters and parameters, wherever it stands; so
  does an earlier path constructor `c`. Outside them both take these as
  arguments. ← S4, S5, B2, B3, B5
- **TM.9** In a `data-group`, a target is `(target X t …)`, and it names the
  type that the constructor belongs to. `(data …)` is a group of one; where its
  type has no index, `(target)` may be left out. ← 17.1
- **TM.10** Fields precede dimensions `[InvalidSignature]`. A constructor with no dimension is a
  *point constructor*, one with any is a *path constructor*. ← 17.1
- **TM.11** Abbreviations, expanded before the kernel sees them:

  | written | stands for |
  | --- | --- |
  | `(path-over (i) T a b)` | `(ext (i) T ((= i 0) a) ((= i 1) b))` |
  | `(path T a b)` | the same, `i` new |
  | `(com r s (i) T ((phi (j) t) …) u)` | KA.4 |
  | `(elim X (l …) (p …) (m …) (q …) (e …) t)` | `((eliminator X l …) p … m … q … e … t)` |

  ← P4, H3, N7

**The prelude.** Three definitions stand before every program. ← EQ1, EQ2, EQ3

```scheme
(define (fiber l)
  (-> ((A : (Type l)) (B : (Type l)) (f : (-> ((_ : A)) B)) (b : B)) (Type l))
  (lambda (A B f b) (productof (0 a A) (1 (path B (f a) b)))))
(define (is-contr l) (-> ((C : (Type l))) (Type l))
  (lambda (C) (productof (0 a C) (1 (-> ((c : C)) (path C c a))))))
(define (equiv l) (-> ((A : (Type l)) (B : (Type l))) (Type l))
  (lambda (A B)
    (productof (0 f (-> ((_ : A)) B))
               (1 (-> ((b : B)) ((inst is-contr l) ((inst fiber l) A B f b)))))))
```

## 2. The walk

Before anything in an item is typed, the whole item is walked, faces that
cannot hold included. For text under such a face this is the only test (CF.12).

- **WK.1** Each place asks for one class of text. Other text is refused
  `[IllSorted]`. ← `raw-terms.md`, sections 1 to 3

  | class | what may stand there |
  | --- | --- |
  | dimension | `0`, `1`, a dimension variable |
  | cofibration | the grammar's `cof`, a cofibration variable |
  | term | a term variable, and every form of §1 but those of the next row |
  | type | a term, or a *pretype by its shape*: `(-> (b) T)` with `b` not `(x : T')` of a term `T'`, or `T` not a term; `(sub …)`; a `system` or `let` of types |
  | argument | a term, a dimension, a cofibration, `holds` |

- **WK.2** The places. *Type*: a binder's type; what `->` gives; the type in
  `the` and `let`; what `sub` is over; the type of a `define` or `axiom`; and a
  `system`'s parts and a `let`'s body, where the form itself stands at a type.
  *Term*: everywhere else that §1 writes `T`, `t` or `u`. So `(coe 0 1 (i) (sub
  T) t)` is `[IllSorted]`, and is never typed. ← `raw-terms.md`, section 3
- **WK.3** `dim`, `cof` and `(holds phi)` stand only as a binder's sort: not as
  what `->` gives, not in `the`, `let` or a field. `[IllSorted]` ← D3, L4
- **WK.4** A variable has the class of its binder, and stands only where that
  class may. A bare `x` in `lambda`, `let`, a field and a parameter is a term;
  the variables of `ext`, `cube`, `coe`, `fcoe`, `tcoe` and of a tube are
  dimensions. ← J9.v1 to J9.v3
- **WK.5** Every name is bound, and every constant was declared earlier.
  `[UnboundName]` ← J9.v1, Δ1.1
- **WK.6** A constant stands at as many levels as it has level parameters: with
  none it is written `c`, else `(inst c level …)`. An `eliminator` takes one
  more, last. `[LevelArity]` ← R8
- **WK.7** Each level parameter used is one of the item's `[UnboundName]`, and a
  number written as a level is at most 2^24 `[LevelTooLarge]`. A level the
  kernel computes may be larger, and is exact. ← section 5
- **WK.8** A point constructor stands at exactly its fields, `(c t …)`, or `c`
  when it has none. `[ConstructorArity]` ← N2
- **WK.9** A form whose stage is not built is `[Unsupported]` (§14), said after
  the rest of the item has passed the walk. ← ours

## 3. Levels

- **LV.1** Two levels are equal when they agree at every assignment of naturals
  to the parameters. ← T5.2
- **LV.2** The normal form is `max(n, a1+n1, …)`: each parameter once with its
  largest offset, in the order the item declares them, and `n` at least every
  `nk`. Two levels are equal exactly when their normal forms are the same. So
  `(max 1 (+ a 1))` is `(+ a 1)`. ← T5.2
- **LV.3** `(+ level n)` adds `n` to every part; `(max …)` joins. ← T5.1, T5.3
- **LV.4** `l <= m` when `max(l, m) = m`. ← T5.4
- **LV.5** Putting levels for parameters replaces `a + n` by `level + n`, and
  normalizes. ← T5.5
- **LV.6** An item is checked once, its level parameters standing for
  themselves. They are distinct names. `[DuplicateDefinition]` ← T5.6

## 4. Dimensions and cofibrations

**What is assumed** is always one consistent conjunction: a partition of the
dimensions, `0` and `1` in different blocks, and a set of cofibration
variables. Below, `H` is that assumption. The code should not suppose that
variables and equations are the only atoms there will ever be (proposition
symbols: §15).

- **CF.1** `r` and `s` are equal under `H` when they are in one block. ← C4.2,
  J0.4a
- **CF.2** `H |- (= r s)` when `r` and `s` are equal under `H`. ← C4.1, J0.4b
- **CF.3** `H |- a` when `a` is in `H`'s set. ← J0.1
- **CF.4** `H |- #t`. Never `H |- #f`, for `H` is consistent. ← C8, J0.2b
- **CF.5** `H |- (and phi …)` when `H` entails every `phi`. `(and)` is `#t`.
  ← C6.1, J0.5
- **CF.6** `H |- (or phi …)` when `H` entails *some one* `phi`. `(or)` is `#f`.
  This is complete because `H` is a consistent conjunction. ← C7, J0.6, K4
- **CF.7** *Clauses.* The clauses of `phi` under `H`: put `phi` in disjunctive
  normal form, `and` over `or`, left to right; join each clause's atoms to `H`
  in turn; drop a clause that puts `0` and `1` in one block. If some clause
  adds nothing to `H`, the clauses are that one alone, and it is `H`. Else drop
  a clause when another entails it, the earlier of two equal ones staying.
  ← R3, J0.c5
- **CF.8** `phi` and `psi` are equal under `H` when each clause of `phi` entails
  `psi`, and each of `psi` entails `phi`. ← C3
- **CF.9** `(forall i phi)`, an operation and not a term. `#t`, `#f` and
  variables are kept; it goes through `and` and `or`; `(= r s)` becomes `#t`
  when `r` and `s` are one and the same, `#f` when just one is `i`, and is kept
  otherwise. `i` is bound at that point, so nothing assumed speaks of it.
  ← C5, 16.2
- **CF.10** *Assuming.* `G, phi |- J` holds when `J` holds under each clause of
  `phi`, taken in order. The first that fails gives the refusal. With no clause
  it holds, and `J` is not looked at. ← J0.7a, J0.7b, R3
- **CF.11** A cofibration variable `(a : cof)` may be assumed in part of a
  derivation like any atom, and any cofibration may be put for it. ← J0.c4, C1
- **CF.12** So text under a cofibration that cannot hold is held to the walk
  alone, is never typed, and **must never be evaluated**. ← R3, "No visit"

## 5. Contexts and the judgments

- **CX.1** A context is a list of `x : T`, `x : T = t` (a `let`), `i : dim`,
  `a : cof` and assumed cofibrations. ← J0.c1 to J0.c5, Δ2
- **CX.2** The judgments. Terms and types have passed the walk.

  | judgment | says |
  | --- | --- |
  | `G \|- T sort s` | `T` is a type at a level, `s = type l`, or a pretype, `s = pre` |
  | `G \|- t => T` | `t` has type `T`, which is found |
  | `G \|- t <= T` | `t` has type `T`, which is given |
  | `G \|- T = U` | two types or pretypes are equal |
  | `G \|- t = u : T` | two terms of `T` are equal |

  ← section 6, R2, 9.1
- **CX.3** Premises are tried in the order written, left to right, and the first
  that fails is the refusal. Its *place* is the smallest term the failing
  premise is about: what is checked, or in an equation the left side. ← ours
- **CX.4** An equation is asked only of sides that are already typed. ← section
  6, "Presuppositions"
- **CX.5** `G |- phi` for a cofibration is §4's, `H` being what `G` assumes.

**Sorts.** `T` is put in a sort by the first of these that fits.

- **SO.1** `(-> ((x : A)) B)`: `A sort s1`, then `B sort s2` under `x : A`. It
  is `type max(l1, l2)` if both are types, else `pre`. ← P1.f, J2.f, F3
- **SO.2** `(-> ((i : dim)) B)`, `(-> ((a : cof)) B)`: `B` has a sort under the
  binder; the result is `pre`. ← J3.f, J4.f, P2
- **SO.3** `(-> ((holds phi)) B)`: `B` has a sort under `phi` (CF.10); the result
  is `pre`. ← J5.f
- **SO.4** `(sub T (phi u) …)`: `T` has a sort; the faces are typed as
  a `system`'s, by premises 2 and 3 of TY.19, but need not cover. The result is `pre`. ← J6.f
- **SO.5** `(system (phi T) …)`: `G |- (or phi …)` `[CofibrationNotEntailed]`;
  each `T_k` has a sort under `phi_k`, the same in every clause that `phi_k` and
  the context leave, one level or all `pre` `[ExpectedType]`; and `T_k = T_l`
  under `(and phi_k phi_l)` for `l < k` `[BoundaryMismatch]`. The sort is
  theirs. ← X1-form, J7.f, L5
- **SO.6** `(let ((x : A t)) B)`: as TY.4, but `B` is put in a sort. ← Δ2.5
- **SO.7** Anything else: `T => U`, and `U` comes to `(Type l)` `[ExpectedType]`.
  The sort is `type l`. ← R2, T2

"`T` is a type at `l`" means `T sort type l`; if it is `pre`, or no type, the
refusal is `[ExpectedType]`, and `[NotKan]` in the type of a `coe` or `hcom`.

## 6. Typing

**Found.** `U comes to F` means that `U`, evaluated (§7), has the form `F`.

- **TY.1** A variable has the type its binder gives. ← J9.v1
- **TY.2** `c` or `(inst c l …)`, for a `define` or `axiom`: its type, the levels
  put for the parameters. ← Δ1.1
- **TY.3** `(the T t)`: `T` has a sort, `t <= T`; type `T`. ← Δ2.3
- **TY.4** `(let ((x : A t)) u)`: `A` has a sort, `t <= A`, and `u` is found, or
  checked where a type is given, under `x : A = t`; the type found is taken with
  `t` for `x`. ← Δ2.1
- **TY.5** `(Type l)` has type `(Type (+ l 1))`. ← T4.1
- **TY.6** `(-> ((x : A)) B)` that is `type l` has type `(Type l)`. One that is
  `pre` has no type: `[ExpectedType]`. ← P1.f
- **TY.7** `(t arg)`: `t => U`, and `U` comes to a `->` `[ExpectedFunction]`.
  ← P1.e, J2.e to J5.e

  | the binder | the argument | the type found |
  | --- | --- | --- |
  | `(x : A)` | `arg <= A` | `B[arg/x]` |
  | `(i : dim)` | a dimension `[ExpectedDimension]` | `B[arg/i]` |
  | `(a : cof)` | a cofibration `[ExpectedCofibration]` | `B[arg/a]` |
  | `(holds phi)` | `holds` `[ExpectedCofibration]`, and `G \|- phi` `[CofibrationNotEntailed]` | `B` |

  A dimension or cofibration where a term is wanted is `[ExpectedDimension]`.
- **TY.8** `(productof (f x T) …)`: the `f` differ `[InvalidRecordType]`; each
  `T_k` is a type at `l_k` under the earlier fields. Type `(Type (max l_1 …))`,
  `(Type 0)` for no field. ← P3.f
- **TY.9** `(extract t f)`: `t => U`, `U` comes to a product type or a record
  `[ExpectedRecord]` with a field `f` `[UnknownField]`. The type is `T_f` with
  `(extract t g)` for the `x` of each earlier field `g`. ← P3.e, Δ4a
- **TY.10** `(ext (i …) T (phi u) …)`, by premises: ← P4.f
  1. each `phi_k` mentions only `0`, `1` and the bound `i …`, no other variable
     of any kind, and some clause of it can hold, nothing being assumed
     `[ExtBoundaryScope]`;
  2. `T` is a type at `l` under `i …`;
  3. `u_k <= T` under `i …, phi_k`;
  4. `u_k = u_l : T` under `i …, (and phi_k phi_l)`, `l < k`
     `[BoundaryMismatch]`.

  Type `(Type l)`. The first premise is what lets the type have `coe`.
- **TY.11** `(at t r …)`: `t => U`, and `U` comes to an `ext` of as many
  dimensions as there are `r` `[ExpectedPath]`. Type `T[r/i …]`. ← P4.e
- **TY.12** `(out-sub t)`: `t => U`, and `U` comes to `(sub T …)`
  `[TypeMismatch]`. Type `T`. ← J6.e
- **TY.13** `(coe r s (i) T t)`: `T` is a type under `i` `[NotKan]`; `t <=
  T[r/i]`. Type `T[s/i]`. ← H2, H4.1
- **TY.14** `(hcom r s T ((phi (j) t) …) u)`, by premises: ← H1, H4.2, H6
  1. `T` is a type `[NotKan]`;
  2. `u <= T`;
  3. `t_k <= T` under `j, phi_k`;
  4. `t_k[r/j] = u : T` under `phi_k` `[BoundaryMismatch]`;
  5. `t_k = t_l : T` under `j, (and phi_k phi_l)`, `l < k` `[BoundaryMismatch]`.

  Type `T`. The `phi_k` may be any cofibrations, and none need hold. (`j` is
  bound in `t_k` alone, so no `phi_k` mentions it.)
- **TY.15** `cube`, `lambda`, `product`, `in-sub`, `system`, a point constructor,
  `vin` and `box` are only checked. Where a type must be found: `[CannotInfer]`.
  ← R4

**Checked.** `T` below is what the given type comes to.

- **TY.16** `(lambda (b) t)`: `T` is a `->` whose binder is of `b`'s class
  `[ExpectedFunction]`; for `(holds phi)`, `phi` equals the type's
  `[TypeMismatch]`; then `t <= B` under the binder, or under `phi`, the bound
  names made one. ← P1.i, J2.i to J5.i
- **TY.17** `(product (f t) …)`: `T` is a product type or a record
  `[ExpectedRecord]` with the same names in the same order `[FieldMismatch]`;
  each `t_k <= T_k` at the earlier `t`. ← P3.i, Δ4a
- **TY.18** `(cube (i) … t)`: `T` is an `ext` of arity `n`, and there are `n`
  nested unary `cube`s here `[ExpectedPath]`; `t <= T` under `i …`; and `t = u_k
  : T` under `i …, phi_k`, for each face `[BoundaryMismatch]`. ← P4.i
- **TY.19** `(system (phi t) …)` against any type or pretype `T`, by premises:
  ← L2.f, X1-elem
  1. `G |- (or phi …)` `[CofibrationNotEntailed]`;
  2. `t_k <= T` under `phi_k`;
  3. `t_k = t_l : T` under `(and phi_k phi_l)`, `l < k` `[BoundaryMismatch]`.
- **TY.20** `(in-sub t)`: `T` is `(sub A (phi u) …)` `[TypeMismatch]`; `t <= A`;
  `t = u_k : A` under `phi_k` `[BoundaryMismatch]`. ← J6.i
- **TY.21** `(let …)`: TY.4. Anything else is found: `t => U`, and `U = T`
  `[TypeMismatch]`. ← J8.1

Point constructors are DA.14; `eliminator`, path constructors, `fcoe` and `tcoe`
DA.13 to DA.18; `V`, `box` and theirs, §12.

## 7. Evaluation

These say what a term *is equal to* by computation, each as a step from left to
right. A kernel need not take the steps one by one, or in this order: it may
keep closures, share, or delay. It must give what they give. **To evaluate** is
to step until the outermost form is no longer the left side of any rule: *weak
head form*.

- **EV.1** Evaluation is under `H`, what is assumed. When `H` grows, or a
  dimension gets a value, a term that was finished may step again. ← C4.2, L2.1
- **EV.2** `((lambda (x) t) arg)` steps to `t[arg/x]`; for `(holds phi)`, to `t`.
  ← P1.β, J2.β to J5.β
- **EV.3** `(let ((x : A t)) u)` steps to `u[t/x]`, a `let`'s variable to its
  term, `(the T t)` to `t`. ← Δ2.2, Δ2.4
- **EV.4** A defined constant steps to its body at its levels. An axiom does not
  step. ← Δ1.2, Δ5
- **EV.5** `(extract (product (f t) …) f_k)` steps to `t_k`. ← P3.β
- **EV.6** `(at t r …)`: if some face of the `ext` that is `t`'s type holds at `r
  …`, it steps to the first such `u_k[r/i …]`, whatever `t` is. Else, for `t` a
  `cube`, to its body at `r …`. ← P4.e, P4.β
- **EV.7** `(out-sub t)`: if some face of the `sub` that is `t`'s type holds, it
  steps to the first such `u_k`. Else `(out-sub (in-sub t))` steps to `t`.
  ← J6.1, J6.β
- **EV.8** `(system (phi t) …)` steps to the first `t_k` whose `phi_k` holds.
  Some one does, wherever it was typed. If none does, the kernel is at fault: it
  stops, and accepts nothing. ← L2.1, X1-face
- **EV.9** `(coe r s (i) T t)` steps to `t` where `r` and `s` are equal. Else by
  what `T` comes to at a new `i` (§9). ← H5.1
- **EV.10** `(hcom r s T ((phi (j) t) …) u)` steps to `u` where `r` and `s` are
  equal; else to the first `t_k[s/j]` whose `phi_k` holds; else by what `T` comes
  to (§9). ← H5.2, H5.3
- **EV.11** What no rule steps is *stuck*: a variable, an axiom, or an
  elimination, `coe` or `hcom` whose principal part is stuck. A stuck term is
  finished under this `H` only (EV.1).
- **EV.12** *The type of a stuck term.* EV.6 and EV.7 need the type of `t` when
  `t` is stuck. It is found as in §6 from the type of the variable or axiom at
  its head, nothing being checked again; a kernel may keep it with the term. An
  end such as `(at p 0)` for a variable `p` steps by this. ← K0, R4

## 8. Equality

- **EQ.1** Types and terms are equal as §7's steps and the rules here say, and
  this is decided by comparing weak head forms, directed by the type. Two terms
  that are the same text are equal: a kernel may answer at once. It may also
  compare a constant's arguments before unfolding it, a yes being a yes and a no
  saying nothing. ← F6, J8
- **EQ.2** Under an assumption with several clauses, equal means equal under
  each. ← X1-ext, L2.3

**Terms at a type `T`**, by what `T` comes to:

- **EQ.3** `->`: apply both to a new variable, to a new dimension or cofibration
  variable, or to `holds` under each clause of `phi`; compare at `B`. ← P1.η,
  J2.η to J5.η
- **EQ.4** A product type or record: compare each field in turn, by `extract`.
  With no field, any two are equal. ← P3.η
- **EQ.5** `ext`: apply both to new dimensions by `at`, and compare at the
  family. ← P4.η
- **EQ.6** `sub`: compare the `out-sub`s at the type it is over. ← J6.η
- **EQ.7** `V`: EQ.26; a composite type: EQ.27.
- **EQ.8** A universe: compare as types.
- **EQ.9** A data type of a declaration with no constructor, and which has no
  index: any two are equal. ← E5
- **EQ.10** Another data type: the same point constructor with equal fields, each
  at its declared type; the same path constructor with equal fields and equal
  dimensions; two `hcom`s by EQ.21; two `fcoe`s with equal ends, lines equal at a
  new dimension, and equal arguments; or two stuck terms. ← N2, N3, F6, K10
- **EQ.11** A stuck type: two stuck terms.

**Types**, both in weak head form:

- **EQ.12** `(Type l)` and `(Type m)`: equal levels. ← T5.2
- **EQ.13** Two `->`: binders of one class; equal domains, or equal `phi` (CF.8);
  equal results under the binder, or under each clause of `phi`. ← P1, J8.c2 to
  J8.c5
- **EQ.14** Two product types: the same names in the same order, each type equal
  under the earlier fields. ← P3
- **EQ.15** Two `ext`: one arity; equal families at new `i …`; the joins of the
  faces equal (CF.8) there; and for each pair of faces, one from each side, the
  two `u` equal under both `phi`. ← P4.q
- **EQ.16** Two `sub`: equal types beneath; faces as EQ.15's. ← J8.d
- **EQ.17** Two of one data type, or of one record: equal levels, then arguments
  each at its declared type. Two different ones are never equal. ← K9, D10
- **EQ.18** Two `V`: EQ.24; two composites: EQ.25. Two stuck types: as stuck
  terms.

**Stuck terms**: equal when they are built alike of equal parts.

- **EQ.19** The same variable, or the same axiom at equal levels. ← J9.v1
- **EQ.20** Two applications, of equal heads to equal arguments; two `extract`s of
  one field; two `at`s at equal dimensions; two `out-sub`s; two `eliminator`s of
  one type at equal levels, applied to equal parameters, motives, methods,
  indices and scrutinee; two `tcoe`s. Each head gives the type at which the
  arguments are compared. What the head's type fixes, such as the faces of an
  `at`, need not be compared. ← F6, K10
- **EQ.21** Two `hcom`: equal `r`, equal `s`, equal types, equal `u`; the joins of
  their `phi` equal; and for each pair of tubes, one from each side, equal under
  a new `j` and both `phi`. ← H1, L2.3
- **EQ.22** Two `coe`: equal ends, lines equal at a new `i`, equal arguments at
  the line's start. ← H2
- **EQ.23** Two `vproj`, or two `cap`: equal carried types (EQ.24, EQ.25) and
  equal principals. ← K10
- **EQ.24** Two `V` at equal dimensions `r`: equal `B`; and under `(= r 0)` equal
  `A`, and `e` equal at `(equiv A B)`. ← P6.f, J8.b
- **EQ.25** Two composite types, `hcom` at `Type`: as EQ.21, the tubes compared as
  types. ← P7.f
- **EQ.26** Terms at `(V r A B e)`: under `(= r 0)`, equal at `A`; and their
  `vproj`s equal at `B`. ← P6.η
- **EQ.27** Terms at a composite type: under each `phi_k`, equal at `B_k[s/j]`; and
  their `cap`s equal at `A`. ← P7.η

**What is not an equation**, though a reader may expect it. ← "What is NOT an
equation", and `core.md`, "Not definitional"

- **EQ.28** `coe` along a line that does not vary is not its argument. Two `coe`s
  do not join into one. An `hcom` with no tube is not its `u`.
- **EQ.29** There is no eta at a data type, but EQ.9's.
- **EQ.30** Two paths between the same ends are not equal for that.

## 9. `coe` and `hcom` at each type

`T` is a line, `i` its variable; `r` is the start and `s` the end. All of these
are after EV.9 and EV.10 have not applied.

- **KA.1** The rule is chosen by what `T` comes to at a new `i`, never by its
  text. If that is stuck, so is the `coe` or `hcom`. ← HT, 15.4
- **KA.2** `T` was typed as a type, so it never comes to a pretype. ← H4, T6
- **KA.3** The *filler* of a `coe` is `(coe r w (i) T t)`, and of an `hcom` it is
  `(hcom r w T …)`, for a new `w`: `t` or `u` at `w = r`, the whole at `w = s`.
  ← M4, M5
- **KA.4** `(com r s (i) T ((phi (j) t) …) u)` is ← H3

  ```
  (hcom r s T[s/i] ((phi (j) (coe j s (i) T t)) …) (coe r s (i) T u))
  ```

- **KA.5** `coe` at `(-> ((x : A)) B)`, with `a(w) = (coe s w (i) A x)`: ← HΠ.1

  ```
  (lambda (x) (coe r s (i) B[a(i)/x] (t a(r))))
  ```

- **KA.6** `hcom` at `(-> ((x : A)) B)`: ← HΠ.2

  ```
  (lambda (x) (hcom r s B ((phi (j) (t x)) …) (u x)))
  ```

- **KA.7** `coe` at `(productof (f T) …)`, or at a record: `(product (f c_k(s))
  …)`, where, each at the fillers of the earlier ones, ← HR.1, M4, M6

  ```
  c_k(w) = (coe r w (i) T_k[c_<k(i)/x_<k] (extract t f_k))
  ```

- **KA.8** `hcom` at `(productof (f T) …)`, or at a record: `(product (f h_k(s))
  …)`, where the first field goes by `hcom` and **every later one by `com`**,
  whether or not its type mentions an earlier field: ← HR.2, M5, M6

  ```
  h_1(w) = (hcom r w T_1 ((phi (j) (extract t f_1)) …) (extract u f_1))
  h_k(w) = (com r w (i) T_k[h_<k(i)/x_<k] ((phi (j) (extract t f_k)) …) (extract u f_k))
  ```

- **KA.9** `coe` at `(ext (i' …) T (psi v) …)`, one face at least: ← HE.1a

  ```
  (cube (i' …) (com r s (i) T ((psi (i) v) …) (at t i' …)))
  ```

- **KA.10** With no face, no `com` but a `coe`: `(cube (i' …) (coe r s (i) T (at t
  i' …)))`. TY.10 refuses a face that cannot hold, so to have none is a fact of
  the type and not of its spelling. ← HE.1b
- **KA.11** `hcom` at `(ext (i' …) T (psi v) …)`, the type's faces first: ← HE.2

  ```
  (cube (i' …) (hcom r s T ((psi (_) v) … (phi (j) (at t i' …)) …) (at u i' …)))
  ```

- **KA.12** `coe` at `(Type l)` is its argument. ← HT.1, P5
- **KA.13** `hcom` at `(Type l)` does not step: it is a composite type (§12).
  Before K3 it is `[Unsupported]`. ← HT.2, P7
- **KA.14** At data, §11; at `V` and composites, §12.

## 10. Declarations

- **IT.1** The names of items, constructors included, all differ, and differ from
  the prelude's. `[DuplicateDefinition]` ← ours
- **IT.2** `(define (c a …) T t)`: `T` has a sort, and `t <= T`, in the empty
  context. `T` may be a pretype. ← Δ1
- **IT.3** `(axiom (c a …) T)`: `T` has a sort. A program that uses an axiom must
  be told so by name: the kernel reports, for each item, the axioms it rests on.
  ← Δ5
- **IT.4** An item is admitted whole or not at all. After a refusal, the items
  before it stand. ← `interface.md`, "After an error"

**Records.**

- **RE.1** The names of the parameters and the fields `f` all differ, but for a
  parameter `_`. `[InvalidSignature]` ← Δ4a
- **RE.2** Each parameter is a type under the earlier ones. Each field is a type
  at some `l_k <= l` under the parameters and earlier fields
  `[InvalidSignature]`. The record's own name is not in scope. ← Δ4a, M1
- **RE.3** `R` has type `(-> ((p : T) …) (Type l))`, or `(Type l)` for no
  parameter. An `R` applied to all of them is a type whose elements are made and
  taken apart as a product's are, and which is equal only to itself (EQ.17).
  ← Δ4a

**Data.** Below, `P` is the parameters, `Q_X` the indices of `X`, `l` the level.

- **DA.1** Names within a declaration: parameters differ; those of one
  constructor's fields and dimensions differ, but for `_`. `[InvalidSignature]`
  ← ours
- **DA.2** Each parameter is a type under the earlier ones, at any level. ← S1
- **DA.3** Each index is a type under `P` and earlier indices, at a level `<= l`
  `[InvalidSignature]`. ← S2
- **DA.4** A field is *recursive* if its type, less the `(-> ((v : D) …) …)`
  around it, is a type of this declaration at its indices; else *external*. The
  `D …` are its *domains*. ← 17.1
- **DA.5** No type of the declaration, and no recursive field, is mentioned in a
  parameter, an index, an external field's type, a domain, or an index term.
  `[NotStrictlyPositive]` There is no other positivity rule. ← S3, S4, S5
- **DA.6** An external field is a type at a level `<= l` `[InvalidSignature]`,
  under `P` and the earlier external fields. ← S3
- **DA.7** A recursive field: its domains are types at levels `<= l`
  `[InvalidSignature]`, and its indices are of `Q_X`'s types, under `P`, the
  earlier external fields and the domains. ← S4
- **DA.8** The target's indices are as many as `Q_X` `[InvalidSignature]`, and of
  its types, under `P` and the external fields. No dimension stands in them.
  `[NotStrictlyPositive]` ← S5
- **DA.9** *Faces.* Each is one equation, `(= i 0)`, `(= i 1)` or `(= i j)` with
  `i` and `j` different dimensions of this constructor, none twice, either way
  round; a point constructor has none. `[InvalidSignature]` ← S6
- **DA.10** *Boundary terms.* The term of a face is of the grammar below, each
  counted by the number `n` of arguments that it still takes; a face's own is at
  `0`. `[InvalidSignature]`, or `[ConstructorArity]` for a path constructor at
  another number of dimensions. An *external term* mentions no recursive field and
  nothing of this declaration. ← S7, 17.3, B1 to B6

  | at `n` | boundary term | with |
  | --- | --- | --- |
  | any | `x`, `(x e …)` | `x` a recursive field of `n` more domains than there are `e`; `e` external |
  | `0` | `(c m …)` | `c` an earlier point constructor; external terms at its external fields, boundary terms at its recursive ones, each at its number of domains |
  | `0` | `(c m … r …)` | `c` an earlier path constructor, and all its dimensions |
  | `n > 0` | `(lambda (v) m)` | `m` at `n - 1` |
  | `0` | `(hcom r s (X e …) ((psi (j) m) …) m)` | `X` of this declaration; every `m` at `0`; `e` and `psi` external |
  | `0` | `(fcoe r s (i) (X e …) m)` | `X` of this declaration, with indices; `m` at `0`; `e` external |

- **DA.11** *Faces, typed.* Under `P`, all fields, all dimensions and the face's
  equation, its term is of the target's type; and two faces' terms are equal
  where both equations hold `[BoundaryMismatch]`. The declaration's types and
  earlier constructors are in scope. An `hcom` there never steps by DK.1, for a
  declaration with a face is not plain. ← S8, S9, BT1 to BT6
- **DA.12** *The kernel checks itself.* Before the declaration is admitted, the
  type of each eliminator is put in a sort, and both sides of EL.6 and EL.7 are
  typed and compared, for each constructor. A failure here is the kernel's fault
  and not the program's: `[Internal]`. This is done always, since what it checks
  is argued in AnTT's theory and not proved. ← S11, K7, 17.4

**What a declaration adds.**

- **DA.13** `X` has type `(-> (P … Q_X …) (Type l))`. ← N1
- **DA.14** A point constructor `(c t …)` is only checked. The given type comes
  to a data type that `c` constructs `[ExpectedDataType]`, at
  levels, parameters `p …` and indices `e …`; each `t_k` is of the field's type
  at these and the earlier `t`; and the target's indices are equal to `e …`
  `[IndexMismatch]`. ← N2, R9
- **DA.15** A path constructor is a constant, of the pretype `(-> (P … fields …
  (i : dim) …) (X P … target …))`. ← N3, R8
- **DA.16** Applied to all of these, it steps to `m_h[r/i …]`, for the first face
  `h` whose equation holds at `r …`. ← N4
- **DA.17** `(fcoe r s (i) T t)`: `T` is a type under `i` and comes to `(X p … e
  …)`, `X` with indices `[ExpectedDataType]`, the `p` equal to themselves at `i =
  0` `[TypeMismatch]`; `t <= T[r/i]`; type `T[s/i]`. It steps to `t` where `r` and
  `s` are equal, and otherwise is a value. ← N5, R11
- **DA.18** `(tcoe r s (i) (X p …) (e …) t)`: what stands in the line's place
  is written as a data type with indices, at all its parameters and no index
  `[ExpectedDataType]`; the `p` are of the parameters' types
  under `i`; the `e` as many as the indices `[IndexMismatch]` and of their types
  at `p[r/i]`; `t <= (X p[r/i] … e …)`. Type `(X p[s/i] … e' …)`, with `e'` from
  `e` by DK.3. It steps to `t` where `r` and `s` are equal, else by DK.6 to
  DK.8. ← N6, R12

## 11. Data: eliminators, `coe` and `hcom`

A declaration is **plain** if no constructor has a dimension and no type has an
index. It is **closed** if it has no parameter and no index; level parameters and
path constructors do not matter to that. Both are of the whole group. ← 17.2

**The eliminator.** `(eliminator X level … k)`, with `k` the motives' level.

- **EL.1** For each type `Y` of the group, in order, a motive `m_Y : (-> (Q_Y … (x
  : (Y P … Q_Y …))) (Type k))`. `k` is any level. ← 19.1
- **EL.2** The *hypothesis* of a recursive field `x : (-> ((v : D) …) (Y e …))` is
  of type `(-> ((v : D) …) (m_Y e … (x v …)))`. ← 19.1
- **EL.3** For each constructor of the group, in order, a method. It takes the
  fields, **each recursive field followed at once by its hypothesis**, and gives
  `(m_Y e … (c x …))`, or, for a path constructor with dimensions `i …`, the one
  type `(ext (i …) (m_Y e … (c P … x … i …)) (equation m^) …)`, with `m^` the
  dependent reading (EL.5) of each face's term. ← 19.1
- **EL.4** So `(eliminator X level … k)` has type `(-> (P … motives … methods …
  Q_X … (x : (X P … Q_X …))) (m_X Q_X … x))`. All methods and motives of the
  group are taken, in the declaration's order. ← N7, R8
- **EL.5** The *dependent reading* `m^` of a boundary term `m`: ← 19.2, B1ᴰ to
  B6ᴰ

  | `m` | `m^` |
  | --- | --- |
  | `(x e …)` | `(h e …)`, `h` the hypothesis of `x` |
  | `(c a …)` | the method of `c` at `a …`, each recursive `a` followed by `a^` |
  | `(c a … r …)` | the same, then `at` the `r …` |
  | `(lambda (v) m)` | `(lambda (v) m^)` |
  | `(hcom r s (Y e …) ((psi (j) m_g) …) m)` | `(com r s (w) (m_Y e … F(w)) ((psi (j) m_g^) …) m^)`, with `F(w)` the filler `(hcom r w …)` |
  | `(fcoe r s (i) (Y e …) m)` | `(coe r s (w) (m_Y e[w/i] … (fcoe r w (i) (Y e …) m)) m^)` |

**It steps**, for `E(e …; t)` the eliminator at given parameters, motives and
methods:

- **EL.6** `E(e …; (c t …))` to the method of `c` at `t …`, each recursive `t_k`
  followed by `(lambda (v …) E(e' …; (t_k v …)))`. ← E1, 19.3
- **EL.7** `E(e …; (c p … t … r …))`, not on a face, to the same, then `at` the `r
  …`. On a face DA.16 comes first, and gives an equal term. ← E2
- **EL.8** `E(e …; (hcom r s T ((phi (j) t) …) u))`, for a declaration that is
  **not plain**, with `F(w) = (hcom r w T ((phi (j) t) …) u)`: ← E3

  ```
  (com r s (w) (m_X e … F(w)) ((phi (j) E(e …; t)) …) E(e …; u))
  ```

- **EL.9** `E(e[s/i] …; (fcoe r s (i) (X p … e …) t))`: ← E4

  ```
  (coe r s (w) (m_X e[w/i] … (fcoe r w (i) (X p … e …) t)) E(e[r/i] …; t))
  ```

- **EL.10** On nothing else: not on a stuck `coe` or `tcoe`, nor on an `hcom` of a
  plain declaration that is stuck. ← 19.3

**`hcom` at data.**

- **DK.1** *Plain.* If `u` comes to `(c b …)`, and every `t_k`, under a new `j` and
  each clause of `phi_k`, comes to the same `c`, then the `hcom` steps to `(c h_k
  …)`: field by field as KA.8, except that a field goes by `com` **exactly when
  its type, as written, mentions an earlier field**, and otherwise by `hcom`.
  ← G1, S10, R13
- **DK.2** *Not plain.* It does not step: it is a value. ← G2

**`coe` at data.** `D(w)` is the declaration's index types at the parameters
`p[w/i]`, and `mcoe` coerces a row of terms, each along its type at the fillers
of the earlier ones, as KA.7 does.

- **DK.3** `mcoe r s (i) (T …) (t …)` is the row `c_k(s)` of KA.7. ← M4
- **DK.4** *Closed.* `(coe r s (i) X t)` steps to `t`. ← G3
- **DK.5** *Not closed*, the line coming to `(X p … e …)`: ← G4

  ```
  (fcoe r s (i) (X p[s/i] … (mcoe i s D e) …) (tcoe r s (i) (X p …) (e[r/i] …) t))
  ```

  At a type with no index there is no `fcoe` and no `tcoe`. In this rule and the
  next three, `(fcoe … t)` is there `t`, and `(tcoe r s (i) (X p …) () t)` is
  `(coe r s (i) (X p …) t)`: the rule then says nothing, and the next three say
  how that `coe` steps. ← G5
- **DK.6** `tcoe` at an `hcom`, not plain and not closed: it goes to the cap and to
  each tube, the `hcom` being taken at the type with `p[s/i]` and `mcoe r s D` of
  the indices. ← G6
- **DK.7** `tcoe` at `(fcoe r' s' (w) (X p … d …) t)`: ← G7

  ```
  (fcoe r' s' (w) (X p[s/i] … (mcoe r s D d) …) (tcoe r s (i) (X p …) (d[r'/w] …) t))
  ```

- **DK.8** `tcoe` at a constructor, not closed. Let `x(w) … = mcoe r w (i) fields
  (t …)` be its fields coerced to `w`, `e(w) …` the target's indices at `p[w/i]`
  and `x(w)`, and `L(w) = (X p[s/i] … (mcoe w s D e(w)) …)`. ← G8

  | the constructor | steps to |
  | --- | --- |
  | no face | `(fcoe s r (w) L(w) C)` |
  | faces | `(hcom s r L(r) ((equation_h (y) (fcoe y r (w) L(w) (tcoe y s (i) (X p …) (e(y) …) m_h(y)))) …) (fcoe s r (w) L(w) C))` |

  `C` is the constructor at `x(s) …`, for a path constructor also at `p[s/i] …`
  and its own `r …`; `equation_h` and `m_h(y)` are face `h` at these `r …`, at
  `p[y/i] …` and `x(y) …`. The `hcom` is there for a constructor that has a face,
  even where none can hold.
- **DK.9** On anything else `coe` and `tcoe` are stuck. ← 20
- **DK.10** `fcoe` along indices that do not vary is not its argument, two do not
  join, and `coe` at a type with indices is not the identity even with no
  parameter. (It would prove a circle's loop trivial.) ← 20, `kan-data.md`

## 12. The universe: `V` and composite types

**`V`.** Below `e0` is `(extract e 0)` and `V` is `(V r A B e)`.

- **UN.1** `(V r A B e)`: `B` is a type at `l`; under `(= r 0)`, `A` is a type at `l`
  `[TypeMismatch]`, and `e <= ((inst equiv l) A B)`. Type `(Type l)`. ← P6.f
- **UN.2** It steps to `A` where `r` is `0`, to `B` where `r` is `1`. ← P6.1, P6.2
- **UN.3** `(vin r A B e u v)` is only checked. The type it carries, `V`, is typed
  by UN.1, and is equal to the given one, else UN.12's refusal; under `(= r 0)`, `u
  <= A`; `v <= B`; and `(e0 u) = v : B` under `(= r 0)` `[BoundaryMismatch]`.
  ← P6.i
- **UN.4** It steps to `u` where `r` is `0`, to `v` where `r` is `1`. ← P6.3, P6.4
- **UN.5** `(vproj r A B e t)`: `V` typed by UN.1; `t <= V`; type `B`. ← P6.e
- **UN.6** It steps to `(e0 t)` where `r` is `0`, to `t` where `r` is `1`; and
  `(vproj … (vin … u v))` to `v`. ← P6.5, P6.6, P6.β

**Composite types.** `F` is `(hcom r s (Type l) ((phi (j) B) …) A)`, typed by
TY.14, and stepping to `A` or `B_k[s/j]` by EV.10; otherwise it is a type
former.

- **UN.7** `(box r s A ((phi (j) B u) …) a)` is only checked. `F`, with these `B`,
  is typed, `l` being found from `A`; it is equal to the given type, else UN.12's
  refusal; `u_k <= B_k[s/j]` under `phi_k`; `u_k = u_l` where two hold; `a <= A`;
  and `(coe s r (j) B_k u_k) = a : A` under `phi_k` `[BoundaryMismatch]`. ← P7.i
- **UN.8** It steps to `a` where `r` and `s` are equal, else to the first `u_k` whose
  `phi_k` holds. ← P7.3, P7.4
- **UN.9** `(cap r s A ((phi (j) B) …) t)`: `F` typed; `t <= F`; type `A`. ← P7.e
- **UN.10** It steps to `t` where `r` and `s` are equal; else to `(coe s r (j) B_k t)`
  for the first `phi_k` that holds; and `(cap … (box … a))` to `a`. ← P7.5, P7.6,
  P7.β
- **UN.11** *Everything a form carries is typed, each part under its own face,*
  whether or not the form steps away. To type only the part that it equals now
  would accept a line between any two types. ← `universe.md`, "Unstable formers
  as input"
- **UN.12** Where the carried type is not the given one: a given type of the same
  form at the same `r` (and `s`) gives `[AnnotationMismatch]`. Else, for `vin`, a
  given `V`, or an `r` that is neither end, gives `[ExpectedVType]`. For `box`, a
  carried type that does not step gives `[ExpectedComposite]`. What is left is
  `[TypeMismatch]`. ← `interface.md`

**`hcom` at `V`.**

- **UN.13** `hcom` at `(V x A B e)`: ← HV1

  ```
  O(w) = (hcom r w A ((phi (j) t) …) u)                              under (= x 0)
  (vin x A B e O(s)
       (hcom r s B ((phi (j) (vproj x A B e t)) …
                    ((= x 0) (w) (e0 O(w)))
                    ((= x 1) (w) (hcom r w B ((phi (j) t) …) u)))
             (vproj x A B e u)))
  ```

**`coe` at `V`**, along `i`, where the line comes to `(V x A B e)`:

- **UN.14** If `x` is not `i`: ← HV2, 15.4

  ```
  (vin x A[s/i] B[s/i] e[s/i]
       (coe r s (i) A t)
       (com r s (i) B (((= x 0) (w) (e0[w/i] (coe r w (i) A t)))
                       ((= x 1) (w) (coe r w (i) B t)))
            (vproj x A[r/i] B[r/i] e[r/i] t)))
  ```

- **UN.15** If `x` is `i`: `(vin s A[s/i] B[s/i] e[s/i] (extract O 0) R)`, where
  ← HV3, 15.4

  ```
  N  = (coe r s (i) B (vproj r A[r/i] B[r/i] e[r/i] t))
  Fb = (fiber A[s/i] B[s/i] e0[s/i] N)                               under (= s 0)
  C  = ((extract e[s/i] 1) N)                                        under (= s 0)
  q  = (product (0 t) (1 (cube (_) N)))                              under (= s 0), (= r 0)
  O  = (hcom 1 0 Fb (((= r 0) (y) (at ((extract C 1) q) y))
                     ((= r 1) (_) (extract C 0)))
             (extract C 0))                                          under (= s 0)
  R  = (hcom 1 s B[s/i] (((= r 0) (_) N)
                         ((= r s) (_) N)
                         ((= s 0) (y) (at (extract O 1) y)))
             N)
  ```

  So from `0` to `1` it steps to `(coe 0 1 (i) B (e0[0/i] t))`.

**`hcom` at a composite type.** `F` is at ends `s0`, `s1`, with `A` and `(psi (z)
B) …`; `box_F` and `cap_F` carry its data. The operation goes from `r` to `s`.

- **UN.16** ← HU1

  ```
  P_k(w) = (hcom r w B_k[s1/z] ((phi (j) t) …) u)                    under psi_k
  Q      = (hcom r s A ((phi (j) (cap_F t)) …
                        (psi_k (w) (coe s1 s0 (z) B_k P_k(w))) …
                        ((= s0 s1) (w) (hcom r w A ((phi (j) t) …) u)))
                 (cap_F u))
  (box_F P_k(s) … Q)
  ```

**`coe` at a composite type**, along `i`; `s0`, `s1`, `psi`, `A` and `B` may
mention `i`, and `X<w>` is `X[w/i]`:

- **UN.17** For the first, `psi*` is `(forall i psi)` (CF.9), and `E` is `(forall i
  (= s0 s1))`. ← HU2, 16.2, 16.3

  ```
  N_k(w, z') = (coe s1<w> z' (z) B_k<w> (coe r w (i) B_k[s1/z] t))   under psi_k*
  O(z') = (hcom s1<r> z' A<r>
                ((psi_k<r> (v) (coe v s0<r> (z) B_k<r> (coe s1<r> v (z) B_k<r> t))) …)
                (cap_F<r> t))
  P     = (com r s (i) A ((psi_k* (i) N_k(i, s0)) …
                          (E (w) (coe r w (i) A t)))
               O(s0<r>))
  Q_k(z') = (com s0<s> z' (z) B_k<s> ((psi_l* (v) N_l(s, v)) …
                                      ((= r s) (v) (coe s1<s> v (z) B_k<s> t)))
                 P)                                                  under psi_k<s>
  H     = (hcom s0<s> s1<s> A<s>
                ((psi_k<s> (v) (coe v s0<s> (z) B_k<s> Q_k(v))) …
                 ((= r s) (v) O(v)))
                P)
  (box_F<s> Q_k(s1<s>) … H)
  ```

  In `P` the tube of `psi_k*` binds its own `i`, and `s0` there is `s0` at it.
  `Q_k`'s tubes are over all `l`, since `psi_l*` and `psi_k<s>` may hold together,
  where `B_l` and `B_k` agree.

## 13. Printed normal forms

Two kernels are compared by what they print, so this too is by rule.

- **NF.1** The normal form of a term: its weak head form, and then its parts'.
  Every defined constant, `let` and `the` is gone. ← ours, after AnTT's
  sidecars
- **NF.2** No eta: `f` is not printed `(lambda (x) (f x))`, nor made shorter.
- **NF.3** The type in an `hcom`, the line in a `coe`, and what `V`, `vin`,
  `vproj`, `box`, `cap`, `fcoe` and `tcoe` carry are normalized as terms.
- **NF.4** In a row of faces or tubes, a part that cannot hold is left out, and
  the rest keep their order. A cofibration is printed by its clauses (CF.7): `(or
  …)` of more than one, each an `(and …)` of more than one atom, an equation as
  it was written with each dimension replaced by the first of its block.
- **NF.5** A part under a cofibration with one clause is normalized under it. With
  several it is a `system` over the clauses, unless all of them print alike.
- **NF.6** *First of its block*: `0` or `1` if the block has one, else the variable
  bound outermost. Each dimension printed is so replaced.
- **NF.7** Levels print in LV.2's form: `(max n (+ a k) …)`, without `n` when some
  `k` is as large, without `max` for one part, `a` for `(+ a 0)`.
- **NF.8** Names are the program's, those of the binder that came first, and `x~1`,
  `x~2`, … where two in scope would be one. Normal forms are *compared* up to
  bound names; the two kernels' are compared as text.

## 14. Stages

- **ST.1** A stage is built when every rule it names is, in both kernels.

  | stage | forms | rules |
  | --- | --- | --- |
  | **K1** | all but those below; `record`, `axiom`, the prelude | §§1 to 8 less EQ.9, EQ.10, EQ.23 to EQ.27; KA.1 to KA.12; IT, RE; §13 |
  | **K2a** | `data` and `data-group`, plain; `eliminator` | EQ.9, EQ.10; DA.1 to DA.8, DA.12 to DA.14; EL.1 to EL.4, EL.6; DK.1, DK.3, DK.4, and DK.5 and DK.8 with no index and no face |
  | **K2b** | dimensions and indices in `data`; `fcoe`, `tcoe` | the rest of §§10 and 11 |
  | **K3** | `V`, `vin`, `vproj`, `box`, `cap`; `hcom` at `Type` | EQ.23 to EQ.27; KA.13; §12 |

- **ST.2** `[Unsupported]` names the stage wanted. It is a third verdict: not an
  acceptance, and not a refusal that a test may expect. It is said by the walk for
  a form (WK.9), and by TY.14 or EV.10 for an `hcom` at a type that comes to
  `(Type l)`. ← ours
- **ST.3** What is not of a fixture's stage may still be met on the way, since an
  `hcom` at `Type` can appear by evaluation. So the importer's stage for a fixture
  is where it is *expected* to pass. ← ours

## 15. Where this differs from AnTT

**From AnTT**, by our choice. None is meant to change what can be proved.

1. **Constructors' names are unique in a program** (IT.1). AnTT lets two types
   each have a `zero`, and writes `X.c`; that is left to our elaborator.
2. **`sub` takes several faces**, as `ext` does. AnTT's takes one, whose element
   may be a system: the same types.
3. **Inside its declaration a type is written bare** (TM.8). AnTT writes the
   parameters out and checks that they are the declaration's own.
4. **Place is specified** (CX.3), and the order of premises with it. AnTT
   specifies the verdict and the item, and says of its kinds that only its
   fixtures pin the order. **Where a fixture shows another kind than these rules
   give, the rules are to be changed**, unless the difference is worth keeping;
   those kept are listed here.
5. **The self-check of a declaration always runs** (DA.12). AnTT's page
   (`theory-data.md`, R13) says its kernel runs it only with debug assertions.
6. **A level computed is never too large** (WK.7). AnTT also bounds the level of
   what a `box` or `cap` carries.
7. **No proposition symbols and no sealed constants**, yet (C9, C10, Δ6, Δ7). They
   control what a proof may unfold. They add an atom to cofibrations, and no
   strength.
8. **No literals and no built-in arithmetic** (Δ5): numbers are binary, in the
   library (the user's "Go ahead" to that, 2026-12-31).
9. **No metavariables** in a kernel term (9.2). AnTT's refuses them; ours cannot
   read them.

**From our own design note**, `research/formica.md` §3, found in writing this:

1. It had no way to write a proof of a cofibration, so nothing of a type `(->
   ((holds phi)) T)` could be used: `holds` (TM.5).
2. It had no nominal records. AnTT's have a use of their own: they lift a type to
   a higher level, there being no cumulativity. So `record`.
3. It left out `fcoe` and `tcoe`. The first may stand in a face, and both in a
   printed normal form.
4. A field had one name, which was also its variable. In a pair whose second
   part is a pair, the inner `0` hid the outer: so `(f x T)` (TM.3).
5. Its `elim` took everything at once. AnTT's is a constant of an ordinary type,
   and may stand partly applied; that is `eliminator`, and `elim` abbreviates.
6. Its `data` had one type, though the text spoke of groups: `data-group`.

**What rests on argument alone**, in AnTT and so here: that types are determined
up to equality by what they come to (K0, K9), that a stuck term's type is found
(EV.12), that the dependent reading respects equality (DA.12), and that equality
as decided in §8 is the theory's (K5). `theory.md`, sections 10 and 11, says how
far each is proved.

**Rows of AnTT's theory with no rule of their own**: F1, F2, F4, F5, F7, I1, J1,
L1, L3, L6, M2, R5 to R7 and R10 (the framework, and what the forms' own rules
already say); P8, Δ3 and Δ3a (they name §§10 and 11 as a whole); R1 (SO.1); T3 (AnTT has no lifts); J9.s1 to J9.w2 (substitution and weakening,
which are operations of a kernel); K1 to K13 (claims about a kernel); D1 to D26
(AnTT's departures from Sterling's thesis); M3, 19.4 and 20.1 (notation).
