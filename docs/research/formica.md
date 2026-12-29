# Formica: a contract language for FX27, ported from AnTT

Design note, 2026-12-29, from a discussion with the user. Nothing here is
built, and no code was changed. **Formica** (Latin for "ant") is a port of
AnTT, the proof assistant in which Rattle's contracts and proofs are
written, to S-expressions, as the contract language of FX27.

AnTT was read at `anthropics/rattle` commit `3237c1496`; paths beginning
`antt/` are in that repository. What is said of AnTT is what its documents
say, unless marked *(ours)*. AnTT was not built or run for this note, so
**no example here has been checked by a kernel**, AnTT's or any other. The
examples were read with FX-26's reader, and that is all.

## 0. In brief

- **A small cubical kernel, written twice**: in FX-26 and in Rust, from one
  numbered set of rules (§4 to §7), and compared case by case.
- **S-expressions throughout**, read by the FX-26 reader. AnTT's lexer,
  layout rule and mixfix operators are not ported.
- **Cubical from the start.** Equality is the path type. Function
  extensionality, quotients and, last, univalence come with it.
- **Three stages for the theory** (§8): paths; data and higher inductive
  types; the universe's compositions and univalence. A form whose stage is
  not built is refused as *unsupported*, which is neither yes nor no.
- **AnTT's fixtures are the third opinion**: 1,116 core programs it must
  accept and 1,177 it must reject, each with its reason. We import them.
- **Contracts come after the kernel** (§10). FX's effects supply what other
  systems write as frame conditions.
- **First programs to aim at**: the two-list queue of
  `docs/requests/abstraction-functions-and-math-types.md`, step 3, and a
  bag as a higher inductive type.

## 1. What was decided, and what was assumed

The user's decisions, 2026-12-29:

| decision | the user's words |
| --- | --- |
| Port AnTT into a new contract language, for FX27 | "We are going to port its AnTT language into a new contract language that we will use in FX27" |
| S-expressions; bootstrapped from FX-26 | "our port will be s-exp based and will bootstrap from FX26 code" |
| A Rust twin | "It's okay to double the work here. I think we will learn from it" |
| Cubical features kept, in stages | "I had assumed those were core"; then "Yeah" to the three stages |
| The name | "go with formica and write the design note" |

Assumed, and to be corrected if wrong:

- **FX27 is FX-26's successor.** No repository says what FX27 is. This note
  needs only that FX27 has FX-26's types and effects, or more.
- **Formica lives in fixpt**, beside the reader and compiler it needs.

## 2. The parts, and what is trusted

| part | does | trusted? | nickname |
| --- | --- | --- | --- |
| **kernel** | checks fully explicit terms (§3) | yes | the queen |
| **elaborator** | surface language to kernel terms: implicit arguments, clauses, tactics | no, for a proof; yes, for what a statement *means* | the workers |
| **obligations** | FX27 program and contract to Formica statements | yes: a wrong statement proved is worth nothing | |
| **solvers** | `logic.rs`'s prover, z3 | see below | the grasshopper |
| **test suite** | fixtures, twins compared | | the formicary |

A solver's yes is not a proof. An obligation it settles is reported as
*trusted from z3*, never as proved, unless it gives something the kernel
checks. Its counterexamples need no trust, since they are replayed by
running the program (`specs-and-counterexamples.md`, §8).

**Size, for a sense of scale.** AnTT's main kernel is 20,606 lines of Rust
with comments and tests (`antt/kernels/judge/src`); its documents count
410,123 lines of code in the elaborator. The kernel is the port. The
elaborator is not: ours should start small and grow by need (§9).

## 3. Kernel terms

Fully explicit: no implicit arguments, no inference beyond bidirectional
checking. Where FX-26 has a word for the thing, it is used
(`productof`, `product`, `extract`, `the`).

```
level  ::= n | a | (+ a n) | (max level level …)      ; a: a level parameter
r, s   ::= 0 | 1 | i                                  ; dimensions
phi    ::= (= r s) | (and phi …) | (or phi …) | #t | #f | a
                                                      ; cofibrations; a: a variable

binder ::= (x : T) | (i : dim) | (a : cof) | (holds phi)
bound  ::= x | (i : dim) | (a : cof) | (holds phi)

T, t, u ::=
    x | (the T t) | (let ((x : T t)) u)
  | (Type level)
  | (-> (binder …) T) | (lambda (bound …) t) | (t u …)
  | (productof (f T) …) | (product (f t) …) | (extract t f)
  | (ext (i …) T (phi u) …) | (cube (i …) t) | (at t r …)
  | (sub T (phi u) …) | (in-sub t) | (out-sub t)
  | (system (phi t) …)
  | (coe r s (i) T t)
  | (hcom r s T ((phi (j) t) …) u)
  | (inst c level …)                                  ; a constant at levels
  | (elim X (level …) (param …) (motive …) (method …) (index …) t)
  | (V r A B e) | (vin r A B e u v) | (vproj r A B e t)          ; stage 3
  | (box r s A ((phi (j) B u) …) t) | (cap r s A ((phi (j) B) …) t)
```

- `dim`, `cof` and `(holds phi)` are **not types**. They stand only as a
  binder's sort. Nothing returns one, and no product holds one.
- `(path T a b)` is written for `(ext (i) T ((= i 0) a) ((= i 1) b))`, `i`
  new, and `(path-over (i) T a b)` where `T` mentions `i`. Both expand
  before the kernel, so `path` is no kernel form.
- `(phi u)` in `ext`, `sub` and `system` gives a value on a *face*: what the
  term must equal wherever `phi` holds.
- `0` and `1` are dimensions only where a dimension is wanted. A number is
  otherwise a level or a literal; the grammar's places tell them apart.

Items, in order, each naming only earlier ones:

```
(define (c level-param …) T t)
(axiom  (c level-param …) T)
(data (X level-param …) ((p : T) …) ((q : T) …) (Type level)  ; parameters, indices
  (c (x : T) … (i : dim) … (target u …) (phi u) …) …)        ; constructors, their faces
```

A program must accept each axiom by name, and what rests on one says so.

Types that refer to each other are one `data` item, several names sharing the
parameters and the level, as AnTT's are; its eliminators take a motive for
each. An FX `define-datatypes #:generative` group is one such item, if its
members share their parameters. The grammar above shows a group of one.

## 4. Judgments and the context

A context holds variables, dimensions, cofibration variables and assumed
cofibrations. The judgments:

| judgment | says | how |
| --- | --- | --- |
| `G \|- T sort` | `T` is a type at some level, or a pretype | inferred |
| `G \|- t => T` | `t` has type `T` | inferred |
| `G \|- t <= T` | `t` can be checked against `T` | checked |
| `G \|- t = u : T` | equal by computation | §6 |
| `G \|- phi` | the cofibration holds | §5 |

Eliminations are inferred, introductions checked, and `(the T t)` goes from
the second to the first: the discipline FX-26's checker has.

**Types and pretypes.** Only *types* have `coe` and `hcom`, live in a
universe, and may be a data type's field. `(-> ((i : dim)) T)`,
`(-> ((holds phi)) T)` and `(sub T …)` are *pretypes*. A `->` is a type
exactly when its domains and result all are.

**Universes** are predicative, with no cumulativity: `(Type l)` is in
`(Type (+ l 1))`, and a type at one level is not at the next. A
one-field record lifts it. Two levels are equal when they agree at every
assignment of naturals to the parameters, decided by the normal form
`max(n, a1+n1, …)`.

## 5. Dimensions and cofibrations

There is no reversal and no connection on dimensions: the interval is
Cartesian. Equations between two variables, `(= i j)`, are allowed.

**The rule everything else leans on**: the assumed cofibration is always
*one consistent conjunction*, kept as a union-find on dimension variables
and a set of cofibration variables. To assume a cofibration:

1. put it in disjunctive normal form under what is assumed already;
2. drop clauses that cannot hold, and those another covers;
3. run the judgment **once for each clause left**.

With no clause left the judgment holds: nothing is there to check. So
`G |- phi` needs no search: an equation compares representatives, a variable
is looked up, `and` asks for all, `or` for *some one* disjunct. That last is
complete only because the assumption is a consistent conjunction
(`antt/docs/kernel/cubical.md` argues it), so step 3 is not an optimization
to skip.

**What it costs**: a premise under nested disjunctions is checked once for
each combination of clauses. AnTT measured this on a small sample and kept
it.

## 6. Computation and equality

Equality is decided by evaluating to weak head form and comparing directed
by the type: at `->` apply both to a new variable, at a product compare
fields, at `ext` apply both at new dimensions, at `sub` compare
`out-sub`s. So functions, products and paths have eta. Two systems are equal
when they agree on every clause of their shared cofibration.

**Coercion and composition.** `coe` moves a value along a line of types;
`hcom` closes an open box:

```
G, i |- T type     G |- t <= T[r/i]
-----------------------------------   (coe r r (i) T t) = t
G |- (coe r s (i) T t) => T[s/i]

G |- T type     G |- u <= T
G, j, phi_k |- t_k <= T                    each k
G, j, phi_k, phi_l |- t_k = t_l : T        each k, l
G, phi_k |- t_k[r/j] = u : T               each k   (no phi_k mentions j)
------------------------------------------------------------------
G |- (hcom r s T ((phi_k (j) t_k) …) u) => T
       = u           where r = s
       = t_k[s/j]    where phi_k holds
```

`(com r s (i) T ((phi (j) t) …) u)`, along a line of types, is not a kernel
form. It stands for an `hcom` at `T[s/i]` of the parts coerced to `s`.

Each type former then says how both compute:

| at | `coe` | `hcom` |
| --- | --- | --- |
| `->` | coerce the argument back, apply, coerce the result forward | apply at each argument |
| `productof` | field by field, each along its type at the earlier fields' partial results | first field by `hcom`, later ones by `com` |
| `ext` | `com` at each point, the faces as tubes; plain `coe` with no faces | `hcom` at each point, the faces added as tubes |
| `(Type l)` | the identity | **stage 3**: a new type, `box` its values |
| data | §7 | §7 |

**What is not an equation**, and surprises people: `coe` along a line that
does not vary is *not* the identity by computation, only up to a path. The
elaborator, not the kernel, should make that painless.

## 7. Data

A declaration gives parameters, indices, a level and constructors. A
constructor's fields are *external* (a type that was there before) or
*recursive* (the type itself, or a function into it from earlier types).
There is no positivity check, since the grammar cannot say anything that
fails one; what does not fit is refused as `NotStrictlyPositive`.

A constructor with dimensions is a *path constructor*, with faces. A bag, as
a list whose order does not count:

```scheme
(data (bag) ((A : (Type 0))) () (Type 0)
  (empty (target))
  (add  (x : A) (xs : bag) (target))
  (swap (x : A) (y : A) (xs : bag) (i : dim) (target)
        ((= i 0) (add x (add y xs)))
        ((= i 1) (add y (add x xs)))))
```

Its eliminator takes a method for each constructor, and the method for
`swap` must be a path between what the others give on the two faces. So a
function on bags that looks at order does not check. `sum` does:

```scheme
(define (sum) (-> ((b : (bag int))) int)
  (lambda (b)
    (elim bag (0) (int) ((lambda (b) int))
      (0
       (lambda (x xs n) (plus x n))
       (lambda (x y xs n) (cube (i) (at (plus-left-comm x y n) i))))
      () b)))
```

`(0)` is the level of what `sum` gives, and `(int)` the bag's parameter.
`plus-left-comm` is the path from `(plus x (plus y n))` to `(plus y (plus x
n))`. This `bag` is not *set-truncated*: two proofs that two bags are equal
may differ. A bag for the library needs a further constructor for that, by
the encoding in `antt/docs/kernel/hits.md`.

**Boundaries are a closed grammar**: recursive fields, earlier constructors,
the kernel's own compositions, `lambda` and application to external terms.
A program's functions on the type being defined are not allowed in them.

**The Kan operations at data** follow the declaration. With no path
constructor and no index, `hcom` goes under a constructor all sides share,
so a closed natural is always a numeral. Otherwise it is a formal value the
eliminator consumes. `antt/docs/kernel/kan-data.md` has the rules; indices
add a formal `coe` as well.

## 8. Stages for the theory

Each stage is both twins, their comparison, and the imported fixtures.

| stage | adds | what it buys | aimed at |
| --- | --- | --- | --- |
| **K1** | §3 less data and the last two rows; `coe` and `hcom` at `->`, `productof`, `ext`; `coe` at `Type` | function extensionality, transport | `refl`, `sym`, `trans`, `cong`, function extensionality |
| **K2a** | data with no path constructor or index | naturals, integers, lists, induction | append is associative; the queue (§10) |
| **K2b** | path constructors and indices | quotients, `Id`, bags | `bag` and `sum`; a set quotient |
| **K3** | `V`, `box`, `cap`, `hcom` at `Type` | univalence | carry a proof between unary and binary naturals |

- **K2 is split** *(ours)*, because K2a is all that the queue needs. Work on
  contracts (§10) can begin after it, beside K2b.
- **Rules for every stage are written before K1's code.** K3's formers are
  in the grammar from the start, so terms, substitution and printing cover
  them.
- **Unsupported is a third verdict.** K1 meeting `(V …)`, or an `hcom` at
  `Type`, says *unsupported*, by name. It never counts as a pass, nor as the
  rejection a fixture expects.
- **Left for later**: AnTT's proposition symbols and sealed constants, which
  control what a proof may unfold. They add an atom to cofibrations, so §5's
  code should not assume there are only two kinds.

## 9. Two kernels, and a third opinion

**The twins.** `fixpt` compares its two front ends character for character;
the same is asked here. For each item both must give the same verdict, the
same *kind* of refusal at the same place, and, where asked, the same normal
form, printed.

**How they are written matters** *(ours)*. If one is transcribed from the
other, they share its mistakes, and agreeing means little. So each is written
from the numbered rules, and a rule's number stands in both sources beside
its code. A disagreement is settled by the rules; if they do not settle it,
the rules are fixed first.

**AnTT's fixtures** catch what both twins misread. They are text, with the
expected verdict in the first line, so using them needs no build of AnTT:

| area | accept | reject |
| --- | ---: | ---: |
| `core`, `cube`, `cubical` | 389 | 494 |
| `eliminators`, `signatures`, `hits`, `indexed-families`, `kan-data` | 320 | 288 |
| `universe` | 109 | 116 |
| `theory` (one or more for each rule) | 192 | 161 |
| `evaluation`, `axioms`, `sealed` | 106 | 118 |
| **all** | **1,116** | **1,177** |

- An importer, a development tool, turns AnTT's core text into §3's.
- AnTT's names for refusals are kept (`TypeMismatch`, `BoundaryMismatch`,
  `CofibrationNotEntailed`, …), so the reason is compared, not only the no.
- Fixtures about AnTT's own text (61 expect `Parse`) do not carry over. Each
  one left out is listed with its reason, and so is each *unsupported*.
- Later, an exporter can print our terms as AnTT core text, to ask a real
  AnTT about programs of ours. That needs its Rust build, and stays out of
  fixpt's own suite.

**Agreement is evidence, not proof.** AnTT's own kernels are described as
days old, and only its slower one has a soundness proof, unpublished and for
rules that differ from its document's (`antt/docs/kernel/proved.md`).

**The elaborator** begins as macros and little more: `path`, `com`, clauses
over one argument, implicit arguments solved by first-order unification. It
needs no comparison with AnTT's, which has another surface language. Its
twin is asked only for equal kernel terms.

## 10. Contracts

### 10.1 A first example: the queue

A queue as two lists, with what it stands for. Proposed syntax:

```scheme
(define-type queue (productof (front (listof int acyclic))
                              (back (listof int acyclic))))

(define-logic (model (q : queue)) (list int)
  (append (extract q front) (reverse (extract q back))))

(define push (subr pure ((q : queue) (x : int)) queue
               (ensures r (= (model r) (snoc (model q) x))))
  (lambda (q x)
    (product (front (extract q front)) (back (cons x (extract q back))))))
```

`define-logic` defines something that exists only for contracts: it is
erased, and may use what no program could run. In a contract, `=` between
values that are not numbers is a path.

The obligation, and why it holds:

```scheme
(-> ((q : queue) (x : int))
    (path (list int)
          (append (extract q front) (reverse (cons x (extract q back))))
          (append (append (extract q front) (reverse (extract q back)))
                  (cons x nil))))
```

`(reverse (cons x b))` computes to `(append (reverse b) (cons x nil))`, so
what is left is that `append` is associative, read right to left:

```scheme
(prove push
  (lambda (q x)
    (sym (append-assoc (extract q front) (reverse (extract q back)) (cons x nil)))))
```

`append-assoc` needs induction, so FX-26's prover cannot find it, and z3 is
not to be relied on for it. Then `pop`, and a client proving first in, first
out from the two contracts alone.

### 10.2 From FX types to Formica types

| FX | Formica | when |
| --- | --- | --- |
| `int`, `nat`, `bool`, `unit` | data types of the library | first |
| `(listof T acyclic)` | `(list T)` | first |
| `productof` | `productof` | first |
| a generative type | a data type, one for one | second: see below |
| `mu`, and datatypes that expand to it | through a generative type | second: see below |
| a `pure` procedure that ends | a function | second |
| `ref`, arrays, regions | §10.4 | third |
| reals, continuations, processes | none yet: refused in a contract | |

**Nominal types are FX's generative types** (the user's, 2026-12-29).
Formica's data types are equal only by name, and `mu` types are compared as
the infinite trees they unfold to, so a `mu` type has no one declaration to
be. A `define-generative` has: it is equal only to itself, may be recursive
through its own name, and costs nothing at run time. So each generative type
gives one `data`:

```scheme
(define-generative (tree (a type +))
  (sumof (#:leaf a) (#:node (tupleof (tree a) (tree a))))
  #:seal up-tree #:unseal down-tree)

(data (tree) ((a : (Type 0))) () (Type 0)
  (leaf (x : a) (target))
  (node (l : tree) (r : tree) (target)))
```

The seal of a tagged value is the constructor, and `tagcase` of an unseal is
the eliminator. Run on fixpt at `ea03b377`: a walk of a `(tree int)` is
`pure`, needing no `spin`; two generative types of one shape are refused for
each other; a `(tree nat)` is a `(tree int)` under `+`. What follows:

- **Subtyping has its proof already.** `+` is checked against the
  representation, and a `(proves (<= A B))` lemma is a structural identity,
  so each gives Formica a coercion by recursion on the same shape.
- **Not every generative type is data.** One may take itself to the left of
  an arrow, `(sumof (#:mk (subr pure (bad) int)))`; FX accepts it, and gives
  applying it to itself `spin`. Formica refuses it by its grammar (§7), so
  such a type cannot stand in a contract. A non-regular one has to become an
  index of the `data`, at a higher level.
- **`mu` and `define-datatype`** are structural, so a program wraps one to
  use it in a contract, or says `#:generative` (`docs/fx26.md`, "Generative
  datatypes"; §13, question 6). What is lost is subtyping between sums that
  no one declared, as the README's `closed` below `open`; a lemma then says
  it.
- **The seal is where an invariant is owed**, and the unseal where it is
  known: step 2 of `docs/requests/abstraction-functions-and-math-types.md`
  falls in the same place (`verified-specs.md`, §3).

A program's procedure may stand in a contract when it is `pure`, ends, and
never fails: the condition of `specs-and-counterexamples.md`, §5.

**Recursion.** The kernel has only eliminators. FX-26 shows that recursion
ends by size change, which admits more than structural recursion does. The
first version takes structural recursion alone. Then the ranking wanted by
`TODO.md` §21, item 2, would give well-founded recursion, with the kernel
checking what the size-change search claims.

### 10.3 Where a proof comes from

1. The prover of `logic.rs`, for linear arithmetic: at first trusted as it is
   today, later giving a kernel term.
2. z3, for a counterexample first, or a *trusted* yes (§2).
3. A written `(prove name term)`, checked by the kernel.

The report says which for each obligation: *proved*, *trusted from* whom,
*false* with an input, or *open*.

### 10.4 State, and what effects give

For a procedure that writes, a contract sees each region it may touch before
and after: `(old e)` is `e` read on entry. A region becomes a value in the
obligation, and **the effect says which regions change**. A procedure without
`(write @vault)` gets one value for `@vault`, before and after, so "the rest
is unchanged" is never written and never proved. This rests on the checker's
effects being sound, which joins the trusted list.

Aliasing within a region is not settled by that, and is the design work here.

## 11. Bootstrapping

| step | what runs | what is trusted beyond the rules |
| --- | --- | --- |
| **B1** | the Rust twin; the FX-26 twin, compiled by fixpt | Rust's compiler; fixpt's compiler, runtime and collector |
| **B2** | FX-26's sources under FX27, with no contracts yet | the same |
| **B3** | contracts on the kernel's own parts, checked by the kernel | the same: this finds bugs, and does not remove trust |

Good first parts for B3 are the ones with a short mathematical meaning:
level normal forms, the union-find, substitution.

B3 cannot show Formica consistent: no consistent theory of this strength
proves its own consistency (Gödel). What it can show is that code does what
its contract says.

**Fitting fixpt.** `.fx` files stay under 1,000 lines, so the FX-26 twin is
about one module for each of: terms, reading, printing, levels, cofibrations,
values, evaluation, Kan operations, conversion, checking, data. The Rust twin
is a crate of its own, `fixpt-formica`, with no `unsafe`, and its modules
have the same names.

## 12. Risks

- **Speed.** Cubical terms grow under `hcom`, and AnTT's kernel has many
  devices for it (sharing, bytecode, delayed values). We start without them,
  then measure on `antt/bench/workload`. Each device added must be one that
  can be turned off without changing a verdict.
- **Numbers.** Naturals by constructor make `1000000` a million cells.
  Literals need either binary numbers in the library or arithmetic trusted
  in the kernel, as AnTT offers as an option (§13, question 3).
- **A stage reached late.** Mistakes in K1's conversion may show only in
  K3's rules. Hence all rules first, and the `theory` fixtures.
- **Two kernels fixed twice.** Accepted by the user for what it teaches.
- **AnTT moves, or stops.** It calls itself a research preview, not
  maintained. We pin `3237c1496`, and nothing of fixpt's needs it to run.

**License.** AnTT is Apache-2.0; fixpt is MIT or Apache-2.0. Imported
fixtures, and code that follows AnTT's closely, must keep its notices and
stay under Apache-2.0, in a directory that says so. Writing the kernels from
the rules and not from AnTT's source keeps that to the fixtures *(ours, and
not legal advice)*.

## 13. Questions for the user

1. **What is FX27**, beyond FX-26 with Formica? If types or effects change,
   §10 should wait for it. The kernel need not.
2. **Which twin first?** Recommended: Rust for K1, since its tests can start
   on the fixtures at once, then FX-26 from the rules alone, which tests
   whether the rules are complete. Then swap for K2.
3. **Numbers**: binary numbers in the library, slower and trusting nothing
   (recommended for now), or arithmetic built into the kernel?
4. **May the fixtures be copied into fixpt**, 2,293 small Apache-2.0 files,
   or read from a checkout beside it? Recommended: copied, as translated, so
   the suite needs nothing outside.
5. **Are proofs written in the program's file**, beside the contract, or in
   one of their own? Rattle separates them. Recommended: either, with a file
   apart as the custom, since proofs are long and readers want contracts.
6. **Which way does `define-datatype` lean in FX27?** A keyword chooses
   (the user's, 2026-12-29: "That way existing uses don't break?"; `TODO.md`
   §374): in FX-26 a datatype stays structural unless it says
   `#:generative`. FX27 could lean the other way, `#:structural` keeping
   today's meaning. Recommended: yes, once FX-26 takes both words, so that a
   program can say which it means before the default changes.

## 14. Next

1. The numbered rules, all stages, as `docs/formica-rules.md`, each with the
   row of AnTT's theory it comes from.
2. The importer, and the fixtures sorted by the stage they need.
3. K1, twice.

## Sources

All in `anthropics/rattle` at `3237c1496`, read 2026-12-29, in part:
`antt/README.md`, `antt/docs/overview.md`; `antt/docs/kernel/`: `theory.md`,
`theory-data.md`, `core.md`, `cubical.md`, `hits.md`, `kan-data.md`,
`eliminators.md`, `judge.md`, `proved.md`, `wire.md`; `antt/fixtures/README.md`;
`antt/crates/antt-text/src/lib.rs` (the core format); and
`rattle/compiler/proving/statements/README.md` (Rattle's contracts). They
name as their own sources Sterling's thesis; Angiuli and others, "Syntax and
models of Cartesian cubical type theory"; and Cavallo and Harper on higher
inductive types. None of those was read for this note.
