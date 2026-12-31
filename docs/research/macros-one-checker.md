# One checker for macros: Herman's signatures as FX-26 types

Step 1 of the plan agreed with the user, 2026-12-17. The goal is "to unify
the type systems, rather than have two totally different type systems".
Today a macro's signature is checked by Herman's checker
(`docs/fx26.md`, "Macros, the prototype"; `docs/research/typed-macros.md`)
and its expansion by FX-26's.

The plan:
1. Map every signature construct the tests use to FX-26 types, or to the
   expander, or name it as needing design. This note.
2. Build a sealed library of term types in FX-26, and the elaboration of
   signatures and templates into it, in both front ends.
3. Shadow mode: both checkers on every macro definition, Herman's
   deciding, every disagreement reported, until they agree or each
   difference is decided.
4. Flip: FX-26's checker decides; Herman's is retired. Procedural macros
   then get typed transformers over the same library.

The model behind the plan is `models/typed-macros/`: `EMBEDDING.md` for
what FX-26 can say today, and "Herman and Wand, in FX-26 as it is" for
the soundness argument.

## The corpus

`models/typed-macros/inventory/`: `python3 inventory.py`, then
`tally.py`, `rules.py`, `heads.py`, `ellipsis.py`. They read every `.fx`
test of both crates.

| | count |
|---|---|
| test files read | 1866 |
| macro definitions | 634 |
| `syntax-rules`, signature written (`macro`, `macro/addressed`, `poly`) | 343 |
| `syntax-rules`, signature inferred | 179 |
| procedural (`er-`, `sc-`, `rsc-macro-transformer`) | 60, 24 with a contract |
| trailmarks, syntax types, aliases | the rest |

Of the `syntax-rules` macros, 459 have one clause and 63 several. 70 use
an ellipsis in a template, 72 define something, 25 define a macro, and
24 are recursive. Of those defined with a header saying what to expect,
254 are in programs expected to run (`;; =>`) and 165 in refusals (`;; !`);
103 are in tests without one, run by other means. So the shadow mode has
an oracle on both sides.

An inferred signature is shown only when it is refused, so the 179 are
counted by their clauses; inference uses a subset of the written
vocabulary (no literal kinds, no typed holes).

## Signature constructs, and where each goes

Counts are of the 365 written signatures that use each.

| construct | uses | FX-26 | status |
|---|---|---|---|
| `expr` | 311 | `(code w)` | direct |
| `bvar` | 150 | `(binder w w′)` | direct |
| labels `@`, and `(bind a in b)` | 116, 67 | `b`'s world above `a`'s binder: an index | direct |
| several levels, `(bind L … in b)` | in the 67 | a chain of worlds, outermost first | direct |
| `defn`, `(defn x …)` | 85 | `(form w w′)` | direct |
| a macro defined, `(defn (m (macro …)))` | 25 macros | a macro's binding as a name of the world | **design**, below |
| ellipsis `...` | 54 (+18 inferred) | lists; with binders, a clause list exporting a rib | direct when passed whole; a map when reshaped (below) |
| dotted tails `.` | 21 (+19 inferred) | the list's rest, or a recursive shape | direct |
| `oneof`, `union` | 31 | a choice among shapes (`alt`), as in the model | direct |
| narrowing by earlier clauses | — | the expander picks the alternative; the variable's type is the members left (a narrower sum) | expander |
| `mu`, `letrec-shape` | 18 | a family per named shape, indexed by worlds | **design**, below |
| `export`, `export*` | 9, 5 | what a form's world gains, one level or nested | direct |
| `trailmark`, a kernel's word `(literal x)` | 17 | a `unit` part; the comparison by binding is the expander's | expander |
| literal kinds, `atom`, `data` | about 20 | ordinary FX-26 types of the datum | direct |
| `label`, `id`, `lambda` | 11, 4, 5 | a field name; an identifier; a narrower `code` | direct, small types |
| `desc`, `dvar` | 26, 16 | `(desc σ w)`, binders of descriptions | direct (the model's sorts) |
| `many` | 16 | not a type: a count of placements in the template, by the elaborator | elaborator |
| typed holes `#:type`, `#:effect`, `poly` | 14 | typed code, `(tcode w T E)` | **design**, below |
| `macro/addressed` (Herman's form) | 25 | the same constructs, addressed by path | as above |
| `syntax-type` definitions | 7 | `define-type` | direct |

## What templates make

A template makes almost all of FX-26's syntax: `let` (92 clauses),
`define` (66), `begin` (51), `the` (38), `lambda` (25), `letrec` (16),
`define-type`, `subr`, `tupleof`, `sumof`, `plambda`, `tagcase`,
`moduleof`, `define-generative`, `letrena`, contracts' `requires` and
`ensures`, and `define-syntax` with `syntax-rules` (25). It also makes
uses of the corpus's own macros (219).

So the library cannot be a hand-written constructor per form. But
`macros-kernel.fx` already gives every kernel form a signature in
Herman's notation: 35 named shapes (`formals`, `let-bindings`,
`let*-clauses`, `letrec-bindings`, …) for 103 forms. **One translation,
signature to FX-26 type, serves both**:
- a macro's parameters;
- the constructor of every kernel form and every macro a template uses.

A template then elaborates to applications of constructors typed by
their forms' signatures, and FX-26's checker checks it. The kernel's
signatures are data both expanders already read, so they stay the one
source of binding structure.

## The design problems, ranked

**1. Recursive shapes, and shapes made from others** (44 macros reshape;
the kernel's own shapes are recursive). A named shape with an import into
its tail is a family whose world index changes from one element to the
next. `formals` is one: each parameter in scope of the ones after.
Such families are non-regular, so two of them cannot be compared
structurally (`docs/research/gadts.md`). Two cases:
- **Passed whole**: a use's part handed to a form whose operand has the
  same shape (41 of 118 template ellipses). The types are the same family.
- **Reshaped** (77): mostly projections. From `((x t i) ...)` a template
  makes `(lambda (x ...) …)` and `(go i ...)`. A projection keeps a
  family's world indices, so one `map` in the library, written and
  trusted once, covers it. Zips of two of a pattern's ellipses come as
  one list already.

**Decided** (the user's "Okay", 2026-12-17): **a shape's family is its
graph, up to equivalence.** A shape is a regular graph: finitely many
nodes, each back edge a `mu`. The tests' written signatures are mostly
acyclic (291 of 365), but 20 of the kernel's 28 named shapes have a `mu`
(`formals`, `let-bindings`, `exprs`). The procedure:
1. Normalize the binding annotations, pushed inward through unions and
   recursion as Herman's import normalization does.
2. Minimize the graph, merging bisimilar nodes, as an automaton is
   minimized.
3. Key the minimal graph by a canonical traversal, its labels and the
   `mu` variables numbered by position.

Two shapes are one family exactly when their keys are equal; a `mu` and
its unrolled form share one. For a DAG this is hash-consing.

Each key becomes one **nominal** family, a generative type with world
parameters. It is non-regular where its world index changes from one
element to the next, as FX-26 allows: such a family is compared by name
and arguments, by its variance, never unfolded (`gadts.md`, N1 and N2,
built). FX-26's checker never compares two different world-indexed
families structurally.

Shapes that differ but carry the same data, a family and another that
reads it, are related by an N3 lemma, checked once as an erased identity
coercion by FX-26's checker. A real projection, from `((x t i) ...)` to
`(x ...)`, is no coercion; it is a `map`, ordinary FX-26 code over the
library's eliminators.

**2. Macros that define macros** (25). A template's `define-syntax` makes
a macro whose own template is checked at each use of the outer one
today ("Each use's definitions are checked where it is"). As code, it is
a definition form whose binding is a macro of a signature: a name in the
world of that sort, and a staged check. That needs designing before
step 3 can cover these.

**Decided** (the user's, 2026-12-19, "try B first, and only fall back on A
if we discover some insurmountable hurdle"): the defined macro is checked
once, statically, where the macro that defines it is checked, not at each
use of it (A, Fixpt's staged check of 2026-11-15, which Herman's theory
does not have: his dissertation, §7.3.3, leaves macro-defining macros
open). Built as step 2f, below.

**3. Typed holes** (14) are Layer 3 (`(tcode w T E)`). Today's check of a
typed template, a hidden FX-26 definition over its holes, is already
FX-26's checker; the unified form changes what it is given, not who
checks it. It comes after the untyped core.

**4. `many`, placed once** (16), stays a count the elaborator makes. FX-26
has no affine types, and it is not part of the Herman–Wand criterion.

**5. Procedural macros** keep their per-use contract until step 4. The 24
with contracts are the first candidates for typed transformers.

## Step 2: the translation, and what Herman's checker does that it must

Read from the code (`macros.rs`'s `STy`, `Bind`, `Delta`, `Env`, `Level`;
`macros/hygiene.rs`), 2026-12-17.

**What a shape already is.** `STy` is Herman's `σ`: `Expr`, `Lambda`,
`Bvar`, `Id`, `Data`, `Type`, `Label`, `Dvar`, `Kind`, `Defn`, `Rules`,
`Item`, `Nil`, literal kinds, kernel words, trailmarks, pairs,
`Import(σ, β)`, `Export(σ, β)`, `Mu`, `Var`, `Many`, typed holes, `Union`.
`Mu` and `Var` are numbered de Bruijn's way already, and a shape is
compared by its structure. A binding `β` is a rib of `(address, δ)`, a
ribcage of ribs and exported cages, or the names of a module
(`Bind::Shape`). `δ` is `none`, `var`, `dvar`, `place`, `rib`, `env`, or a
macro's binder of a signature (`Delta::Syntax`).

**How it checks a template.** It aligns the template with the signatures
of the kernel's forms and the macros it uses. Each pattern variable must
be placed where its form takes its syntax type, and in the scope of the
bindings its signature declares, "no more and no fewer". Herman's shadow
restriction holds besides. The expander renames the template's own
binders and aliases, never the use's binders: hygiene for the use's
names comes from that exactness, as in Herman and Wand's T-PBody.

**So the translation must not weaken across the use's binders.** The
model let code of `s` stand in `s1` whenever a binder linked them. That is
sound only because its expander renames every binder apart, which
Fixpt's does not. Two ways:
- **A. Mirror Herman.** Worlds made by a use's binders are unrelated to
  each other: code of `s` is code of `s` and nothing else. Only the worlds
  the template makes itself (`fresh`) lie above their parent, so a use's
  code may be placed under the template's own binders, which are fresh.
  This gives exactness and the shadow restriction both: in Herman's `K`,
  `(lambda (a) (lambda (b) a))`, the reference to `a` is code of `a`'s
  world where code of `b`'s is wanted, and is refused.
- **B. Rename the use's binders apart** in the expander, as the model
  does, and let worlds weaken. This accepts strictly more, the shadow
  restriction's refusals among them. It changes the expander, and the
  shadow mode would show it as disagreement everywhere it matters.

A first, since the shadow mode measures agreement with Herman; B later,
if wanted, as a deliberate relaxation. It accepts more and refuses
nothing A accepts, so it breaks no program.

**Found besides** (not in step 1's count, as only the kernel's signatures
use them):
- **A module's names, `Bind::Shape`.** `with` and `include` bind what a
  module's type gives, known only from the module's type. The world a
  `with`'s body is in depends on a value's type. Of everything here this
  is the one with no counterpart in the model. Reported as not translated
  until designed.
- `Delta::Env`, `Delta::Place`, and the syntax types `Item`, `Type`, `Kind`:
  to be mapped with the kernel's signatures.

## What step 2 starts with

The translation, signature to type, written once and applied to:
- the kernel's signatures (`macros-kernel.fx`), all 103 forms; every one
  must translate, or be named as not yet;
- then the 365 written signatures of the tests.

Run in shadow mode from the first day: a signature that does not
translate is reported, not refused, so the counts above become the
measure of progress. Problems 1 and 2 are decided before their macros
are counted as covered.

The model covered `expr`, `bvar`, `bind`, `defn`, clause lists,
descriptions, alternatives and keywords. It did not cover Herman's
general imports and exports by path, ribcages beyond `let*`'s, or
families from user shapes. Those are where step 2's design work is.

## Step 2b: definitions, and worlds one binder at a time

The user's "Okay", 2026-12-18, after a look at higher-order abstract
syntax (HOAS) for what it says here.

**What HOAS confirms.** In HOAS a definition followed by the rest is
`let e (λx. rest)`: a definition binds over its continuation, and binding
is one variable at a time, `λx. λy. …`. Parametric HOAS (Chlipala 2008),
`∀V. term V`, is what `fresh` already is for a template's own binders:
rank 2 over a new world. The staged languages took the same path
(MetaOCaml's binders, environment classifiers, close cousins of worlds).
HOAS would also read a use's "`x` binds in `body`" as `body : binder →
code`, which hides the use's names. That is option B, against decision A,
and against what macros look at (literals, names compared or made, a
list of binders walked). So worlds for what a use gives, HOAS-style
`fresh` for what a template makes.

**Built** (both front ends, `macros/worlds.rs`, `macros-worlds.fx`):
- (a) A definition's result is the world after what it exports, `(form w0
  wE)`: the root export its signature says, or, where the pattern is one
  part whose shape exports (`begin`'s definitions, `define-rec`'s group),
  what that part defines. `(define x e)`: `x : (binder w0 w1)`, `(form w0
  w1)`.
- (b) A world is reached one binder at a time: a level is a telescope.
  Within one, what the clause exports comes first, then the rest in the
  pattern's order (a level is a set; the order only names the worlds
  between). So `(define x T e)`'s `e` is in a world beyond the result's.

All 37 of the kernel's forms and definitions translate. Of the tests'
clauses, 26 defining macros now say the world after what they define. 42
still say `(form w0 w0)`: their signatures say `defn` and not what a use
defines, which each use's check finds where it is. One "bound at two
places" (`rec-alternating-flat`) was the old level-at-once reading's; it
translates now, and is refused by Herman for another reason, the
template's, which step 2b's template elaboration will meet.

**Next, not built: (c) a description that binds.** In `(define x (poly
(a) τ) e)`, `e` is in the scope of `T`'s binders. HOAS reads `e` as a
function of them, `Λa. e`: a scope inside `x`'s, as FX-26's checker
already has it, so `w0 →x→ w1 →(T's binders)→ w2`, `e` in `w2`, the rest
in `w1`. A pattern variable's description does not know its binders
until a use gives them, so they need a type of a description that exports
a world, as a compound part's `(shape w0 wT)` does. Today `(desc w0)`.

## Step 2b: families and their constructors

The user's "Go for it", 2026-12-18, on the elaboration's design (a hand
probe first: `let1`'s template elaborated into constructors checks and
runs in FX-26 as it is, and the same template with `e` and `body` swapped
is refused, `argument 3 is a (bindings w0 w1 w1), where a (bindings w1 w1
w1) is expected`).

**Three indices for a family that exports**: `(shapeK here from to)`,
`here` the world its parts are in, `from` and `to` what its binders take.
`let`'s bindings need them apart: inits code of the outer world, binders
chained from one world to the next. At a part, `here` and `from` are
mostly one, `(shape0 w0 w0 w1)`.

**Each family's constructors are its members' types**, its `mu` unfolded,
each member translated as a clause is, the family itself `shape0`. What a
member exports is chained from a world of its own; where its parts are in
the scope of what it exports (`lambda`'s formals, `let*`'s clauses,
`begin`'s definitions), from theirs, `here` and `from` one. A member's
kernel words (`else`) are no parts: the constructor writes them.

`let`'s bindings, as the probe had them by hand:
```
member 0: () → (shape0 w0 w1 w1)
member 1: (binder w1 w2) (code w0) (shape0 w0 w2 w3) → (shape0 w0 w1 w3)
```
The kernel's forms reach 12 families, 29 members; every one translates,
in both front ends alike.

**Found, not yet handled: a family in the scope of its own binders.**
`letrec`'s bindings, `(import letrec-bindings (rho (A rib)))`: each lambda
sees every binding. The part's declared environment does not hold its
own rib, so its lambdas come out code of the outer world. To be looked at
with the elaboration of `letrec` templates, against what Herman's
template check does there.

## Step 2b: the library, generated

Both front ends write the library as FX-26 text from the translations
(`worlds.rs`'s `library`, `macros-templates.fx`'s `kernel-library`), the
same text, character for character, and it checks with both checkers
(`tests/macros_both.rs`):
- each sort of syntax a sealed generative type over what the expansion is
  made of: `m-code`, `m-lambda-code`, `m-ident`, `m-desc` (one world),
  `m-binder`, `m-dbinder` (two, over `symbol`), `m-form` (two);
- each family `m-famN`, numbered by its shape's text in order, one world,
  or three if it exports;
- each constructor (`k-let`, `kd0-define`, `m-fam5-1`, …) a `define*` of
  its translated type (a union's member `i` `ki-n`, `kdi-n`, `ui-m`, the
  place a field of its own, never read out of the name), whose body builds what the transcriber builds: its
  signature walked, pairs `cons`ed, words quoted, each part unsealed.

`k-let`:
```
(define* k-let (poly ((w0 type) (w1 type))
                 (subr pure ((m-fam5 w0 w0 w1) (m-fam3 w1)) (m-code w0)))
  (plambda ((w0 type) (w1 type))
    (lambda (p0 p1)
      ((proj up-m-code w0)
       (cons 'let (cons ((proj down-m-fam5 w0 w0 w1) p0) ((proj down-m-fam3 w1) p1)))))))
```
66 constructors, 7 sorts, 12 families, 164 lines. A world is an FX-26
`type` parameter, as in the probes.

## Step 2b: templates elaborated

`macros/elaborate.rs`, and its FX-26 twin `macros-elaborate.fx`, which
says the same text (`tests/macros_both.rs`). A template is matched against the library's constructors'
signatures by its structure, each part elaborated at its parameter's
type; worlds are proposed by unification and written out with `proj`
(FX-26 infers no world only a result has). The proposal decides nothing:
FX-26's checker checks the annotated whole. The library gains a prelude
(`macros-library-prelude.fx`): a reference to a use's binder, `m-ref`,
code of the world just after it and no other (decision A); a free name or
literal, `m-free`, code of any world; a written description; a `lambda`,
or an expression part, where a form takes one (Herman's leniency, its
use's checked where it is); an identifier part as an expression.

Where a signature says `defn` and not what a use defines, the world after
what the template defines is its result, proposed; so is where a binder
starts when no part is in its scope. The world after a use's binder is
always its own.

**Measured** (the tests' `programs/macros`, each macro's clauses
elaborated, checked with the library by FX-26's checker, and set against
Herman's verdict on that macro's definition; 2026-12-18):

| | macros |
|---|---|
| verdicts agree | 110 |
| Herman refuses, FX-26 accepts | 20 |
| Herman accepts, FX-26 refuses | 0 |
| not elaborated yet | 186 |

Not elaborated: parts of a type the library has not yet (`list-of`,
`binders`: ellipses, 62), a template's own binders (`fresh`, 43),
definitions of other shapes (28), families of the macros' own shapes
(19), uses of macros (18), forms the kernel has no signature for (6),
descriptions with parts (6).

The 20 disagreements: 8 the module macros' rules for free names, 5 names
taken, 2 value errors found at a use inside a template (the verdict's
proxy, the refusal inside the macro's form, counts them), 2 labels
written as keywords, 1 `many` (an elaborator's count, problem 4). And 2
that are binding structure: **a rib and its nesting are one world under
(b)**: a signature saying `{a, b}` one rib, a template nesting `a` then
`b`, reach the same world, so FX-26 accepts what Herman refuses. They
differ only where a use gives `a` and `b` one name (a rib's duplicate,
a nesting's shadowing).

**Decided** (the user's "1 is fine here", 2026-12-18): a rib and its
nesting are one world, a deliberate relaxation the shadow mode records.
It is K's worry (a binder that may shadow another) raised by the use's
code, not the template's: K itself, a reference the template writes under
another binder, is refused (`m-ref` gives code of the world just after its
binder). And in Fixpt as it is a rib and its nesting mean the same even
with a name repeated: `let` gives the later binder (`(with2 (x x) x)` is 2
either way, α-renaming either binder keeps it), so accepting the nesting
opens no capture. A use repeating a name where a rib is declared misuses
the macro; refusing it there (a rib-making form refusing a repeated
binder) was a question of the language, raised, not decided; decided
since (the user's "Option 1", 2026-12-20): refused, see "A rib in the
template's order" under step 2g.

**Where each front end elaborates.** The Rust one elaborates each clause
as it checks it, the FX-26 one each clause of a macro once it is defined,
where the parser runs the macro's templates' checks (`macros-elaborate.fx`
sits above the expander and the library; the clause check is below them).
So the FX-26 one says no elaboration of a macro defined in a `module`, of
one an expansion defines, of a definition refused, or of a second
instance of a file's macro; each it says, the Rust one says alike. To
close the gap, the elaborator would move below the expander's clause
check, the library made once for it from above.

## Step 2b: a template's own binders

The user's "Go ahead", 2026-12-18. A template's own binder is made by
`m-fresh`, rank 2 (`macros-library-prelude.fx`): a world `fN` of its own,
its binder an `m-own`, a sort of its own. Only an `m-own` weakens
(`m-weaken`): code of the world before it placed under it. A use's
binders are `m-binder`s, which never weaken, so a template placing code
under a use's binder its signature does not put it under is still
refused, decision A kept by the types themselves. An own binder stands
where a form takes a binder through `m-own-binder`; a clause that makes
one says `(maxeff gensym spin)`.

By hand first: `my-or`'s `(let ((t a)) (if t t b))`, elaborated with `b`
weakened, checks and runs to `(let ((tt x)) (if tt tt y))`; with `b` not
weakened it is refused, `argument 3 is a (m-code w0), where a (m-code
f0) is expected`, Herman's verdict on a template that places `b` under
`t` unsaid.

The elaborator finds a template's own binders in a first pass, then
elaborates with them known: a reference is code of its own world, and
code (an expression part, an identifier, a reference to a use's binder)
placed under own binders is weakened through each.

**Measured**: 128 macros agree (110 before), the same 20 disagreements,
none refused that Herman accepts, 168 not elaborated. Not yet: a part not
code under an own binder (3; families need weakenings of their own), an
own binder in what a use defines (a defining macro's hidden name), a
description's own binders, an own binder bound twice.

## Step 2b: ellipses

The user's "Okay", 2026-12-18, after discussing groups against a
parameter per variable, and how variables at several levels of one
ellipsis, and nested ellipses, fit.

**A pattern's list by ellipsis is one group**: a parameter of its own,
`%gN`, one value of the signature's family at that place (`let`'s
bindings, `m-fam5`), whose elements' parts are the variables under it.
Variables at several levels of one ellipsis (`rows3`'s
`((g (r c ...) ...) ...)`) are one group whose member holds an inner
group, as the pattern nests. Within one list by ellipsis, the lengths
match by construction. With a parameter per variable they would be
matched only by the matcher, and walked with `car` and `cdr`.

**A template's `T ...` is a loop over the group** the variables in `T`
are of. It is a local recursive function, rank 2 in where along the
group's binders it is, as `hygiene-my-let.fx` was:
- it takes the group apart with the family's eliminator,
  `m-famK-case`, generated with the library: an arm per member, a member's
  own world a world of the arm's;
- it builds the family wanted with `T` and what the rest of the group
  makes (the recursion);
- at the end, what follows the ellipsis is placed at the worlds where the
  group's binders end. The eliminator's `(m-same b a)` says those worlds
  are the loop's, and `m-famK-cast` makes it so. FX-26 has no refinement,
  so a match cannot teach it `a` is `b`. A Leibniz equality,
  `∀f. f b → f a`, can be a parameter's type, but no library code could
  build one without a cast.

Inner groups are walked by loops nested in the outer loop's arm, so each
level's worlds are bound where it is. A template that writes a group's
elements as the pattern has them, of its family (`my-let`'s
`(let ((x e) ...) body)`), passes the group whole.

By hand first, then elaborated (`macros_both.rs`'s
`an_ellipsis_elaborated_checks_and_runs`):
- `((lambda (x ...) body) e ...)` from `((x e) ...)` checks with both
  checkers;
- it runs to `(%app (lambda (a b) (+ a b)) 1 2)`;
- the same as a `let*` is refused, each init placed after the binders
  before it, as Herman refuses it.

**Measured**: 137 macros agree (128 before), 21 that Herman refuses and
FX-26 accepts (the one new, `ellipsis-affine`, is `many`, problem 4), none
refused that Herman accepts, 158 not elaborated. The largest gap is now
groups of shapes the kernel has not (46): families of the macros' own
shapes, keyed by their graphs, are next. Not yet besides:
- a zip of two of the pattern's lists (Fixpt checks their lengths at
  expansion; typed, an eliminator over two groups with an arm that
  refuses);
- a template's own binder under an ellipsis (one in each repetition);
- an ellipsis inside a part written as it is;
- flattening, `x ... ...`, which needs a loop to take the rest it builds
  before.

## Step 2c: a macro's own families, keyed by their graphs

The user's "Tackle the 46", 2026-12-19, as decided on 2026-12-17 (problem
1). Built in both front ends alike (`macros/graph.rs`, `macros-graph.fx`).

**The key.** A shape's graph, a node per constructor with its children in
order and each `mu`'s variable an edge back, is minimized by Moore's
refinement and written back out from its root. Two shapes share a key
exactly when their unfoldings, the infinite trees they stand for, are
equal: a `mu` and its unrolled form share one, and so do two `mu`s for one
cycle. A node's label is all of it but its children, so the key carries
what each `import` and `export` binds; the texts used before did not, and
two families that bind differently could have shared a name. An
annotation's addresses count from the nearest choice around it in the
unfolding (the aligner's `root`), so equal unfoldings mean the same.
Step 1 of the procedure, normalizing annotations, is the reader's already.

**Where `mu`s go.** The canonical shape puts a `mu` only at a choice a path
returns to, and unrolls any other node on the way back. Put at the first
node a path returns to, `(expr . exprs)` would become a `mu` of its own,
and the members built from it would lose their pairs: the eliminator's
tests would no longer tell them apart.

**A macro's own families.** A clause whose parts are of families the
kernel's are not gets them after the library: the closure of their
members' families, each family a sealed type `m-ownN` (numbered by key
text among the macro's own), its constructors, its cast and its
eliminator, all written as the kernel's are. A member that does not
translate, or a constructor that cannot be written, says why the clause is
not elaborated; a family is never written with a member missing, as its
eliminator's last arm would then take that member's data.

**Coercions** (the decided N3 lemma). A family included in another, at the
same worlds, is coerced by an identity, unsealed and sealed again:
`m-own0-as-m-fam11`, `fun`'s formals (typed ones only) where the kernel's
`lambda` takes formals of more shapes. Inclusion is a simulation of the
two graphs, each choice's members each simulated by one of the other's,
and a choice only by a choice, so an annotation's addresses start where
they did.

**Trailmarks** in a macro's own family are words for the library, as the
kernel's `(literal else)` is: written by the constructor, tested by name
by the eliminator. The expander has matched them by binding already.

**Measured**: all 46 now get their families. 7 agree with Herman; 30
stop at gaps already listed (21 uses of macros, 8 ellipses in parts
written as they are, 1 own binder); 9 stop at their own families (6 leaf
parts, `integer` or `symbol`, which have no library type yet; 3 a binder
whose element's other part is in its scope, which the member's
translation refuses). In all, 144 agree (137 before), the same 21 that
Herman refuses and FX-26 accepts, none refused that Herman accepts, 151
not elaborated.

## Step 2d: uses of macros

The user's "Continue step 2", 2026-12-19. A template's use of a macro,
its own recursive use or another's, is that macro's constructor, `u-m`
(`u-m/i` a choice's members): its signature translated as a kernel form's
is, the same translation, its families in the clause's closure (keyed by
their graphs, so `my-let*`'s clauses are the kernel's `let*`'s). Each
macro is checked once against its own signature, so a use is taken at it,
as Herman's checker takes it. A use in an expression wants a macro that
makes one; in a description, one that makes a description; among
definitions, one that makes definitions.

Not yet, each said: uses of macros whose uses define macros (problem 2),
of procedural macros (with or without a contract), of aliases of the
kernel's forms, and of macros with `poly` signatures. A template's own
binder written where a form or a macro reads its name (Herman refuses it)
is not elaborated; nor a list by ellipsis passed whole under the
template's own binder (only code is weakened yet).

The probe's attribution was corrected on the way: a refusal counts against
a macro only where it is in the form that defines it, not at a use of it
elsewhere in the program.

**Measured**: 187 agree (144 before), 16 that Herman refuses and FX-26
accepts (the 10 known, `many` among them; 5 whose uses' expansions never
end, which the expander refuses and the checker does not; `once-they-say`,
`many`), none refused that Herman accepts, 113 not elaborated. Largest
gaps now: ellipses in parts written as they are (17), a template's own
description binders (9) and own binders not names (9).

## Step 2e: descriptions written with parts

The user's "Go ahead", 2026-12-19. A description a template writes with
parts, or with an ellipsis, `(tupleof t ...)`, is a list of descriptions:
a member of the library's family of them, `(mu (oneof () (type . #0)))`,
made a description by `m-famK-desc`, which the library writes beside that
family. Each word in it is a description written (`m-free-desc`), each
part one a use gives, each nested list another such description, and a
`t ...` a loop over the group, as in a family's list (step 2b). A label
part is written where a `sumof`'s or `productof`'s item, `(label type)`,
has it, and nowhere else yet.

Not yet, each said: a part under a description form that binds, or names
values (`poly`, `dlambda`, `mu`, `dletrec`, `moduleof`, `select`,
`globals`, `restrict`, the `load-moduleof`s, a procedure type's
`(x : T)` or its `requires` and `ensures`): its parts are all of the
list's one world, which such a form would not keep.

**A description part is placed whatever its scope**, as Herman's checker
places it (`Aligner::placed`'s `(Type, Type)`, which compares no scopes):
its names are resolved where the expansion puts it, by FX-26's checker.
`define-data` places its fields' descriptions under the use's binder of
the type, where its recursive variants name it. A description of one
world where one of another is wanted is moved, `m-desc-moved`. A
description proposes no world: the move is a term of its own, decided
when the clause is written (itself if its worlds are one as proposed),
and a world left open at a move is, after all else, proposed the world
on its other side. Before, a description's world proposed by
unification fixed `letrec`'s world after its binders to the one before
them, and its `lambda`'s parameters were refused.

**Measured**: 200 agree (187 before), the same 16 that Herman refuses and
FX-26 accepts, none refused that Herman accepts, 100 not elaborated.
Largest gaps now: a template's own binders not names (12) and own
description binders (10), both `define-data`'s among them.

**A binder is a name** (the user's "Go ahead", 2026-12-19). The elaborator
takes the first of a form's or family's signatures that a part's structure
fits; a binder fitted anything, so a typed parameter, `((a int))`, was
taken as the untyped `lambda`'s, the list `(a int)` its binder, and said
"a template's own binder not a name". A binder now fits a name alone.
Behind it were 12 macros: 6 now agree (3 of them refused, as Herman
refuses them); the rest show their own reasons (a template's own binder
under an ellipsis, or bound twice; `with`). One, `define-data` of a
family, would be refused where Herman accepts it: a list that binds, each
element in the scope of those before it (`define-type`'s parameters),
made of one whose signature binds nothing, whose binders' worlds cannot
chain. It is said not yet. **Measured**: 206 agree, the same 16, none
refused that Herman accepts, 94 not elaborated.

## Step 2f: macros a template defines

The user's "Go ahead", 2026-12-19, as decided above (B). A template's
`(define-syntax n [σ] (syntax-rules …))` is a definition from the world
where it is to the one after its binder `n`: `m-define-syntax` (or
`…/sig`, its signature written), its transformer what the expansion writes,
`m-rules` (`m-rules-word`, `m-rules-pair`), each name of the template in it
code of the world where the `define-syntax` is (`m-code-rules`), as
Herman's check places a use's part there.

**The defined macro, checked once.** Its signature is the one the outer
signature says a use defines by that name, `(defn (n (macro σ)))`, else
the one the `define-syntax` writes; none, not yet (inference later). Each
of its clauses, its `(... ...)` read as its ellipsis, is aligned with that
signature as any macro's clause is, and elaborated into a **witness**
beside the outer clause: a definition of the type the signature gives the
clause, `m-clause-K-I`, which FX-26's checker checks. The names the inner
template takes from outside it (the outer use's parts, the outer
template's own binders and the names from further out) are its first
parameters, each code of a world `oK` of its own, made code of whatever
world the inner use's is by one coercion, `m-from-def`: **a name from
outside the defined macro is read where the `define-syntax` is**, which the
expander's hygiene makes so (below). The witness is checked for every
outer part at once, so for every use of the outer macro. Nested
definitions recurse: `def-mk`'s three levels are three witnesses.

The expansion is the `define-syntax`'s text; the witnesses are its type,
as every clause's elaboration is beside its text (the flip, step 4, checks
the elaboration and expands the text). Not yet: a defined macro of no
signature written, a procedural one, a `poly` signature, a pattern
variable of it the template's name too (the outer transcriber writes the
use's part there), a template's `...` in it, a name from outside it where
no expression is wanted.

**A clause that does not fit the defined macro's signature is refused
where the outer macro is defined** (the user's "Let's try B for now",
2026-12-19), by the shared check both front ends run on a macro's
definition (`Macros::inner_fit`, `macros-defines.fx`'s `inner-fit!`): each
`define-syntax` by `syntax-rules` in a template, whose signature is said
or written, its signature read and its clauses' patterns aligned with it,
as a macro's own are with its own; so an outer macro never used is refused
too, which Fixpt's own staged check of 2026-11-15 (not Herman's, whose
model has no macro-defining macros) accepted
(`defn-defines-macro-said-other`, refused at `def-adder`). A clause whose
pattern names a name of the patterns around it is still held to it where
a use defines it: the outer transcriber writes the use's part there.

**Extended to a name bound as no macro** (the user's "Let's extend B to
def-five", 2026-12-19): a name the signature says a use defines as a macro
of σ, `(defn (n (macro σ)))`, is bound by the template only by
`define-syntax` (its clauses held to σ as above) or by a use whose
signature says it defines a macro of σ there; any other binding of it,
`(define name 5)`, is refused where the macro is defined
(`defn-defines-macro-said-value`, refused at `def-five`), as the
elaboration refuses it (a `(m-macI a b)` where a binder is wanted), not
at a use (`syntax_held`, "its expansion does not"). The template's
aligned nodes say it: each use's export, a name a pattern variable, by the
δ its signature gives it (`Macros::clause`, `macros-defines.fx`'s
`syntax-kept!`).

**`FIXPT_MACRO_CONFIRM`** (on unless 0, both expanders): the assumption
confirmed as each expansion's aliases are resolved. An alias of an alias,
`%~T2:…%~T1:x`, is a name an expansion wrote into a macro it defines; its
meaning was fixed where the macro of `T1` is defined, and it would be read
where the macro of `T2` is: refused unless the two are one place (the top
level, within, a module's inside; a file by its hidden global; a module by
its tag). Found on the way: the expander keeps the assumption by
construction, an alias in a template never aliased again (`macros.rs`'s
template actions), so the check holds on every program; shown to fire on
an expander broken on purpose, `FIXPT_MACRO_TEST_REALIAS=1`, which reads a
file's macro's `limit` as the importer's, 6 for 13, unchecked
(`tests/macros_confirm.rs`, `fixpt-cli`'s `import_with_syntax.rs`).

On the way: a clause's families and its defined macros' are closed once,
the clause's first, in both front ends (Rust's was closed per clause, which
would have added members twice); and the FX-26 elaborator's state moved to
`macros-inner.fx`, beside the defined macros' alignment, its witnesses
elaborated after the outer clause (its state is global), the same text.

**Measured**: 215 agree (206 before), the same 16 that Herman refuses and
FX-26 accepts, none refused that Herman accepts, 85 not elaborated. Of
the 13 macros that define a macro, 5 agree (`def-mk`'s three levels
among them); 6 have no signature written, 1 is procedural, 1 a clause that
does not fit. The 5 macros that use such a macro and then the macro it
defines wait for the defined macro's binder to carry its signature.

## Step 2g: uses of the macros a use defines

The 5 macros that use a macro whose uses define a macro, and then the
macro it defines (`via`, `twisted` twice, `def-both`, `pair-of`), need
the defined macro's binder to carry its signature, and two gaps of step
2b closed (the user's "Go for it", then "Let's extend B to def-five. Then
take the two remaining gaps", 2026-12-19).

**A binder of a macro of a signature has a sort of its own.** For each
signature σ among the clause's (its own signature's, its uses', its
defined macros', and theirs, to a fixed point, sorted by their texts),
the library has `m-macI`, sealed over the binder's name, what defines one
(`m-macI-define`, `…/sig`), and the template's own binder made one
(`m-own-macI`). A use of it is a constructor of the signature `(bvar .
σ)`, `m-macI-use`, its head a reference to the binder of the world the
use is at (`m-mrefI w`): a use's binder's just after it
(`m-macI-ref`), through the template's own binders (`m-weaken-mrefI`); a
template's own binder's wherever it is in scope (below). A reference is a
sort apart from the binder, so no reference can be bound again: a binder
claiming a later world, defined where an earlier one is, would let what
follows it name what is not bound there. A use of a macro whose uses
define a macro, other than where its own parts are, is not yet.

**A use's binder placed past the template's own binders**
(`m-weaken-binder`, `m-weaken-macI`: `(m-own a f)`, `(m-binder a b)` to
`(m-binder f b)`), as `(define v (+ w 1))` after `(def-definer my-def)
(my-def w 3)`. Sound: `b` is a world of the clause's type, rigid, so no
code of `f` reaches it (no weakening crosses a use's binder, decision A);
what code of `b` names is the use's, which cannot name an own binder,
whose name is fresh, or the template's own binders by a reference
(below), which a use's binder cannot capture.

**An own binder found by its scope.** A template's own binder bound
again (`lt`'s `x`, `m`, inside `(def-adder m 5)`'s scope; a `lambda`'s
parameter `inc`) is a parameter of its own in the clause's definition,
`inc/f1`; a name is read as the innermost own binder of it where it is
used, found by the worlds from there back, each made by a binder from the
one before. So the elaborator resolves names as the binding structure
does, and the definition's own scopes are its worlds'.

**An own binder referred to past a use's binder**, as `(define w (inc 1))`
after `(define v …)`: by evidence that the world is in its scope, `(m-in f
w)`, made of the binders between (`m-in-refl`, `m-in-own`,
`m-in-binder`, `m-in-macI`), consumed only by references to own binders
(`m-own-ref`, `m-own-macI-ref`), never a use's binder's: a use's binder
may capture a use's name, never a fresh one. Through own binders alone a
reference is weakened as before (`m-weaken`).

On the way: the first pass that finds the own binders stops where it
fails, so an own binder after that was read as a free name (`m-free`) in
the second; the passes now repeat until no own binder is new. A reference
to a use's binder past another of its own rib (a `define-rec` group's
member in the scope of those after it), which Herman accepts by the rib's
names being one each, is not yet, so `define-parity` is not refused; one
past a binder of another rib (Herman's `K`) is still refused. Rust kept a
use's binders whose signature failed to translate; dropped now. The
FX-26 side: a macro's own library moved to `macros-library-own.fx`
(above `macros-templates.fx`), the scope lookup and the clause's
parameters to `macros-inner.fx`.

**Measured**: 220 agree (215 before), 17 that Herman refuses and FX-26
accepts (`twisted`'s flip, besides the 16: Herman's reading of heads by a
fixed point finds `(m 2)` read two ways, where the worlds read it as the
`lt`'s parameter `m`, an application), none refused that Herman accepts,
79 not elaborated. `def-five` now agrees (B, extended). Of the 5 targets,
`via`, `twisted` (rounds) and `pair-of` agree; `def-both` is not yet, a
rib whose binders the template defines in another order than the pattern
has them (`m` before `v`), an open question; a new program,
`defn-own-past-use`, agrees.

**A rib in the template's order: tried, and reverted** (the user's
"Revert reorder alone for now", 2026-12-20; what follows is what was
tried). It bought one program's agreement with Herman, `def-both`,
whose signature can as well list `m` first, at the price of a retry in
both front ends and of the refusal below, which it needed to be sound.
`def-both` is not yet again; the refusal of a repeated name stays, as a
rule of the language.

(The user's "Ok", 2026-12-20, to
ordering a rib's binders as the template defines them). A rib a use
defines (its result `(form a b)`, its binders one after another from `a`
to `b`) is translated as a nesting, in the pattern's order. The binders
of a rib are bound at once, and no part is at a world inside the rib, so
every order of the nesting is the same world (a rib and its nesting are
one, 2026-12-18). Where the clause is not elaborated in the pattern's
order, it is elaborated again with the rib reordered: the binders the
template bound, in the order it first bound each, then the rest in the
pattern's (`worlds::rib_permuted`, `rib-permuted`). It is tried again
until it is elaborated or an order repeats; if none works, the last
attempt's reason is reported. The reorder is refused when a part sits at
a world inside the rib, when the rib's binders are not one each, or when
the rib has fewer than two. The clause's type then states the reordered
rib: for `def-both`, `(m-binder w1 w2) (m-mac0 w0 w1)`, and `(m 10)`,
the `define`'s init, is code of `w1`, where `m` is defined.
**Measured**: 221 agree, 17 disagree, 78 not elaborated; `def-both`
agrees, nothing else moved. Of the 5 targets, 4 agree; `twisted`'s flip
is accepted where Herman refuses.

**The reorder's premise failed, and a repeated name in a rib is now
refused at a use** (a review asked for by the user, then the user's
"Option 1", 2026-12-20). The argument was "nothing is ever placed
between a rib's binders". It holds only while a use gives a rib's
binders distinct names. With a name twice, which order is real decides
which binder wins, and the 2026-12-18 argument (`let` gives the later
binder) covers only the pattern's order. A reordered witness states the
template's order, while the macro's use constructor (`u-NAME`) states
the pattern's. A template elsewhere that refers, after the use, to the
pattern's last binder then means a different binder than its types say.
`defn-rib-repeated-outer`: `(outer x x c)` gave `c` = 7 where `outer`'s
types say 5, accepted without a word; with distinct names, 5.

Each use of a macro whose signature says it defines a rib is now
checked, before its expansion, for a name the rib has twice in one
namespace, and refused if it has one (`Macros::rib_once`,
`rib-repeated?`). The namespaces are values' (`var`, `place`, a
macro's binder) and descriptions' (`dvar`, `place`), so a type and its
constructor may still share a name. Every use is checked, including the
ones a template makes, which alignment trusts. So for any use that is
expanded, the rib's names are distinct, its binders shadow none of
each other, and every order of the rib is the same world. Names are
compared as symbols, marks aside; that refuses more than it must,
never less. With the reorder reverted, it is not needed for soundness
(in the pattern's order the later binder wins, as `let`'s); kept as a
rule of the language, a use naming two of a rib alike being a mistake. The shadow probe moves no verdict (226 agree, counting the
two new programs' macros, 17 disagree, 78 not elaborated). Herman
accepts the uses, his ribs' names being one each by assumption, not
check.

## The 17 disagreements reviewed (2026-12-20)

The user asked for a review of the 17 macros FX-26 accepted and Herman
refused, before the flip makes them accepted. An adversarial review
classed them; its findings were checked by running them. The breakdown
step 2b gave for them (free names of module macros among them) was stale.
The actual breakdown:

- **A hole, closed: a place's binder and a description's had one sort**
  (`desc-place-undeclared` `with-arena`). `letrena` binds a description
  and a value of it, `(rho (A place))`. `letregion` binds only the
  description. Both were translated `dbinder`, because a world's edge is
  keyed by the name alone, so `k-letrena` and `k-letregion` had one type.
  Both directions went wrong:
  - signature `dvar`, template `letrena`: the use's value of that name is
    captured;
  - signature `place`, template `letregion`: Herman refuses it, FX-26
    accepted it, and the use's `a` silently resolves to the outer place
    (`(eq? a outer)` gives `#t`). This is now
    `desc-place-as-region.fx`.

  A place is now a sort of its own, `pbinder`: a name one rib of a
  declared environment binds in both namespaces (`places_in`,
  `places-of`). Its references are `m-pref` (code of the world just after
  it, as `m-ref`) and `m-pdref` (a description of that world).
  Step 2b's "2 that are binding structure" likely counted this one beside
  `with2`. The 2026-12-18 argument does not cover it.
- **References to description binders, elaborated** (the review found
  two macros Herman accepts and FX-26 would refuse: the binder was
  written where a reference is wanted). A use's description or place
  binder referred to in a description is `m-dref` or `m-pdref`, of the
  world just after it, and *not* moved as a description part is. A
  description with parts that mentions one is elaborated at the world it
  is wanted at, not at a world of its own moved there. So a reference
  outside its scope (`desc-bad-scope`) or past another binder (Herman's
  K, `desc-shadow`) is refused for that reason. Under the template's own
  binder it is not yet, there being no weakening of descriptions.
  `desc-place-refs.fx` runs the three references.
- **Checks the flip would lose outright, to keep before it:**
  - **`many`** (`twice`, `ellipsis-affine`, `many-chain-refused`): a
    part placed where it may run more than once. Only Herman's clause
    check counts it; the elaborator's count (problem 4) was never built.
  - **Labels as keywords** (`bare-label`, `desc-moduleof`): only the
    aligner checks it. The elaboration writes a label as quoted data,
    assuming it is not renamed.
- **The probe's attribution, not Herman's checker** (9: the six loops,
  `nested-error`, `template-arithmetic`, `macro-over-global`). The
  refusals are the expander's at a use, or the definer's, located inside
  the `define-syntax` form. The definitions alone are accepted, and these
  checks survive the flip.
- **Sound:**
  - **`with2`** is the recorded relaxation (2026-12-18). It holds:
    `let`, `let*`, `lambda`, `letrec`, `tagcase` arms and `plambda` each
    take the later of a repeated name, which is what the nesting in the
    pattern's order says. It depends on every rib-making kernel form
    doing so; `define` ribs and `define-type` parameters were not tested.
  - **`twisted`'s flip** is a false alarm of Herman's fixed point (his
    "no flips" rule, about termination). The worlds' reading is the
    expander's: done by hand, it gives 100.

**Before the flip**, besides what step 3 finds:
1. ~~keep the `many` count, as a pass of its own~~ (done, below);
2. ~~keep the labels-as-keywords rule, in the elaborator~~ (done, below);
3. ~~decide where the transcriber's renaming instructions come from once
   alignment is gone, and run `twisted` inside a template then~~ (done,
   below).

Note also that the shadow probe reads only `programs/macros`.

**Measured**: 227 agree, 16 disagree (the 17 less `with-arena`), none
refused that Herman accepts, 81 not elaborated. `desc-bad-scope` and
`desc-shadow` agree for the right reason now. They had agreed by
accident: the binder written where a reference is wanted. Two templates'
own place binders say so instead of "own description binder".

**The count and the labels, in the elaborator** (the user's "Go ahead",
2026-12-20). A clause the elaborator refuses now says `refused: ` and
why, beside `not elaborated: `. Herman's messages are kept, so a refusal
reads the same whichever checker decides.
- **The count** (problem 4). The translation records the pattern
  variables placed once at most (`Said::affine`; the pending clause's
  twelfth field in FX-26): those that are not `many`, not a `pure` typed
  hole, and of a kind an expression may be in, as Herman's count has
  them. Before elaborating, a syntactic pass over the template
  (`placed_once`, `placed-once`) refuses one placed twice, or under more
  ellipses than its pattern has it. A pattern variable's every
  occurrence in a template is a placement, so the template's syntax
  says it. While elaborating, a part a constructor's signature says is
  `many` (`many_parts`, `many-flags`, which depend only on the signature,
  in the order `fits` finds the parts) is elaborated inside a `many`
  depth, where one of them placed is refused. The kernel's signatures
  have no `many`: only macros' uses do.
- **Labels.** A part a form's signature says is a tag or label must be
  written as a keyword or be a pattern variable (`labels_written`). In a
  description the template writes, a `moduleof`'s `val`, `abs` or `desc`
  label must be a keyword or a pattern variable (`moduleof_labels`). As
  in Herman's `fits_shaped`, a label part no longer fits a word the
  kernel's forms read by name (`else`), so an arm `(else …)` is the
  `else` arm's member, not a label's.

**Measured**: 233 agree, 11 disagree (`with2` and `twisted`'s flip,
deliberate; the nine the probe attributes to the macro), none refused
that Herman accepts, 80 not elaborated (`desc-moduleof-bare-abs` now
refused, as Herman refuses it). `the_elaborator_refuses_counts_and_
bare_labels` holds the six refusals.

**`many` kept, as it is** (the user, 2026-12-20: "we cannot express many
atop our non-macro type system.... we can keep it, I guess, but i don't
want retaining it to distract us"). The count stays in both checkers as
built above, a rule macro signatures state and nothing outside macros
does. It is not extended, and nothing ahead depends on it. The user's
2026-12-18 remark about linearity was about binding once (affine binders
in the model), which was dropped. It was not about `many`.

**Where the renaming instructions come from, and heads read in order**
(the user's "Go ahead", 2026-12-20). Herman's walk (`Macros::clause`;
FX-26's `template-actions`) does three jobs. It checks binding shape. It
produces the transcriber's renaming instructions. And it makes the checks
that are not about binding shape: that each `...` says how many times it
repeats, that what a template defines matches its signature, B, a name a
nested use binds and does not say it defines, and a file macro's free
names. So at the flip the walk stays, as the expander's resolver: it
produces the instructions and makes those checks, and only its
binding-shape verdicts are retired. The elaborator runs only when
`FIXPT_MACRO_WORLDS=1` and does not elaborate every clause yet, so it
cannot feed the walk before the flip.

`twisted`'s flip needed the walk to read heads as the elaborator and the
expander do. It does now: in the order the template is written, each head
decided once by the binders around it and before it (`typed-macros.md`,
"Decided: a template's heads read in order", which replaces the fixed
point's rounds and its "no flips" rule). The flipped `twisted`, run, gives
100 in both front ends (`defn-heads-flip.fx`).

**Measured**: 241 agree, 10 disagree (`with2`, deliberate; the nine the
probe attributes to the macro), none refused that Herman accepts, 81 not
elaborated. `twisted`'s flip now agrees. The new `back`
(`defn-heads-before`) is not elaborated: its `lt` is read as a free name,
which the elaborator takes for the template's own binder of `lt` where it
is not yet bound.

## Step 3: shadow mode, on (2026-12-20)

The user's "Turn on shadow mode", 2026-12-20, on by default ("On by
default (Recommended)").

Every `syntax-rules` clause is now elaborated as it is checked
(`FIXPT_MACRO_SHADOW`, 1 by default; 0 turns it off). Its elaboration
is checked by FX-26's checker after the library, and Herman's checker
still decides. Each macro the two judge differently is said, one line on
standard error:

```
fixpt: shadow: `with2`: Herman's checker refuses it, and the one checker accepts it
fixpt: shadow: `m`: Herman's checker accepts it, and the one checker refuses it: …why…
```

A macro with a clause not elaborated yet says nothing. Both front ends'
elaborations are judged by one function (`macros/shadow.rs`,
`verdicts`):
- **The Rust front end** judges each definition as it is made
  (`Macros::define_written`), checking each elaboration with the Rust
  checker in a scratch scope over a checker of its own that has checked
  the library, once on each thread (`shadow::rust_check`). A definition is refused when Herman's
  checker refuses any clause, and judged on the clauses elaborated up to
  that one. An inferred signature tried again is judged as the second
  try has it.
- **The FX-26 front end** cannot call its checker from inside its
  expander. So its accepted macros' elaborations are kept as it says them
  (`%macros:worlds`, kept rather than written when only shadow mode asked
  for them), and a refused definition's clauses are kept too
  (`worlds-refused!`, where they were dropped). After its checker is done,
  `syn::check_with_fx26_checker` asks for those (the entry
  `elaborator-said` "refused"; the entry was `kernel-worlds`, which it
  still is for "" and "library"). It checks each elaboration with the
  FX-26 checker after the library as the FX-26 expander writes it.
- `fixpt check` runs the Rust checker twice and the FX-26 one once, so
  it says each verdict once, after.

The cost: in the Rust front end, one library check (about 0.12 s) for
each thread that defines a macro, then a few milliseconds for each
clause. The FX-26 checker has no scratch scope and starts afresh at each
program, so the FX-26 front end checks the library (about 0.14 s) for
each program that defines a macro (only in `fixpt check` and the tests).
The first try, checking the library for every elaboration, doubled the
release suite's CPU time; this way it is up 17% (2088 s to 2435 s), and
the suite took 3 min 29 s. Programs
have about one macro each: 324 clauses in 300 programs here; the Kayak
snapshot has 547 `define-syntax` forms in 375 files, at most 18 in one;
Heist has 176.

**Measured**: over `programs/macros`, both front ends say the same
verdicts on every program, and the only one is `with2`, which was
decided (2026-12-18). The nine disagreements the probe attributed to the
macros (the loops, `nested-error`, `template-arithmetic`,
`macro-over-global`) are not disagreements: Herman's checker accepts
those definitions, and shadow mode judges definitions, not uses.
`shadow_mode_says_only_what_is_decided` (in two halves) holds this.
`FIXPT_MACRO_SHADOW` goes with shadow mode, at the flip. Until then,
`macro_trust`'s tests turn it off (the user's "I'm okay with that",
2026-12-20). They start a process for each program, each of which
checked the library again: 275 s to 806 s in the debug suite, its longest
test. What they compare, the expansion, shadow mode does not touch. A new
disagreement fails it until it is decided and listed (`SHADOW_DECIDED`).

## Step 3: a template's `with` (2026-12-21)

The user's "Okay go ahead", 2026-12-21, after a probe. Herman's checker
lets a template write `with` one way only: `(with module name)`, or
`(with #%fx name)` and `(with #%toplevel name)` (`macros.rs`, `Mode::Template`);
a `with` around a body it refuses. Every `with` in a template in Fixpt,
the Kayak snapshot (`b88c3c8e26`) and Heist is that one. Its name is
looked up in the module alone (`with-value-missing`), so it is in no
scope of the template's: a label, as `extract`'s is. So the elaborator
needs nothing of what the module gives, and the dependent case, the
world in a `with`'s body made by a module's type, never reaches it.

**Built**: a third list in `macros-kernel.fx`, `template-forms`, for the
elaborator's library alone: `(form with (expr data))`. The module is
code; that it is a name, a binder's or a use's, is Herman's walk's to
say (`(id data)`), and stays so at the flip. The library also takes the
`scope-forms` that bind nothing, as Herman's walk does in a template
(`bloblet-ref`'s). Both front ends write the library alike. On the way:
the Rust elaborator wrote a quoted name bare and the FX-26 one between
bars where it would not read back (`'|#%fx|`); both write it as the
machines' writer does now, but the unit, which Rust's reader keeps as a
name (`#u`).

**Measured**: 245 agree, 75 not elaborated (81 before): `less-of`,
`max-fn` (the module the template's own parameter, under three of its
own binders), `size-of` (`#%fx`), `call-more` and `field1`. One new
disagreement, decided: `less?` (`with-value-free`), whose module is a
top level's. Herman's walk refuses it as "not yet", the expander being
unable to resolve it; the one checker accepts it. At the flip the walk,
staying the resolver, refuses it still, so nothing unsound is let in.


## Before the flip: the corpora measured, the refused programs sorted (2026-12-21)

The user's "Okay resume macro checker unification work", 2026-12-21,
`TODO.md` §364's steps 1 and 2. The probe (each file's macros
elaborated as they are defined, each elaboration checked after the
library, Herman's verdict read from where the program is refused) over
`programs/macros`, the Kayak snapshot (`b88c3c8e26`, its 377 files that
define a macro, a module file's `module-parameters` form dropped) and
Heist (`737ddc08c0`, 529 files), copied apart.

**Two elaborator bugs found, both in Heist's `kit/macros.fx`**, the only
places where Herman's checker accepted and the one checker refused (37
of Heist's disagreements, its files loading that one):
- `do-each` and `map-each`: a use's binder in the `lambda` of the
  template's own `letrec`. The elaborator infers worlds left to right,
  and reached the `lambda` before the rest of the bindings, `()`, which
  says the bindings are in the `letrec`'s inner world, `go`'s: it put the
  `lambda` outside, and the clash after was left for the checker. Now,
  before a member's parts, the worlds the rest's constructors say are
  found (`tail_worlds`, `tail-worlds!`): no part elaborated, only the
  equalities any elaboration has. Elaborating the rest first instead
  changed the order the own binders are made in, which broke 11 clauses.
- `let-fields`: a use's binders repeated by an ellipsis inside the
  template's own `let`, their rib from where the use starts. A list by
  ellipsis passed whole there was not elaborated; a loop over one now is
  not either ("a list by ellipsis repeated under the template's own
  binder, its worlds from outside it"), where it was elaborated with the
  clash left. `infer-do`'s `my-do` goes with it, from agreeing to not
  elaborated: Herman refuses it, and the one checker had refused it by a
  term no elaboration of the loop could make right.

Tests: `letrec-own-use-binder.fx` (elaborated, agreeing, runs),
`ellipsis-own-use-binders.fx` (not elaborated, runs).

**Measured after**, the macros each file defines or loads, counted once
for each file:

| | agree | not elaborated | disagree |
|---|---|---|---|
| `programs/macros` | 244 | 76 | 12 |
| Kayak snapshot | 260 | 86 | 16 |
| Heist | 485 | 137 | 17 |

Every disagreement left is the probe's: a use refused, which it blames
on the macro (the loops, `nested-error`, `template-arithmetic`,
`macro-over-global`, the copies of these test programs the other two
hold; Heist's `three`, whose defining use both front ends refuse; four
module files' macros, which refer to the parameters the probe dropped),
or decided (`with2`, `less?`).

**The not elaborated, by reason**, over the three corpora, each macro
once: the template's own binders under an ellipsis (16); a use's binder,
a list by ellipsis, or a part not code, under an own binder (12);
description and place binders a template makes (18); parts of literal
types and a macro's families over them (25); a use of a procedural macro
in a template (13, Kayak's and Heist's alone); macros a template defines
without a signature (10); a procedure type's named parameters, a
description that binds around a part (6); a few of one each. About a
dozen pieces of work, not one for each clause.

**The refused programs' 34 sorted**, by whether the one checker must say
the refusal at the flip:
- About binding shape, the one checker's (10): `defn-heads-before`,
  `defn-rib-repeated`, `defn-rib-repeated-outer`,
  `desc-subr-free-in-spec`, `desc-subr-repeated-self`,
  `ellipsis-binders-differ`, `ellipsis-earlier`, `ellipsis-outside`,
  `ellipsis-every-scope`, `lambda-dependent-repeated`: most the own
  binders under an ellipsis, two ribs.
- Not about binding shape, the walk's after the flip (16): `...` in a
  macro a template defines, a name defined already, a procedural macro a
  template defines, `define-generative`'s conversions, `define` made in a
  template, a definition not made, a macro making an expression for a
  description or the other way, ellipsis depth, lengths and no driver,
  literal kinds (`leaf-trailmark`, `leaf-wrong-kind`), a template binding
  `if` or `when2`, `typecase` of no signature.
- A literal part's sort (2, `leaf-as-expr`, `narrow-uncovered`); a macro
  a template defines without a signature (2); an inferred signature shown
  (4, `infer-shown-*`, a macro's own `mu` family, `my-let*`'s union).

## Own binders under an ellipsis (2026-12-22)

The user's "Go ahead", 2026-12-22, `TODO.md` §364's step 1. A template
like `listed*`'s, `(let* ((t e) ...) (list t ...))`, makes a fresh `t`
in each repetition: each a world of its own, after the one before, so the
world where the clauses end, where the body is, is one no type written
before the loop can name. The elaborator writes the loop the hand probe
showed, made general (`Elab::own_loop`, `own-loop`; `Term::OwnLoop`,
`t-own-loop`):

- The loop is rank 2 in the world where its repetition is (`iN`); each
  repetition makes its binder there (`m-fresh`) and recurses at the
  binder's world (polymorphic recursion).
- What it makes is the type of the form whose part the list is (the
  `let*`'s code), none of the loop's worlds; it is told what to make of
  the list and where it ends by `k`, rank 2 in that world (`eN`). The
  first `k` is the form, the list its part `%clN`; each repetition's is
  its repetition put around the rest, then the `k` before.
- Each is given the references to the binders made so far, at the world
  where it is: a list of code (the family of `%app`'s operands, which
  every library has), each weakened past each new binder (`%pushN`).
  The form's parts after the list have it as the group of `t`, so `t
  ...` there is that list, and `(f t) ...` a loop over it.
- Code of where the loop starts is made code of where it is by a lift it
  is given (`%liftN`; `%lifteN` where the list ends): the `let*`'s
  expressions, each in the scope of the binders before, and an own
  binder made before the loop.

The list's worlds are read from its family's members, no form named:
where a repetition is, the world the repeated member's binder starts at;
where the list ends, the worlds the family's end says are that one; the
rest the list's throughout (a `let`'s scope). So `let`, `let*` and typed
`lambda` parameters fit. Not elaborated yet ("not yet"): two binders in a
repetition, a part after the repetitions, a group that binds, and
`letrec`'s bindings, which fit the types but refer to binders made after
them, which no weakening reaches. None is met in the corpora.

Two refusals about binding shape are the one checker's now, in Herman's
words: the binder referred to outside its repetitions (`ellipsis-outside`:
its group placed under fewer ellipses), and in its own repetition before
it is bound (`ellipsis-earlier`: where the repetition is, the name means
the repetition before's, or one around the loop in the first).

Measured over the three corpora (the probe as in "Before the flip"):
`listed`, `listed*`, `last` and `summed` agree in each, no disagreement
new, none lost.

| | agree | not elaborated | disagree |
|---|---|---|---|
| `programs/macros` | 248 | 72 | 12 |
| Kayak snapshot (`b88c3c8e26`) | 264 | 82 | 16 |
| Heist (`737ddc08c0`) | 489 | 133 | 17 |

`define-data` now goes on to a use's description binder, `name`,
referred to inside the loop over the use's binders, where no evidence
reaches past them yet ("not yet", step 3's); `pairs`, once its second
binder is found by a later pass, to two lists repeated together (step 7).
Tests: `own_binders_under_an_ellipsis_elaborated_check_and_run`
(`macros_both.rs`: `let`'s and `let*`'s check with both checkers and run,
each binder a name of its own), `programs/macros/ellipsis-fresh-lambda.fx`.

## Parts under an own binder (2026-12-22)

The user's "Do step 2", 2026-12-22, `TODO.md` §364's step 2: a part of a
use placed under the template's own binder that is not an expression.
Before, only code was weakened there (`m-weaken`); now each part the
corpora place there is, in both front ends.

- **A family's value of one world** (a list by ellipsis passed whole,
  `(my-or r ...)` under `my-or`'s `t`; a family's part, `and-then`'s
  `rest`): weakened by the family's map, `m-famK-weaken`, written beside
  the clause (`Elab::weaken_maps`, `weaken-maps`). It takes the value
  apart by the family's eliminator and makes each member again, its code
  weakened (`m-weaken`), its binders placed past the own binder
  (`m-weaken-binder`), its descriptions moved, its family parts by their
  own maps, a part of the member's own world as it is. FX-26's checker
  checks it as it checks the clause: nothing is trusted that `m-weaken`
  and `m-weaken-binder` are not. A family part of no weakening
  (`ident`, `lambda-code`, `form`, a description's or a place's binder)
  is "not yet"; none is met.
- **A loop over a list of one world** placed there (`(list t r ...)`):
  the list's worlds are proposed the own world before its parts are
  elaborated, so the parts are weakened.
- **A use's binder whose start no signature says** (a defining macro's,
  `(begin (define count …) (define name …))`): proposed to start before
  the own binders, a world the clause's type can name, and placed past
  them (`m-weaken-binder`); before, it was proposed the own world, which
  no clause's type may hold.
- **A use's binders by ellipsis placed under the own binder** (Heist's
  `let-fields`, `(let ((p e)) (let ((x (extract p k)) ...) body))`): no
  map can weaken a family that binds, since the world where its binders
  start changes, and an empty list ends where it starts: the eliminator
  says the group's end is where the group starts, and the list placed
  would need its end to be the own world, a world no type before the
  list can name. So it is a loop of its own (`Elab::use_loop`,
  `use-loop`; `Term::UseLoop`, `t-use-loop`), as step 1's own binders
  are: the form around the list is told it and where it ends (`k`, rank
  2 in that world), with code of where the group ends made code of there
  (`%lifteN`). With elements, the first is taken apart, its binder placed
  past the own binder, the rest an ordinary loop from the world after it,
  and the list ends where the group does. With none, it ends where it
  starts, and the body is cast to where the group starts by the
  eliminator's word (`m-code-cast`, new in the prelude, the same trust as
  a family's cast, in the direction the eliminator says) and weakened
  past the own binder.

Measured over the three corpora (the probe as in "Before the flip"): no
disagreement new, none lost.

| | agree | not elaborated | disagree |
|---|---|---|---|
| `programs/macros` | 255 | 65 | 12 |
| Kayak snapshot (`b88c3c8e26`) | 273 | 73 | 16 |
| Heist (`737ddc08c0`) | 512 | 110 | 17 |

Left of the step's cases: `my-do` (refused by Herman) places its own
`loop` past the use's binders, code from before them, which reaches
there by no lift ("not yet"); `h1` (refused too) goes on to its own
binders in what its uses define. Tests:
`parts_under_an_own_binder_elaborated_check_and_run` (`macros_both.rs`:
each case checks with both checkers and runs, `let-fields` with fields
and without), `programs/macros/ellipsis-own-use-binders-placed.fx`.

## Own description and place binders (2026-12-22)

The user's "Go ahead", 2026-12-22, `TODO.md` §364's step 3: a binder of a
description or a place the template makes itself, `(plambda ((a type))
…)`, `(letregion r …)`, `(letrena r …)`, `(define-type cell …)`, `(define-type
(box (a type)) …)`, `(define-effect calm …)`, `(define-generative c …)`.

- **Made fresh as a value's is**, by `m-fresh`, and of the same token,
  `m-own`: the weakening past an own binder is sound because its name is
  fresh, whatever namespace it binds in, so `m-weaken`, the families'
  maps and the `m-in` steps serve every sort as they are. A use's code
  under `letrena`'s place is weakened past it as under a `let`.
- **Bound** by `m-own-dbinder` or `m-own-pbinder` (the prelude), where the
  kernel's signature wants an `m-dbinder` or an `m-pbinder`.
- **Named in a description** by `m-own-dref`: a description of the world
  where it is named, with the evidence that the binder is in scope there
  (`m-in`, as `m-own-ref`'s), and not moved as a description part is, so
  a template that names its own region past its `letregion` is refused
  by FX-26's checker. A place named in an expression is code by
  `m-own-ref` or `m-ref`, as a value's own binder is. A description with
  one in it is elaborated part by part (`desc_parts`) at the world it is
  wanted, as one naming a use's description binder is.
- **Namespaces are the elaborator's**: `Elab::scope` (`scope-of`) looks
  among descriptions' names or values', a place's in both, a binder of
  the other only a step back. The checker checks the scope of what the
  elaborator says a name refers to, not the namespace (CLAUDE_CHOICES.md
  291).

Measured over the three corpora: the step's nine cases agree in each (the
Kayak and Heist corpora's are copies of Fixpt's tests, with
`import-with-syntax/poly.fx` the tenth); no disagreement new, none lost.

| | agree | not elaborated | disagree |
|---|---|---|---|
| `programs/macros` | 264 | 56 | 12 |
| Kayak snapshot (`b88c3c8e26`) | 283 | 63 | 16 |
| Heist (`737ddc08c0`) | 522 | 100 | 17 |

Not yet, none met: an own description or place binder under an
ellipsis; one named before the elaborator reaches its binder; a walk to
one back over a use's description binder, which `m-in` has no step for
(the evidence then is of the binder's own world, and the checker judges).
Test: `own_description_binders_elaborated_check_and_run` (`macros_both.rs`:
`plambda`, `letrena`, `define-type` check with both checkers and run; a
region named past its `letregion` refused by both).

## Kernel parts the library lacked (2026-12-22)

The user's "Start step 4", 2026-12-22, `TODO.md` §364's step 4
(CLAUDE_CHOICES.md 292).

- **Literal parts are data.** A part of a literal kind is a `datum` to
  the library, as `label`, `kind` and `data` were. Not the kind's value
  type: a use's integer may be a bignum, and the kind is the walk's to
  check, not binding shape. Placed as an expression, it is refused by
  FX-26's checker, as Herman refuses it (`leaf-as-expr`).
- **A family of data alone, under `quote`.** A family whose syntax type
  has only literals, `()`, trailmarks, labels, data, and pairs and
  choices of them is made its datum by `m-famK-datum`, written beside
  the clause when used, as the weakening maps are. It unseals what the
  expansion is made of, the trust a family's cast takes, and gives a
  datum, which binds and names nothing. Wider would be wrong: `with`'s
  label is `data` too, and an expression there is refused.
- **Own binders in a description around its parts.** `(poly ((a type))
  (subr pure (a t) t))` with `t` a use's description: what the
  description binds is the template's own, fresh, so no part can name
  it, and the parts are moved as any description part is. Elaborated so
  when every part mentioned is a description part; a use's binder, a
  family's value, a list by ellipsis or a template's own description
  binder there is not yet.
- **An alias of a kernel's form** (`(define-syntax also-if if)`) is the
  form's constructors in the library, as the expander makes its use the
  form's.

| | agree | not elaborated | disagree |
|---|---|---|---|
| `programs/macros` | 276 | 44 | 12 |
| Kayak snapshot (`b88c3c8e26`) | 299 | 47 | 16 |
| Heist (`737ddc08c0`) | 540 | 82 | 17 |

Left: a use's binder bound in a description the template writes
(`box-sig`, `define-sum`, `define-capped`, `define-poly`). The kernel's
signatures say nothing of descriptions' forms; elaborating these needs
them, each form's scope rule, which is a design. `define` and `typecase`
in a template have no signature and are refused by the walk. Test:
`kernel_parts_elaborated_check_and_run` (`macros_both.rs`).

## Descriptions' forms (2026-12-23)

The user's "Go ahead", 2026-12-23, to phase B without its exporting
description (CLAUDE_CHOICES.md 293). The forms of descriptions that bind
or name values have signatures in the kernel's notation, a table of their
own, `description-forms` (`macros-kernel.fx`), read by the elaborator's
library alone; Herman's walk kept its rules by hand (`desc`, `desc_subr`),
till it read the table too (below, "Every form by its constructor").

- `subr`, `->`, `->*`: the parameters as `lambda`'s formals are, each
  `(x : T)` in scope in those after it, the whole a rib imported by the
  result and the clauses; `(ensures r P)`'s `r` in `P`.
- `moduleof`: its items a chain, each `abs` or `desc` (its label written
  apart, `(abs #:t t k)`, or one name, `(abs t k)`) in scope in the items
  after it; a `val` binds nothing.
- `poly`, `dlambda`: a description's binders over the body; `mu` its
  binder; `dletrec` its bindings over each other and the body.
- `select`, `globals`: a value's name (`id`), a `select`'s label written
  as it is (`data`), as `with`'s is.

A specification's proposition is an `expr`: its names values' references,
checked by scope as code's are; any other name and a call's head the top
level's, written as it is. The library writes an application in it as it
writes one in code, `(%app < 0 b)`: what it builds is the witness, and
the expansion is the transcriber's. A `union` in the table is an ordered
choice (a parameter `(x : T)` before a description, which the notation
cannot tell apart by shape, the checkers' reading).

Where a template's description binds a use's binder or names a part (a
form above, a procedure type that names a parameter or has clauses), its
parts are placed by these scopes (`Elab::desc_parts`, `desc-items`); one
that binds only the template's own names keeps the path it had. Measured
over the corpora (the probe, Rust's elaborations against Herman): agree
now `box-sig` and `define-sum`, in each corpus; Heist's `define-poly`,
which both refuse. The probe reports `define-capped` and the copies of
the old `desc-define-poly` in Kayak's snapshot (`b88c3c8e26`) and Heist
(`737ddc08c0`) as disagreeing: it takes an error inside a template's text
for Herman's refusal of the macro, and these are the checker's refusals of
an expansion (`limit` the top level's; a value naming its type's binder
with no `plambda`, the previous section), shadow mode saying both
checkers agree on each macro. Tests: `desc-forms-given`,
`desc-forms-out-of-scope` (`programs/macros`), and
`description_forms_elaborated_check_and_run` (`macros_both.rs`).

### Every form by its constructor (2026-12-23)

The user's question, "Why isn't elaboration sufficiently uniform and
compositional that those cases just fall out?", and "Do both" to the two
steps answering it. The cases left (a `restrict`, a `select` of a path)
fell between three sources of one set of rules: Herman's rules by hand,
the table, and the whole-description path chosen by a test of whether the
description binds a use's binder. Step one (CLAUDE_CHOICES.md 294): the
test is gone, every description with parts whose head the table has goes
through its constructor; the table gains `restrict` and a path, `(mu p
(union id ((literal with) p data)))`. That needed the library's patterns
not to narrow a name-or-list part to the name (`Macros::library`), an
identifier fitting only a name, a sort's pattern variable where a family
is wanted taken as its member, and `m-free-ident`. No verdict changed
over the corpora. Step two (CLAUDE_CHOICES.md 295): Herman's walk aligns
a description's form against the same table, as it aligns a macro's use
against its signature, in templates and programs; its rules by hand are
gone. The table grew into the forms' whole grammar (a convention, `#:show`,
`productof`, `sumof`, `io`, `(bool …)`, several bodies of a `poly`), a
specification's proposition a sort of its own, `spec`. Two rules of
unions it needed, general: a template's pattern variable at a `union`
placed as the member a name may be, with what that member binds; and of
members alike, the one that reads a word, `(x : T)` before a description.
No verdict of Herman's changed over the 1206 files; the probe is as
before; and an `abs` with `#:show`, which the rules by hand never bound,
now binds (`desc-forms-one-table`).

### A macro a template defines, its signature inferred (2026-12-23)

The user's "If both front ends support inference, why aren't we doing
it". Herman's checker infers the signature of a macro a template defines
only where a use has defined it; the one checker needs it where the
defining macro is defined, and now infers it there, by the same inference,
the enclosing pattern's names opaque parts (CLAUDE_CHOICES.md 296). A use's
part in the defined transformer is `many`, as Herman's `rules` part is.
Agree now: `def-adder`, `def-counter`, `def-lister` (ellipsis), and the
`define-clamper` and `define-ticker` of `import-with-syntax`; 284, 310 and
552 over the three corpora.

## A definition's value binds its type's names itself (2026-12-23)

The kernel's `define`, `define*` and `define-rec` put the binders of
their type's top `poly`s in scope in the value (`(AD rib)`), as the type
checker does. Following that into macros meant a description macro had to
say what its result's `poly`s bind (`(desc (d …))`), a template placing a
use's description at a definition's top had to say its rib in the value
(`(bind (t n) in e)`), and a macro handing a use's description back whole
(`payload`) was held to it at each use: tried (12f833cd) and reverted. The
user's word: for macros and syntax, assume the `plambda`. A value that
names its type's binders binds them by its own `plambda`, the type
checker judging it against the `poly`; `define` binds only its name in
the value. So no description binds into a value, and a macro making one
says nothing of binding. Measured by `fixpt check` over the 1206 files
(`programs/macros`, the Kayak snapshot `b88c3c8e26`, Heist `737ddc08c0`)
against main: one verdict changed, `desc-define-poly` and its copies, a
template writing a `poly` and a `lambda` naming its binder with no
`plambda`, now written with one; `desc-define-poly-unbound` keeps the
old form, its `a` the top level's. The type checker still sees a
hand-written definition's `poly` binders in its value.
