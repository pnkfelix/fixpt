# Key descriptions as type representations: what exists, and how far to specialize

Research note, 2026-12-02, written at the user's request after `eqv?`'s
plan was made a constant (`TODO.md` §325): "the more I hear, the more I
think this sounds like polytypic programming", and "try to capture the
richness of the design space". Nothing proposed here is built. What
exists is described from the repository at the commit that adds this
note; measurements are this machine's (x86_64 Linux, release build),
best of three, on a quiet machine unless said. External work is cited
through `polytypic.md`, whose sources were read for it (2026-09-29); no
source was read again for this note, and anything said of one here is
as `polytypic.md` has it.

## 0. At a glance

- **Fixpt already has a polytypic system, narrow and untyped.** A *key
  description* is a type representation: a small closed language of
  type structure (compared whole, product, sum, pair, named recursion),
  derived by the checker from a type (`(identity-of T)`, `eqv?`'s
  witness). Two generic functions are defined once over it, in the
  runtime: key equality and key hash (`eqtable.rs`). They run by
  interpreting the representation: compiled to a *plan* (a bytecode),
  walked by `Plan::same` and `Plan::hash`.
- **It is `polytypic.md`'s option (b), representations as values**,
  which that note set aside because writing FX-26 code over
  representations needs them typed (a `Rep t` GADT, waiting on N4).
  Fixpt sidestepped the typing by keeping the representation internal:
  only the checker makes one, only trusted runtime code reads one, and a
  program sees only the opaque `(identity k)`. The price: only the
  runtime may define a generic function.
- **The design space has six separate axes** (§3): what the
  representation is; who may define generic functions over it; when a
  generic function is specialized to a type; where specialized code comes
  from; who runs it (the Rust runtime or FX-26 code); and what is
  trusted. §325's three options for tables, `eqv?`'s plan, `equal?`'s
  kinds and `derive` are each a point in it.
- **Recommendation** (§6): keep descriptions as the one representation
  and grow it, rather than add a second; specialize at known types by
  generating FX-26 code from descriptions, one generator per front end,
  shared by every generic function; keep the interpreter for code that
  does not know its type; and leave user-defined generic functions to
  typed representations or dictionaries, later.

## 1. What exists

### 1.1 The representation: a key description

Written by `keys.rs` (`Checker::key_desc`; `k-key-desc` in the checker
written in FX-26), read by `fixpt_runtime::eqtable`. A datum:

| description | means | made of |
| --- | --- | --- |
| `0` | compared by identity (its address) | a mutable object: a pair, `ref`, array, i-cell, a string at a region |
| `1` | by value, as `eqv?` compares | an `int` (a bignum too), `f64` by its bits, `char`, `bool`, `symbol`, `keyword` |
| `2`, `3`, `4` | by contents | a string, a `utf8`, a bytevector, frozen |
| `(5 d …)` | a product, field by field | `productof`, `tupleof`, at `const` or `acyclic` |
| `(6 (tag d) …)` | a sum, by its tag then its value | `sumof` |
| `(7 a d)` | a pair or `nil`, by `car` then `cdr` | `pairof`, frozen |
| `(9 n d)`, `(10 n)` | `d` named `n`, and a use of the name | recursion: a list is `(9 0 (7 e (10 0)))` |

Which of `0` and the rest a part gets is decided by its region: frozen
data by structure, mutable by identity, never frozen data by identity
(`docs/fx26.md`, "Keys by value and by structure"). An abstract type
declared `#:identity-via-rep` is described as its representation, where
the description is derived with the `%keys-` component in view.

### 1.2 Deriving it from a type

- `(identity-of T)`: a witness of type `(identity T)`, the operand
  rewritten to `T`'s description; refused for a procedure, a type
  variable, an abstract type without `#:identity-via-rep`.
- `(eqv? a b)` at `T`: read as `(%eqv? DESC a b)`, `DESC` derived at the
  type the call is instantiated at; refused where `T` is not known
  there, where generic code passes a witness and calls `eqv-by?`.
- Both checkers derive it alike; the description is a checker fact
  (`n-keys`) the compiler written in FX-26 reads.

This is what `Typeable` or PolyP's `Regular` instances do for their
systems, done by the checker for every type that has one, with no
declaration.

### 1.3 Two generic functions, interpreted

- **Compile** (`eqtable.rs`, `Compiler`): a description to a plan, `u32`
  words at offsets, a name the offset of what it names, a sum's tags in
  a vector beside it (§324, step 4).
- **Interpret**: `Plan::hash` folds a key's words into a 32-bit hash
  (FNV-1a's way, MurmurHash3's finalizer once, §325 step 1);
  `Plan::same` compares two keys. Both loop where the representation
  recurses through its last part, so a list is walked with no recursion.
- **Specialized cases** (§325, step 2): a plan that is a list of values,
  or a product of values, is hashed and compared by loops of its own
  (`Shape`), the plan looked at once per operation. A debug build
  checks they give the plan's answers.

### 1.4 Where plans are made, and kept

| user | plan made | kept |
| --- | --- | --- |
| a table (`make-mapping`) | when the table is made | in the table's bytes |
| `eqv?`, before this note | at every call | nowhere |
| `eqv?`, now | as the code is compiled (`%keys-plan`) | in the constant: `(BYTES TAGS DESCRIPTION)`, a datum, so in a `.fasl` and in a body inlined |
| `eqv-by?`, given `identity-of`'s witness | at every call | nowhere: the witness is a value a program may show, so it stays its description |
| the evaluator (`fx-ast-eval`) | at every call | nowhere: it makes no plans |

The plan is a datum so that every path that copies a constant keeps it:
the FX-26 compiler "bakes" a body kept to be inlined, after which its
facts are gone, and a non-datum constant could not be baked into syntax.
A description is a fixnum or a list headed by a fixnum, a plan a list
headed by a bytevector, so the runtime tells them apart by shape; the
operand is always the checker's, never a program's. Which constants are
made plans is the checkers' fact (`n-eqv-plan`): only `eqv?`'s witness,
which no program sees. An `(identity-of T)` witness is a value: a
program may print it (`run/eqtable-keys.fx` does), and every machine,
the evaluator included, must show the same, its description. So a
generic `eqv-by?` still compiles its plan per call; a witness that
carried its plan without showing it would need a representation of its
own (an opaque object, not a datum), which is axis A again.

### 1.5 Measured

| what (3,000,000 operations) | before | now |
| --- | ---: | ---: |
| `eqv?` of two lists of three ints, made anew | 0.70 s | 0.24 s |
| the same, `eqv?` in a small helper the compiler inlines | 0.70 s | 0.24 s |
| `eqv?` of two ints (a description compared whole: no plan) | 0.12 s | 0.12 s |
| Heist's hash-consing table, asked in order (`mapping-ref`) | 0.54 s | 0.44 s |
| casing's hand-written table, the same asks | 0.27 s | 0.27 s |

What is left in `eqv?` of lists, by `perf`: the call-out from native
code (15%), the program's own code (15%), interpreting the plan,
`shape` and the test that it is one (some 17%). In the table: the
call-out (11%), the index's and entries' cache misses, and the plan.

## 2. Reading it as polytypic programming

| polytypic idea (`polytypic.md` §2) | here |
| --- | --- |
| a type representation, `Rep t` | a key description |
| deriving it (`Typeable`, `Regular`, a `derive`) | the checker, for any type with one (`identity-of`, `eqv?`) |
| a generic function, one definition over the representation | key equality and key hash, in Rust |
| interpreting the representation at run time (LIGD, SYB, MLton's `Generic`) | `Plan::same`, `Plan::hash` |
| specializing to a type (PolyP, Generic Haskell) | §325's options; "compile `eqv?` at a known type", not built |
| a representation that is a dictionary ("Generics for the masses") | §325's third option, not built |

`polytypic.md` §5 weighed four options: (a) deriving code per declaration,
(b) representations as values, (c) a polytypic form the compilers
instantiate, (d) run-time primitives over `datum`. It recommended (a),
and read (b) as needing GADTs. What grew since is (b), by another road:
the representation is a value, but no FX-26 code is written over it,
so it needs no type. `equal?` is (d) (`equal.rs`, over `datum`), and its
kinds (`EqualAs`, §326) are a first step of specialization at known
types: `equal?` at `int` runs as `=`.

Two things `polytypic.md` could not see then:
- Higher kinds were built on 2026-10-04 (its §2.5 F, marked stale), so
  a functor-generic function can now be written with its `fmap` passed
  as a dictionary; what PolyP has and FX-26 still lacks is a type-case
  over a type's structure that the compilers instantiate.
- Descriptions exist: a representation language both checkers derive
  alike, a compiled form, an interpreter, and a format in images and
  `.fasl`s. Whatever is chosen next can build on them.

## 3. The axes of the design space

Each axis is a separate choice. Today's point on each is marked *today*.

### A. What the representation is

1. *Today*: an **untyped description**, a datum, internal. Cheap, closed,
   both checkers agree on it; no program can write code over it.
2. A **typed representation**, `Rep t` (`polytypic.md` §2.5 H): FX-26
   code could then walk it, so a library or a user could define a
   generic function. Needs N4 (refinement, existentials), a view of
   labelled rows, and effects computed from types.
3. A **dictionary**: the representation *is* the operations, `(product
   (hash …) (same …))`, composed by combinators per type former
   (`int-key`, `(list-key k)`, …; `polytypic.md` §2.5 C). Needs nothing
   new in the type system. The witness `(identity k)` could be one.
4. **None at run time**: code generated per type (`derive`, §325's first
   two options); the description used once, by a generator.

These mix: a description can be the generator's input (4) and the
interpreter's (1) at once, as it would be with item C.3 below.

### B. Who may define a generic function

1. *Today*: **only the runtime** (Rust, trusted): key equality, key hash.
2. **The standard library, in FX-26**: needs A.2 or A.3, or a trusted
   interpreter written in FX-26 over the untyped description.
3. **Programs**: needs A.2 or A.3; with A.3 a user's generic function is
   a combinator family, with A.2 a function over `Rep t`.

The generic functions worth having (`polytypic.md` §6.1): equality,
hash, `->datum`, `compare`, printing; then `map`, `fold`, `copy`, which
need a result region. Of these, equality and hash exist; `equal?`
(over `datum`) is a third, written separately.

### C. When a generic function is specialized to a type

1. **Interpreted, the plan made at each call**: `eqv?` before this note;
   the evaluator.
2. *Today, for tables*: **interpreted, the plan made once per table**.
3. *Today, for `eqv?`*: **interpreted, the plan made as code is
   compiled**, kept as a constant.
4. *Today, for two shapes*: **interpreted by a loop specialized to a
   shape** (lists and products of values): specialization by hand, in
   the interpreter, for its commonest programs.
5. **Compiled per type, ahead of time**: FX-26 code generated from the
   description, run as any code is (`derive`; §325's first and second
   options; "compile `eqv?` at a known type").
6. **Compiled per type, lazily**, at a description's first use, by the
   runtime: a JIT's way. Considered and not proposed: nothing about a
   run makes the code better than what the type already says, and the
   runtime would need a code generator of its own for each machine.
7. **Passed as a dictionary, specialized where it is known** (decision
   4): one copy of a generic function, given a dictionary; a compiler
   may specialize it at a known dictionary, as it does at a known lambda
   today (one level; a recursive dictionary unrolled needs a partial
   evaluator).

### D. Where specialized code comes from

1. **The compiler, at every site whose type it knows** (§325's first
   option): automatic, invisible; needs code made after checking, kept
   with the program.
2. **A form the program invokes** (§325's second option,
   `define-mapping-ops`; `derive`): explicit, named bindings, the code
   in the program's module, checked as any code; the type written out
   (a built-in macro) or resolved (a checker form).
3. **Library combinators** (A.3): written once, composed per type; no
   generator at all.

### E. Who runs it

1. *Today*: **the Rust runtime**, trusted, reached by a call-out from
   native code (about 11 to 15% of the runs measured).
2. **FX-26 code**, compiled by every machine, native where the machine
   is: no call-out, and a compiler may inline it.

The constraint between E and A: the runtime's tables are Rust. A
dictionary of FX-26 closures (A.3) given to a Rust table would be called
back from Rust at every hash and compare, a re-entry dearer than the
interpreter. So A.3 pays only once table operations are FX-26 code
too: dictionaries and FX-26 tables come together, or not at all.

### F. What is trusted

| point | trusted |
| --- | --- |
| today | the runtime's interpreter, and that a description is the checker's (the operand no program writes) |
| C.5 by D.1 (§325's first option) | the generator, and a few internal primitives reading a table; or, generated as checked FX-26 (as `derive` is), only those primitives' types and one representation cast for `#:identity-via-rep` |
| C.5 by D.2 (the macro) | the primitives' types, the cast; the macro's own derivation checked against `identity-of`'s once, at load |
| A.3, B.3 | nothing new: combinators are checked FX-26 |
| A.2 | a typed type-case, a new rule in K26, with a proof |

### G. What must agree

- **A hash shared between implementations**: wherever generated code
  and the runtime touch one table, their hashes agree bit for bit
  (`%eqtable-hash` and a cross-test on every machine, §325 item 3). The
  32-bit hash was chosen so that FX-26 code makes it with no bignum.
- **Both front ends**: a description is derived alike by both checkers
  (today); a generator would exist twice, its output comparable as text.
- **The layout**: generated code that reads a table makes the table's
  layout a contract (`layout.rs`, `layout.fx`).

## 4. The points already proposed, placed

| proposal | A | B | C | D | E |
| --- | --- | --- | --- | --- | --- |
| today's tables | 1 | 1 | 2, 4 | – | 1 |
| today's `eqv?` | 1 | 1 | 3, 4 | – | 1 |
| `equal?`'s kinds (§326) | – | – | 5, for atoms | 1 | 2 |
| §325, first option: generated lookups | 1 → 4 | 1 | 5 | 1 | 2 |
| §325, second: `define-mapping-ops` | 1 → 4 | 1 | 5 | 2 | 2 |
| §325, third: key dictionaries | 3 | 2 | 7 | 3 | 2 |
| `derive` (`polytypic.md` §6) | 4 | 2 | 5 | 2 | 2 |
| a typed `Rep t` | 2 | 3 | 1 or 7 | – | 2 |

## 5. What each axis costs, as far as measured

- **C.1 to C.3**: making the plan once instead of per call took `eqv?`
  of lists from 0.70 s to 0.24 s (§1.5). Making it per table was §324's
  step 4 (1.69 s to 0.54 s, with the layout).
- **C.4**: shape loops, 0.50 s to 0.44 s on the table benchmark, 1.24 s
  to 1.20 s asked in a new order each pass.
- **E.1 against E.2**: the call-out is some 11 to 15% of each run; a
  generated loop would also let the cache misses of consecutive lookups
  overlap, as casing's do (0.27 s against 0.44 s). Expected for C.5 at
  a table: 0.30 to 0.35 s, not measured.
- **A.3 without C.7's specialization**: not measured. An indirect call
  per part of a key, and the knot through a recursive type (`spin`,
  `(read @globals)`); a prototype in scratch would say (§325, third
  option, "measure first").
- **A u64 hash in FX-26** was fast only where native code kept it raw
  (two cases where it did not: §325 item 4); the 32-bit hash avoids
  depending on that.

## 6. Recommendation

1. **One representation.** Keep descriptions, and grow them where a new
   generic function needs more (`->datum` would need a product's field
   names and a sum's tags, which a description has only for sums).
   Do not add a second, parallel representation for `equal?` or
   printing.
2. **Specialize at known types by generating FX-26 code from
   descriptions** (C.5, E.2): one generator per front end, its input a
   description, its output checked FX-26, shared by every generic
   function: key equality and hash first (`eqv?` at a known type, a
   table's lookup), then `equal?` at a type, `->datum`, `compare`.
   Which of D.1 and D.2 delivers it is §325's choice; D.2 first is less
   magic and needs no code made after checking.
3. **Keep the interpreter** for code that does not know its type (a
   witness passed as a value) and for the runtime's own tables, with its
   plan made once (C.2, C.3) and its common shapes looped (C.4).
4. **Dictionaries (A.3) only with FX-26 tables**: measure the prototype
   first; worth it if a dictionary-passing table, unspecialized, lands
   near casing's, since it would serve generic code with nothing trusted.
5. **User-defined generic functions later**, by A.3 (combinators, no
   type-system change) before A.2 (a typed `Rep t`, after N4).

## 7. Open questions for the user

1. Is a generic function a program may define (B.3) a goal, or are the
   standard ones enough? It decides whether A.2 or A.3 is ever needed.
2. D.1 or D.2 for the first generator, or both (D.2 first)?
3. Should `equal?` over `datum` and key equality converge: one generic
   equality, `datum` one more description?
4. May a description grow beyond what tables need (field names, for
   `->datum`), or should a second derivation serve printing?
5. Is the evaluator to make plans too (it interprets, so it gains only
   the compile), or stay the plain oracle it is?

## Sources

As `polytypic.md` lists them (PolyP, Jansson and Jeuring; Hinze's
polykinded types; Cheney and Hinze's lightweight generics; Hinze,
"Generics for the masses"; Lämmel and Peyton Jones, SYB). None read
again for this note. Fixpt: `crates/fixpt-runtime/src/eqtable.rs`,
`crates/fixpt-fx26/src/keys.rs`, `crates/fixpt-fx26/src/compile-facts.fx`
(`c-quoted`, `c-keys-baked`), `TODO.md` §317, §322, §324, §325, §326.
