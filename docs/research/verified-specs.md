# Models, invariants and ghost state: what FX27 could take from Rattle

Status: research and proposals, 2026-12-29; of §9, step 1 is built, outside a
`module`. The user's question: Rattle has "features … oriented around writing
specs and proving implementations meet those specs", abstraction functions,
ghost variables for representation invariants, history variables, "maybe
prophecy variables"; "what are analogues we could adopt in a hypothetical
FX27". Rattle was read at `3237c1496`, its documents and examples, without
building it. The FX-26 programs below were run on this branch, with z3 5.5.
Building this is `TODO.md` §362, put off on 2026-12-17 until Kayak and fixpt
were one; the user took that wait away on 2026-12-29.

## 0. In brief

- **Rattle's five devices**: a *model* (what contracts see of a type), an
  *invariant* (a `ghost` field), *ghost parameters and members*, a
  *snapshot* (`Seen`), and *ghost state* in an algebra the program defines.
  The last two are its history variables.
- **It offers no prophecy variables**, and says so: a `&mut`'s last value is
  tracked by a ghost name, "with no prophecy".
- **FX27 can have all five, and effects do much of the work.** An effect
  already says what is unchanged, whether a call ends, and who can see an
  invariant while it is broken. Rattle needs separate clauses, or unique
  borrows, for each of those.
- **An invariant works today by hand**, sealed and unsealed through two
  procedures with contracts (§3). FX27 should make it one word.
- **Two things have no counterpart in Rattle.** FX has first-class
  continuations, so a procedure can return twice, which breaks a naive `old`
  (§5). And FX's contracts can also be *run*, by `fixpt test`, so models can
  be tested before anyone proves anything, and so can ghost state written as
  `tempest` (§4).
- **"No `spin`" has to mean "ends".** Every device here takes it so. A type
  put behind a name, by a module or a `poly`, could hide a loop until
  2026-12-29 (`hidden-loops.md`); that no other loop is missed is argued, and
  not proved.

## 1. What Rattle has

| In Rattle | What it is | In FX-26 today | For FX27 |
| --- | --- | --- | --- |
| `impl Model for Tree { ghost Value = …; ghost Tree = λ key left right. … }` | the abstraction function: a contract sees the `Value` *in place of* the fields | a procedure used in a contract, `pure` but for reading a seal, which the solver sees through (outside a `module`) | `define-logic` (§2) |
| `ghost smaller: { P }` in a `struct` | a representation invariant, named: owed when a value is built or changed, known when a field is used | by hand (§3) | `#:invariant` (§3, built) |
| `ghost value: { Self → ℕ };` in a `trait` | an abstraction function each implementation supplies | none | a `logic` member of a module's type (§2) |
| `ghost limit: { ℕ }` on a function | a parameter only contracts see, given by the caller's proof | none; `poly` is near it | a `ghost` parameter (§4) |
| `x.old`, `x.new`, `x.now` | the state before and after | none | `old` (§5) |
| `Seen<T>` | a snapshot of a value, taking no space | none | a `ghost` binding (§4) |
| `std::algebra::Element`, `Half` | ghost state in parts that must agree; a count held half in a lock and half outside | none | ghost regions (§4); parts, with processes |
| `io.old`, `io.new`, `always io` | the history of system calls | none | a history the runtime keeps (§6) |
| `prove! { P }` | a claim inside a body | `assert` | as it is |
| `#[total]`, `#[never_panics]` | it ends; it does not fail | no `spin`; proof debt (§86) | as they are |
| `limited_to`, `specs/Allows.antt` | which operations a call, or a whole module, may do | the effect | as it is |

Two warnings about words. In Rattle a `ghost` *field* is a claim, not a
variable; in Verus or Dafny it would be data *(from memory)*. And a trait
called `View` does occur there, in `tests/programs/lending`, but it is the
program's own, for borrowed forms; the abstraction function is `Model`.
Unsafe types say it with `Owns`, which adds what memory the value owns.

`tests/programs/set` is the one to read first. A search tree has the
invariants `smaller` and `larger`; its model is a set; `insert` promises
`Adds key self.old self.new`; `contains` looks down one side only, "so it is
right only because of the invariant". A client in another crate proves that
it finds what it added, from the contracts alone.

## 2. Abstraction functions

`formica.md` §10.1 already proposes the form:

```scheme
(define-logic (model (q : queue)) (list int)
  (append (extract q front) (reverse (extract q back))))
```

**Explicit, where Rattle is implicit** (the user's decision, 2026-12-29:
"Writing it out is good"). Rattle's
contract says `result ≡ 0` and means the model. FX27's should say
`(= (model r) …)`. A type may then have more than one (its contents, its
length); the module's own proofs need both the fields and the model; and a
run of the contract knows what to compute.

**In a module's type it is a member**, seen by clients and erased:

```scheme
(moduleof (type queue)
          (logic model (-> (queue) (list int)))
          (val push (-> ((q : queue) (x : int)) queue
                      (ensures r (= (model r) (snoc (model q) x))))))
```

`model` is a name the program chooses, not a keyword. This note first used
`abs`, which is already the word for an abstract type in a `moduleof`, as the
user pointed out; `model` is Rattle's word.

This is Rattle's trait with a ghost member. A client proves things of any
module of this type, never knowing which. A trait's *laws* become members
that are proofs, as `(proves (<= A B))` members already are.

**What the cubical features add.** Two implementations of this type can be
related by "`model` agrees". Angiuli, Cavallo, Mörtberg and Zeuner do so for
this very example, a list and a two-list queue. The two are not isomorphic,
so univalence alone does not apply; they quotient both by the relation, with
higher inductive types, and what is proved of one then holds of the other.
In Formica that is K3 and path constructors, so late. It is about the models:
running code is never transported.

**Today**, at top level, both halves work, the second since this note was
begun (`DONE.md`, 2026-12-29). With `count` an unseal and `inc` promising
`(= (count r) (+ (count c) 1))`, a client's `twice` verifies from `inc`'s
contract, `inc` verifies too, and one that adds 2 is "false: with c = (up 0),
the result is 2". Inside a `module` a contract cannot call `count` at all:
that needs the members above.

## 3. Representation invariants

This verifies today, all 8 words, and it is the discipline to build in:

```scheme
(define-generative purse ints #:seal up #:unseal down)
(define close (subr (read (globals up)) ((xs : ints)) purse (requires (fair? xs)))
  (lambda (xs) (up xs)))
(define open (subr (read (globals down fair?)) ((p : purse)) ints (ensures r (fair? r)))
  (lambda (p) (let ((r (down p))) (begin (assume (fair? r)) r))))
```

`fair?` says no element is negative. `drop-in`, which conses an `n` on,
verifies with `(requires (<= 0 n))`; without it, it is refused at its
`close`, with `(list -1)` as the example. The `assume` is justified only
because nothing but `close` may use `up`, which nobody checks. FX27 would say

```scheme
(define-datatype purse #:generative #:witness (purse-of nil)
  (purse-of (coins : (listof int acyclic)) #:invariant (fair? coins)))
```

with the obligation at each constructor, and the fact at each `tagcase`
arm. In Formica the type becomes a pair of the
representation and a proof. The invariant must be a *proposition* (any two
proofs of it equal), or equal representations could be unequal purses.

**Built in FX-26, of a `define-generative`** (2026-12-30; `docs/fx26.md`,
"Invariants"): `#:invariant (xs (fair? xs)) #:witness nil`. The seal
`requires` it and the unseal `ensures` it, so `drop-in` above is proved with
no `assume`. What the verifier adds is one rule: a parameter of such a type
satisfies the invariant. It is sound as only the seal makes a value of the
type (every other way was tried: the seal as a plain procedure, a `proves`
coercion through it, the seal or `fair?` defined again), and as the
invariant may read nothing that changes.

*Why a witness.* A type that no value satisfies would prove anything: given
one, `#f` is known. In code that runs this is harmless, as there is never
one to be given. But ghost code may fail and be passed over (§4), and a
proof takes what failed to give *some* value of its type; so there must be
one. (Of a type empty with no invariant, §4.) With no witness, `(ghost (down (the none (error "none"))))` and then
`(assert #f)` verified, every word of it, and failed when run. So the type
owes one value, as Dafny's subset types do *(from memory)*, and
`specs/invariant-empty.fx` is not verified.

**And of a generative datatype, as above** (2026-12-30). The invariant is a
variant's, not the type's: its names are that variant's members, and a
variant with none says nothing. The constructor `requires` it. The fact is
the verifier's, where it reads the members of a value whose tag a test has
found, so it is there for a value inside others too, which a rule about
parameters would miss. It is sound as making a value of tag `C` owes `C`'s
invariant wherever that is done, not in `C` alone. A type with a variant
that has none need name no witness, if that variant's members have values:
`inhabited.rs` takes a variant with an invariant to give a value only if the
witness is of it.

Left: a type with parameters; and a module's, which waits for step 3.

**Frozen data needs nothing more**: what held when it was built still holds.

**Data that can be written is the hard case.** Unsealing gives a `ref` that
others may hold too. Rattle is saved by `&mut` being unique. FX has aliases,
but it has effects, which suggests this rule:

> An invariant about a region's contents is owed at each return, and before
> each call whose effect may touch that region. Between those points it may
> be broken.

It answers the old problem of a callback run halfway through an update. Run
today, with `mend!` breaking `@purse` and then calling its argument, whose
declared effect is `(write @log)`: a callback that writes the log is
accepted, and one that reads `@purse` is refused, "beyond what is expected,
it has … (read @purse)". The type already forbids seeing the broken state.
Two cases need care. An effect variable must count as touching every region
its caller could name. And leaving by a continuation counts as a return.

## 4. Ghost state

A ghost region holds what exists only for proofs:

```scheme
(ghost-region @history)
(define deposits (ref (list int) @history) (ghost (new nil)))
(define deposit!
  (subr (maxeff (read @vault) (write @vault) (write @history)) ((n : int)) unit
        (ensures r (= (new (get deposits)) (cons n (old (get deposits))))))
  (lambda (n)
    (begin (set stash (+ (get stash) n))
           (ghost (set deposits (cons n (get deposits)))))))
```

`(ghost e)` is erased. For erasure to change nothing:

1. `e` writes and allocates only in ghost regions. It may read anything.
2. `e` ends, cannot fail, and has no control effect: no `spin`, `goto`,
   `comefrom` or wait, and no proof debt.
3. A ghost region is read only inside `ghost` and contracts.
4. A value bound by `(ghost e)` is of a type `(ghost T)`, which only ghost
   code opens. So a snapshot is `(let ((before (ghost (model q)))) …)`, and a
   ghost parameter is one of that type.
5. The ghost effects stay in the procedure's type, so a caller knows which
   histories a call leaves alone.

1, 2 and 5 are effects as they are. This is close to Why3's design, whose
ghost code is kept apart by "a type system with effects" (Filliâtre,
Gondelman and Paskevich).

**3 is needed because effects alone leak.** Tried today with an ordinary
region standing for a ghost one: a procedure that returns the ghost total is
refused for its undeclared `(read @ghost)`, which looks like enough. But this
is accepted as `pure`, and gives 5:

```scheme
(define peek (subr pure ((n : int)) int)
  (lambda (n) (letregion ghost
    (let ((history (the (ref int ghost) (new n))))
      (begin (set history (+ (get history) 1)) (get history))))))
```

`letregion` rightly masks the read, and the value escapes. So the rule is
where a ghost region may be read, not which effect the whole has.

**`ghost` never runs; `tempest` runs in tests** (the user's, 2026-12-29).
Not all ghost code can be executed: it may quantify over every integer, or
name a value only a proof knows. So `(ghost e)` is erased everywhere, as
Rattle's is, and `fixpt test` skips a clause that needs it, and should say
so. Ghost code that is meant to run is written `(tempest e)`: `fixpt test`
runs it, and checks the clauses that mention it; a build erases it. The name
is the user's: a *temp*orary for a *test*, and the play with a spirit in it.
Its rules are the five above, and *(proposed)*:

- a tempest expression is ordinary code that can be run, so it may not read
  what is `ghost`;
- `ghost` code and contracts may read what is tempest, and real code may
  not, so erasing it changes nothing;
- a region is of one kind, said by its name: `@tempest`, or `@tempest/…`
  (this note first had a declaration, `(tempest-region @history)`).

**`tempest` is built in FX-26** (2026-12-29; `docs/fx26.md`, "Code only
tests run"), where `deposits` above is tested against `stash`. Real code is
kept from it by one rule: outside a `tempest`, no variable is named whose
type has storage at such a region. An effect would not do, as `letregion`
masks a read; and every way real code has to a cell that tempest code can
write starts from a variable.

**With processes**, a ghost write must happen in one step with the real one
it records. Rattle's `Half` shows the shape: one half under the lock, one
with the thread, and both change together. That waits for processes.

**`ghost` is built in FX-26** (2026-12-30; `docs/fx26.md`, "Code only proofs
see"), as `tempest` is, by one rule for both (`tempest.rs`): regions `@ghost`
and `@ghost/…`, and a variable with storage there named only in `ghost` code
and contracts. `deposits` above is proved to sum to `stash`
(`specs/ghost-history.fx`). Rule 4's `(ghost T)`, a value with no cell, is
not built: a snapshot is a ghost cell, and costs a build the making of it.

**What is proved is not what is built** (settled with the user, 2026-12-30).
`fixpt verify` proves the words a build runs, and `ghost` code is not in
them, so of `deposit!` it could prove nothing about `deposits`. So it
compiles the program again with its ghost code kept, and its `tempest` code,
and proves those words, the *kept* program. That what is proved of it is so
of the build is argued here, and not proved. Run the two side by side, and
hold that they agree on everything but ghost cells:

1. *Outside ghost code* they take the same steps on the same values. Real
   code names no variable with storage at a ghost region, and each way to a
   cell that ghost code can write starts from a variable, so it reads none,
   and decides nothing by one. (It may read a cell it has just made there and
   not named, which is then no ghost code's.)
2. *A ghost block* writes ghost regions only, by its effect, and gives `#u`,
   as the build has in its place. So after it they agree still. A ghost
   region is no other region: both are constants. A region variable may
   stand for one, but then the write is in real code, which both run.
3. *It ends*: no `spin`. And it does not leave, by its effect.
4. *It may fail*, which no effect says; and here the kept program stops, and
   the build does not. But the verifier never learns from a failure. An
   operation that fails is taken to give some value of its type, not known,
   and the code after it is proved for every one (tried 2026-12-30: `error`,
   `car` of `nil`, a division by zero, an index out of range, and a
   procedure whose body fails and whose `ensures` is false, which is then
   not verified). So what is proved is of a kept program that goes on, as
   the build does; if there is such a value.

   *There must be one.* This was missed at first, and `(assert #f)` was
   verified (found 2026-12-30, the day it was built, and mended). Of a type
   with no value, as `(define-datatype u #:generative (mk u))`, an induction
   proves anything, and ghost code that fails to make a `u` could then use
   it, itself or by a procedure it calls. So the verifier proves nothing of
   a word that handles a value of a type not known to have one
   (`inhabited.rs`): one is made in finitely many steps, a type variable's
   type taken to have one, as whoever gives it another type handles its
   values. A type with an invariant owes a value (§3). And `void`, the type
   of what does not return, no longer shows that what follows it is not
   reached: only a test shows that (`specs/ghost-empty.fx`,
   `specs/ghost-void.fx`).

This rests on 4 staying so: a verifier made to take `(if p #u (error …))` as
showing `p` would have to be kept from it in ghost code. That is why
`specs/ghost-fails.fx` is a test. And that the build is the kept program less
its ghost code is checked by comparing instructions, of a procedure with a
`ghost` and one with `#u` written there (`disassemble.rs`).

## 5. `old`, and procedures that return twice

`(old e)` is `e` read on entry, and the effect gives the frame: with no
`(write @vault)`, `@vault` is unchanged and nobody has to say so.

Rattle has no continuations. FX does, and this is accepted today:

```scheme
(define bump!
  (poly ((e effect)) (subr (maxeff e (read @cell) (write @cell) (read (globals cell)))
                           ((subr e () unit)) unit))
  (plambda ((e effect)) (lambda (f) (begin (f) (set cell (+ (get cell) 1))))))
```

It looks as if `(= (get cell) (+ (old (get cell)) 1))` holds. Given an `f`
that keeps its continuation, which the caller then calls until `cell` is 3,
one call of `bump!` returns three times, with 1, 2 and 3. The claim is false
of the last two. The effect shows it: `e` was `(comefrom @k)`. So a procedure
whose `ensures` says `old` must have no unmasked `comefrom`, nor an effect
variable that could be one.

Built in FX-26, 2026-12-30, for `ref`s that are parameters or top-level
definitions (`docs/fx26.md`, "Specifications…"; `specs/old*.fx`): read,
tested by `fixpt test`, and proved by `fixpt verify`. A `requires` and an
`ensures` may be hypotheses together, when one procedure's type is compared
with another's, and `(get c)` is of two times in them; so what a `requires`
reads is kept as `old`, and shown without it.

**`old` and `new` are both said** (the user's, 2026-12-30: Rattle's affine
types guide where it says "old" and "new", and here effects do). Where a
procedure's effect may change a cell, an `ensures` says `(old (get c))` or
`(new (get c))`; where it cannot, the two are one value, and `(get c)` is
enough. "May change" is more than "writes": a procedure with `comefrom` may
write nothing, and by its second return others have. The user asked whether
the two words are right at all with first-class continuations. They are:

- `old` is of an activation, and an activation has one entry, however often
  it returns. A continuation kept before the call, called again, makes
  another activation, with its own `old`;
- `new` is of a return, and is well defined at each;
- what fails at a second return is a claim that relates them, which is why
  `old` is refused there, and `new` is not.

That a second return always shows in the type was tried: a continuation kept
in a cell, the same behind a sealed type, and one given back as the result
are each refused where the type leaves out `(comefrom @k)`. A procedure that
goes back into its own middle, with a continuation nobody else has, returns
once, and `fixpt verify` finds a claim of it false that forgets the second
turn.

## 6. History variables

Rattle has no one feature of this name. It has three:

- **one value's past**: `Seen`, as in its sorting code, which keeps what the
  items were at the start for later claims to name. Here, §4's snapshot;
- **a run of events**: a ghost count or list under an invariant, as the
  channel in `tests/programs/keyed/in_order`, proved to deliver each message
  once and in order. Here, a ghost region with a list in it;
- **the world's**: `io.old` and `io.new`, the calls made so far. Here, a
  history of each port's region that the runtime appends to, so that
  `(= (written @out) (append (old (written @out)) s))` is a contract.

**One addition is worth it: a region that only grows.** A history is only
useful if nobody can shorten it. Say so once, `(ghost-region @history
#:grows prefix?)`; each write owes that the new value extends the old, and a
fact that growth keeps ("`x` was deposited") may be noted once and used at
any later time, with no invariant carrying it. That is F*'s monotonic state
(Ahman et al.). It fits FX, since the order belongs to the region and not to
one reference.

## 7. Prophecy variables

A history variable remembers; a prophecy variable is a guess at what the
program will do, resolved when it does it. Abadi and Lamport showed that
proving one specification implements another can need both.

**Rattle has none for programs.** Where RustHornBelt uses prophecies, for the
value a `&mut` will end with, Rattle uses ghost names; its README says "with
no prophecy". The word does occur inside the proof of its own backend
(`KeepsProphecy`, `Foresight.antt`), for the order in which a processor's
buffered stores will land: the classic case, a choice made later than the
specification makes it.

**FX27 needs none for `&mut`'s reason**, having no borrows: whoever passes a
`ref` reads it afterwards, and `old` says the rest. What would be left is
concurrent code whose place in the order of events is settled by a later
event, and matching a specification that chooses early.

**Recommended: do not build them; leave room.** Were they wanted, §4 gives
most of the soundness argument, in three rules:

1. A prophecy is resolved only to a *real* value. Otherwise ghost code could
   read the prophecy and resolve it to something else, a contradiction. By
   §4 real values never depend on ghosts, so the real run, and with it every
   resolution, is settled before any ghost code reads the guess.
2. Reading it is a ghost effect, and resolving it is another.
3. A prophecy foretells the *list* of its resolutions, not one value, since
   by §5 a continuation may pass the same point twice.

Jung et al. have them in Iris, with an erasure theorem, making the right to
resolve something owned. Lamport and Merz, returning to the 1988 variables,
report that they proved hard to use in practice.

## 8. What is trusted, and what must come first

- **`spin`.** A `pure` procedure that loops makes a contract that mentions it
  inconsistent (`f(x) = 1 + f(x)`), and makes erasing it change a run. So
  "no `spin`" has to mean "ends", through modules too: the rules are built
  (`hidden-loops.md`), the theorem behind them (T5) still conjectured.
- **Failure.** A logic function must not fail. Proof debt (§86) knows, and
  the checkers do not ask yet (§120). Ghost code may (§4).
- **Effects** become part of what is trusted: every frame rests on them.

## 9. An order

| | Step | Needs |
| --- | --- | --- |
| 1 | The prover sees through a seal (built, outside a `module`) | nothing |
| 2 | `#:invariant`, on frozen data (built, outside a `module`) | 1 |
| 3 | `define-logic`, and `logic` members of a module's type | Formica K2a |
| 4 | `old`, with frames from effects (built, for `ref`s named) | nothing |
| 5 | `ghost`, its regions, snapshots, histories (built, a snapshot as a cell) | 4 |
| 6 | invariants of regions that are written | 4 |
| 7 | regions that grow; ports' histories | 5 |
| 8 | parts and processes; representation independence; prophecy, if ever | 5, and K3 |

1 and 2 are useful in FX-26 with the prover it has. The queue wants 3.

## 10. Settled by the user, 2026-12-29

1. **Models are named**, `(model q)`, not implied as Rattle's are.
2. **`ghost` code is never run**; `tempest` code runs in `fixpt test`, and
   is erased from a build (§4).

## Sources

Rattle at `3237c1496`: `docs/GUIDE.md` and `docs/REFERENCE.md` ("Invariants
and models", "Empty slots and snapshots"); `compiler/proving/statements`,
`logic` and `logic/typing` (READMEs); `library/core/src/algebra.rt` and
`cell/keyed_cell.rt`; `tests/programs/set`, `keyed/in_order`, `counter`,
`cat`. The papers were not read in full, only their abstracts and pages:

- Abadi and Lamport, [*The Existence of Refinement
  Mappings*](https://www.microsoft.com/en-us/research/?p=145187) (LICS 1988;
  TCS 1991); Lamport and Merz, [*Prophecy Made
  Simple*](https://lamport.azurewebsites.net/pubs/simple.pdf) (TOPLAS 2022).
- Ahman et al., [*Recalling a Witness*](https://arxiv.org/abs/1707.02466)
  (POPL 2018).
- Angiuli, Cavallo, Mörtberg and Zeuner, [*Internalizing Representation
  Independence with Univalence*](https://arxiv.org/abs/2009.05547) (POPL
  2021).
- Filliâtre, Gondelman and Paskevich, [*The Spirit of Ghost
  Code*](https://hal.archives-ouvertes.fr/hal-00873187v1) (CAV 2014).
- Jung et al., [*The Future is Ours*](https://plv.mpi-sws.org/prophecies/)
  (POPL 2020).
