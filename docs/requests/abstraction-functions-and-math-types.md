# A challenge for Fixpt: abstraction functions, pure math types, and ghost state

Status: drafted 2026-12-17 for *The Effectful Fixer*
(`pnkfelix/effectful-fixer`), at the user's suggestion ("the Fixpt team
is always happy to get a challenge. Maybe abstraction functions and pure
math types could be that challenge"), for the user to take to the Fixpt
team. Tried against a Fixpt built at 1ecf96b, with z3 on the path.
Nothing was prototyped; Fixpt is unchanged. This is a challenge and a
set of programs to aim at, not a design.

## Why

The book's chapter 11 teaches `requires`, `ensures`, `fixpt test` and
`fixpt verify`, and has to end by saying that a contract may speak of a
procedure's arguments and result and of nothing else. The specifications
the user most wants to write are the ones after that edge: a
representation invariant, an abstraction function (or relation) from a
representation to what it stands for, and state that exists only to be
reasoned about (history and prophecy variables).

FX-26 is unusually well placed for this, which is the reason to ask:

- **Effects already say what a procedure leaves alone.** A procedure
  whose effect has no `(write @vault)` keeps every proposition about
  `@vault`. Other systems add frame conditions to get this.
- **`pure` already means "ends, and looks at nothing".** That is what a
  function in a proposition must be, and what erasable code must be.
- **Generative types already have a seal and an unseal**, the two places
  where an invariant is owed and may be assumed.

## What there is today, as found

1. **An abstraction function over a sealed type can be stated at top
   level, and a client's proof can use it.**

   ```
   (define-generative tally int #:seal up #:unseal down)
   (define count (-> ((c : tally)) int) (let ((down down)) (lambda (c) (down c))))
   (define inc (-> ((c : tally)) tally (ensures r (= (count r) (+ (count c) 1))))
     (let ((up up) (down down)) (lambda (c) (up (+ (down c) 1)))))
   (define twice (-> ((c : tally)) tally (ensures r (= (count r) (+ (count c) 2))))
     (let ((inc inc)) (lambda (c) (inc (inc c)))))
   ```

   `twice` is verified from `inc`'s contract ("verified (4 obligations
   proved)"). This is the good half: the client reasons about `count`
   and never sees an `int`.

2. **The implementation's own proof cannot be done.** `inc` above is
   "not verified … the ensures, by a tail call: not proved. The SMT
   solver finds it does not follow when v2 = 2, (slot 0) = 4". A wrong
   `inc` (adding 2) gets the same report, word for word. The prover
   takes `count` as a function it knows nothing of, and does not see
   through `up` and `down`.

3. **`count` written directly is refused as a logic function's body**,
   since `(lambda (c) (down c))` reads the global `down` and so is not
   `pure`; the `let` above is the way round.

4. **Inside a `module` it cannot be stated at all.** With `value` and
   `inc` as members, `(ensures r (= (value r) (+ (value c) 1)))` gives
   "`r` is not an `int`".

5. **`fixpt test` fails on the program in 1**: "check: `up` is declared
   a (subr pure (int) tally): a tally is expected here, and this is a
   int".

6. **Nothing about a cell.** `(ensures r (= (get stash) n))`: "`stash`
   names no parameter or result here"; a procedure that reads a cell
   cannot be called in a proposition. There is no before and after.

7. **No values that exist only in propositions.** Propositions range
   over `int`, `nat`, `bool`, and lists of those handed whole to a logic
   function. There is no sequence, set, bag or map to be the *meaning*
   of a representation, and no ghost variable.

## The challenge, in steps, each with a program to aim at

Each step is worth having without the next.

### 1. Prove the inside of an abstraction

`inc` in the program above verified, the wrong `inc` shown false with a
`tally` that shows it; the same with the definitions inside a `module`,
its clients proving `twice` through the module's type.

### 2. A representation invariant

Something said once, where the generative type is defined, owed at every
seal and known at every unseal. To aim at: a `purse` whose
representation is a list of `int`s, none negative; `(total p)` never
negative proved from the invariant alone; a `seal` of a list with `-1` in
it refused or left as an obligation.

### 3. Pure math types

Descriptions for values that are only ever reasoned about: at least a
sequence, a set, a bag and a finite map, with their usual operations as
logic functions, and with no representation at run time. To aim at, the
classic: a queue kept as two lists,

```
(abs (queue front back)) = (append front (reverse back))
```

with `push` ensuring `(= (abs r) (snoc (abs q) x))` and `pop` ensuring
its result is the head of `(abs q)` and what is left is its tail; and a
client proving first-in-first-out from those contracts alone.

Questions the book would want answered by the design: is such a type a
new *kind* of description, or a type with an effect-like mark that it is
never run? What stops one being stored in a cell that is?

### 4. Propositions about state

An `ensures` that may speak of a cell before and after. To aim at:

```
(define* deposit!
  (subr (maxeff (read @vault) (write @vault)) ((n : int)) unit
        (requires (<= 0 n))
        (ensures r (= (get stash) (+ (old (get stash)) n))))
  (lambda (n) (set stash (+ (get stash) n))))
```

and, from the effect alone, that a procedure with no `(write @vault)`
leaves `(get stash)` as it was. Then an abstraction function of a
region: a ledger kept in several cells, standing for one mathematical
map.

### 5. Ghost state: history, then prophecy

A cell that is written and read only in propositions and in code that
is erased. To aim at: the `deposit!` above with a ghost sequence of
every deposit made, and the invariant that `stash` is its sum.

What should make this a Fixpt problem and not a borrowed one: ghost
code must not change what the program does, so it may write only ghost
regions and it must end. Both are things an effect already says (no
write outside the ghost regions; no `spin`). The book's running theme is
that `spin` is why constraints are where they are, and this would be
its best example yet. A prophecy variable (a ghost value fixed by what
the program does later) is the far end; say what is and is not in reach.

## What the book would do with it

A chapter after "The Fine Print" for each step that lands, each example
run by `fixpt test` and `fixpt verify` as chapter 11's are. The friction
found while writing chapter 11 is in the book's repository,
`notes/friction-contracts.md`; items 2 and 5 above are added to it.
