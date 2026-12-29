# A type behind a name hides no loop

2026-12-29. The argument behind the rules of `TODO.md` §375, asked for by
the user before they were built ("write the soundness argument, then build
the §375 rule"). It is an argument, not a proof: what it leans on that is
itself unproved is in §7.

## 1. The claim

A program that can run without end says `spin`. That is T5
(`soundness.md` §5), and it is conjectured, not proved. What is argued here
is relative to it:

> **Claim.** If a program checks, then so does the program with every hidden
> type replaced by what it stands for, as far as the checks for termination
> go: hiding a type hides no loop from them.

So if T5 holds of programs that hide nothing, it holds of all. Three things
are needed: every check for termination that looks at a type (§2); every
place a type is hidden (§4); and, for each pair, why nothing is missed (§5).

Looking for the second turned up faults in the first: **four loops that no
name hides** (§3). They had to be mended too, as the claim is worth nothing
over a base that misses loops.

## 2. The checks for termination that look at types

There are three ways to run without end, and T5's four obstacles are these
and size changes:

| loop | check | what it asks of a type |
| ---- | ----- | ---------------------- |
| a procedure fetches itself from the store | the **knot rule**: `no_knot`, `k-no-knot` | what is kept at `r`: does a procedure in it read `r`, and say no `spin`? |
| a procedure is given itself | the **cycle rule**: `cyclic`, `k-cyclic?`, `spin_for_cyclic` | is the type called part of itself, through what a procedure is given? |
| a continuation comes back | `cwcc`'s capture test (F3, F9) | does the receiver's effect have a `comefrom`? |
| a recursive definition | size changes, `terminate.rs` | sizes and measures only |

The last asks a type for its size, and whether a part of immutable finite
data is smaller. A hidden type has neither to offer: a measure through it is
not found, and the definition must then say `spin`. That errs safely.

Two more checks matter because they decide what an effect *shows*:

- **Masking** drops `read r`, `write r` and `alloc r` where `r` is in
  neither the result nor the free variables' types. An unknown type may
  mention any region its binder allows, so masking takes a hidden type to
  mention nothing it does not say; what that lets through is in §5.3.
- **`letfreeze`** and kin look for calls that may not end, by the effect.

## 3. Four loops with nothing hidden

Each checked in both checkers, said no `spin`, and ran without end.

1. **The knot rule forgot where a procedure is kept once it looked at what
   the procedure takes and gives.** Keep `(subr pure () (subr (read @c) ()
   int))` at `@c`: the outer procedure reads nothing, and what it gives was
   looked at as though kept nowhere. Fetch the outer, call it, call what it
   gives, which fetches the outer. (`terminate/knot-given.fx`)
2. **It had no case for a module's type**, so a module kept at `@c` with a
   value that reads `@c` passed. (`terminate/knot-module.fx`)
3. **It did not relate what a generative type is given to where it is
   kept.** `(rd @c)`, its representation `(subr (read r) () int)`, kept at
   `@c`: the walk of the representation sees `(read r)`, not `(read @c)`. The
   same of an effect given. (`terminate/knot-generative.fx`)
4. **The cycle rule had no case for a module's type** either: a module with
   a value that takes the module's own type is given itself.
   (`terminate/cycle-module.fx`)

The rules now:

- **Kept carries on.** What a procedure kept at `r` takes or gives is looked
  at as kept at `r`. For the result this is needed, as (1) shows: whoever
  fetches the procedure can have it. For the parameters it is cautious.
- **Except of a procedure that says `spin`.** To get at what it gives or
  takes, one calls it, and the call says `spin` where it is made. So the walk
  below it starts anew, kept nowhere.
- **A module is a product of its values.**
- **A generative type given an effect** reads what the effect reads; and
  **given a region**, reads it if its representation has a procedure that
  reads a region it is given, and says no `spin`.
- **A module's type is a cycle** if it is part of its own values' types. One
  that is not is left out: a cycle inside a member's type is met where the
  member is called, by its own type, and the call says `spin` there.

These refuse three programs that checked before, of the some 2280 that do
(§6). In each the type does permit a knot, and its program happens to tie
none.

## 4. Where a type is hidden

A type is hidden where code is checked knowing a name for it, and run on
values of what the name stands for. A name is a variable of the checker's
(`DVar`), or a generative type. So the places are where such a name is made,
and what stands for it given. The list was made by going over every maker of
a `DVar` in the Rust checker (`dvar`, `dvar_of`: `parse.rs`, `kinds.rs`,
`modules.rs`, `sizes.rs`), not from the examples:

| name | stands for something at | checks see through it? |
| ---- | ---------------------- | ---------------------- |
| a generative type of the top level | `define-generative` | yes: each looks at the representation (§3 mends one) |
| a module's `define-generative` | the module | **no** |
| a module's `(abs t K)`, by a type it is given | ascription, a call's argument, any use of subtyping | **no** |
| a `poly`'s binder: type, effect, region, constructor | instantiation, written or inferred | **no** |
| a module's abstract type, bound by `with` or a name | as the module was made or ascribed | no: the two rows above decide it |
| a parameter that is a module (a functor) | the call, by subtyping | no: as ascription |
| a `dlambda`'s parameter | application | yes: applied, it is reduced |
| a size, or a convention, binder | instantiation | says nothing of procedures |
| a region a `letregion`, `letrena`, `letreap` or `letfreeze` binds | never: it is new, and is no other | yes |
| `(select m e)` read as an effect | before the type is used | yes: replaced there |
| `(select $k t)`, `(select x t)` | the call, or the binding | yes: replaced there |

`define-type` hides nothing: both checkers compare what it stands for.
A type kept in a `datum`, or checked at run time (`typeat`), is met again
only at a type written, which is checked as any is.

So three places decide it: **a module's `define-generative`**, **a module
type's abstract type met by a definition**, and **a `poly`'s instantiation**.
Everything else is one of them seen from further off.

## 5. The rules, and why they miss nothing

### 5.1 What a module hides (M)

At the first two places, the type hidden may have, among the procedures in
it that say no `spin`, none that

- (a) reads or awaits a region that is not frozen, or has an effect that is
  not known there (a variable, or an effect function applied); nor that
- (b) could be given itself: is part, through anything but a procedure that
  says `spin`, of what it is given.

"In it" goes through what a procedure takes and gives, a module's values, a
generative type's representation and what it is given. A `select` from a
module not yet bound could be any type, so counts for (b).

*Knots.* A knot through `r` needs a procedure in what is kept at `r` that
reads `r` and says no `spin`. If the name hides that procedure, (a) refuses
the name. If the name is of a constructor, what it is given is not hidden,
and the knot rule already takes it as kept wherever the application is.

*Cycles.* A cycle goes from a procedure through what it is given back to
itself. If all of it is behind one name, (b) finds it, `own` standing for the
module's names in each other's representations. If it is behind two names,
the later is made where the earlier is known only by name; the cycle needs
the earlier to have the later in it, which can be said only by a `select`
from a module not yet bound, or by the names being of one module: both in
(b). If part of it shows, the part that shows is a procedure given something
of the hidden name, whose representation has that procedure's type in it;
types being finite graphs made before they are named, that again needs one
of the two.

*Continuations.* A composable continuation is, to all this, a procedure.

### 5.2 `cwcc`

The receiver's effect being a variable, or an application of one, it may
hide a `comefrom`; F9's test now takes it to have one, and the call of
`cwcc` says `spin`. (`terminate/cwcc-hidden.fx`)

### 5.3 What an instantiation hides (P)

A `poly`'s body was checked once, its binders unknown. Instantiated, two
things may go unseen.

**What it says in its type** is checked again: the type instantiated goes
through the knot rule and the cycle rule with everything known
(`spin_for_cyclic`). So a knot in a `ref` its type mentions is caught there.

**What it does within** is not. Say its body keeps, at a region that is `r`
once instantiated, something with a procedure `f` that reads `r`, where that
was not seen when the body was checked. Then either `f` came from what a
binder was given, or `f`'s reading `r` did (an effect, or a region, given).

1. Something in the body puts it there and something fetches it. If all that
   reads `r` were in the body, with the region's name in its own text, the
   body's own check would see `f`'s effect: `f` is a closure of the body,
   typed there. So for the knot not to be seen, **what reads `r` crosses the
   interface**: the body's fetching procedure is given to the client to make
   an `f` of, or the client's `f` is given to the body.
2. Whatever crosses is in the `poly`'s type. A procedure that fetches from
   `r` says `(read r)`; it is a part of the type, not the outermost one.
3. Since `r` is in the type, masking keeps the body's `(alloc r)`: the type
   says it, or else says that the body is given a place at `r`, a `ref` in
   its type, which is the case caught above.

So a knot unseen needs, in the uninstantiated type, a region both **allocated
at** and **read by an inner procedure that says no `spin`**; and, among what
is given, a procedure that reads it. That is the rule: with such a region
`x`, `r` what it is once instantiated, refuse if

- what some binder is given has a procedure that reads `r` and says no
  `spin`; or a binder standing for an effect of such an inner procedure is
  given one that reads `r`;
- or another region read there becomes `r` too: two names, one region.

A description function given is asked of its own parameters as well, as the
body may give it `r`.

**If the type has a module type with abstract types** (3) fails: the regions
may themselves be behind a name the body made. Then what is given may hide
nothing that (M) would refuse, nor read anything not frozen.

*Cycles.* `spin_for_cyclic` marks the procedures of the instantiated type
`spin` where one could be given itself (F17); a module's abstract type is the
one way the marking cannot reach, and is the case just above.

### 5.4 Refused, not marked

`TODO.md` §375 recommended, for a `poly`, saying `spin` for the client, as
`spin_for_cyclic` does. It does not do here: a procedure the `poly` gives
inside a `ref`, whose type may not change, cannot be marked, and it can be
the one that loops (`terminate/knot-poly-kept.fx`). So the instantiation is
refused, and the message says which procedure must say `spin`. Said there,
the types carry it to where it is called.

## 6. What it costs

Counted 2026-12-29 over 3480 programs: 2499 here, and 981 of Kayak's and
Heist's own. **Some 2280 of them check at all**; the rest are meant to be
refused, or are parts of programs, and a refused program stops at its first
fault, so says little of others.

- The rules of §5 refuse none. They were asked of 240 types hidden by a
  module's type and 230 by a module's `define-generative`.
- The rules of §3 refuse three: `modules/define-star-as-value.fx` and
  `modules/module-from-field.fx` here, and Heist's copy of the second,
  `docs/requests/bench/should-work/17-module-from-field/module-from-ref.fx`.
  Each keeps at `@heap` something with a procedure that reads `@heap`. To
  mend: say `spin`, or keep the cell in a region of its own.
- The count was of the rules as first written in Rust, without §3's fourth.
  Once built, all of them, in both checkers: the full test suite passes with
  those two programs changed, and of the 981, 761 check and only Heist's one
  is newly refused.

An earlier count, "none of 3471", was right about the rules it counted (§5's)
and wrong to speak of 3471 programs: it is of the 2280.

## 7. What is not shown

- **T5 itself.** That the checks of §2, with everything visible, miss
  nothing is a conjecture; §3 found four counterexamples in a day, and
  there may be more. A proof is the logical relation of `soundness.md` §5.
- **§5.3 is the weakest part.** Step 1 speaks of "what reads `r` crosses the
  interface" of a body as checked; it is argued by cases, over the ways a
  procedure's effect is made, and no lemma of K26 says it.
- **The table of §4 is of the checkers as they are.** A new binder of
  descriptions, or a new way to give a module a type, must be added to it.
- **Attacks on the rules themselves**, once built: 14 more programs, which
  give a binder early and its region late, hide a constructor's own
  parameter, pass the module as an argument, or tie the knot through a
  mailbox. All are refused, by both checkers; four are kept as tests
  (`terminate/knot-poly-early.fx`, `knot-poly-later.fx`,
  `modules/hidden-knot-argument.fx`, `hidden-knot-region.fx`).
- The tests are the programs found by looking for loops at each pair of a
  place in §4 and a check in §2. They show the rules refuse those; they do
  not show there are no others.
