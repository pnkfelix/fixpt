# Convention states: what a call assumes, and what it establishes

Status: settled with the user, 2026-12-14 (`TODO.md` §351): each
question's "Decided", then "Coherence", which amends some of them; where
they differ, "Coherence" holds. Built in two phases, §350 and §352 (Q9).

## Where this comes from

Kayak asked that a runtime keep its heap's next free word and limit in
registers, and that its allocation's fast path be stated in line (their
`docs/requests/fixpt-heap-pointer-register.md`, C825/C826; `TODO.md`
§350). kc keeps them in `r12`/`r13` for a whole run; fixpt's own code keeps
the next word as an index in a cell the state points to, and uses `r12` and
`r13` as scratch. So on fixpt's runtime a procedure of kc's kind of
convention cannot be called as a native closure, nor call one: entering it
directly would leave it trusting garbage, and its calling fixpt's code
would leave it with a stale heap pointer.

Today every convention a runtime supports is "called as any native closure
is" (`declared-conventions.md`, "Accepted, or refused"), and the only
relation between conventions is subsumption into `fx`, with adapters
elsewhere (`native-conventions.md`, "Conventions in types").

The user's model (2026-12-14): "we need a way to specify that some of the
properties can only be assumed to hold on entry, and the called routine
may then trash their state. And other routines will make *different*
assumptions, and do the work to establish the desired invariant on exit.
And with this in place, we may need to associate distinct convention
states with different *continuations*."

Read so, "fixpt's native" and "kc's" are not two conventions needing
adapters, but two states of one property (the heap pointer in the cell, or
in registers), and the work between them is establishing one: load the
registers from their home, or save them back.

Prior art: typed assembly language (Morrisett, Walker, Crary, Glew: a code
label's type is a precondition on the register file; a return address is a
code pointer with its own); C-- (a procedure's several continuations, each
with its convention: `also returns to`, `also cuts to`, `also unwinds
to`); GHC (`Hp`/`HpLim` in registers in Haskell code, saved to the
register table around a foreign call: `SAVE_THREAD_STATE`,
`LOAD_THREAD_STATE`; info tables before return points).

## Q1. What is a property?

A declaration is one record of clauses now. Some state facts of the
runtime that do not vary in a run: the values' tags, headers and kinds,
the code's layout, the state's layout, closures' kind and code field.
Others are facts of the machine at a point of the code, which could hold at
some points and not others: where the heap's next word and limit are,
where fuel is, the stack limit, which registers hold arguments, result and
closure, what a call loses.

Open: where the line runs. Which clauses become properties with modes, and
which stay the runtime's, shared by every state it supports?

Leaning: data layout (values, headers, kinds, code, closures, state layout)
is the runtime's; only facts of machine state get modes.

Decided (2026-12-14, the user: "That's fine"): as leaned. The runtime's,
shared by every state it supports: the values' tags, headers and kinds,
the code's layout, closures' layout, the state's layout. Properties, with
modes: where the heap's next word and limit are, fuel, the stack limit,
the registers of arguments, result and closure, what a call loses.

## Q2. Are three modes enough?

The user's three: held, assumed on entry only, established on exit. The
heap pointer shows a fourth: it is held *as a fact* (valid, in `r12`, on
entry and on exit) but its *value* changes, where the state register is
held *as a value* (the same `r15` after as before). A property is then a
predicate on the machine's state, and a mode relates entry to exit:

- **preserved**: the same value on exit (today's "pinned");
- **maintained**: the predicate on entry and on exit, the value free to
  change (kc's heap pointer; "threaded");
- **required**: on entry only, the callee free to break it;
- **ensured**: on exit, whatever held on entry;
- **lost**: nothing promised (today's `lost-across-calls`).

Open: are these the modes, or do some collapse (required + ensured =
maintained?), or is another needed (a property established lazily, at the
first use)?

Decided (2026-12-14, the user: "I like this casting of the problem very
much"): not one list but two independent choices. On entry, a property is
**required** (its predicate holds when the callee starts) or not. On exit
it is **preserved** (the same value as on entry), **ensured** (its
predicate holds, the value free to differ), or **lost** (nothing
promised). The cases:

| entry | exit | |
|---|---|---|
| required | preserved | today's pinned (the state in `r15`) |
| required | ensured | kc's heap pointer, "threaded" |
| required | lost | assumed on entry, the callee free to break it |
| not required | ensured | established by the callee, on exit |
| not required | preserved | a callee-saved register: no meaning, its value kept |
| not required | lost | a caller-saved register (`lost-across-calls`) |

"Maintained" is required-and-ensured: a callee that breaks the predicate
in between and restores it (around a call out) is the same to its
caller. No mode for a property established lazily, at its first use: that
is a callee's way of ensuring it, not part of the contract.

## Q3. Continuations

(a) **Fixed or chosen.** Is what a callee establishes on exit part of its
type, or chosen by each call?
- fixed in the procedure's type: simplest;
- a variable over states, the native compiler making a copy per
  instantiation, as for `(poly ((c conv)) …)` now;
- dispatched at run time: the return point says what it needs, in
  metadata before it (GHC's info tables; our frames' stack map).

Leaning: fixed, or a variable, now; dispatch only if an `fx`-like
ignorance is wanted.

(b) **More than one.** C-- gives a procedure several continuations, each
with its convention. Ours: the normal return; an abort to a prompt; a
continuation given a value (`Callout::Reinstate`); the stack cache's
underflow (a return into a frame put back from the heap: a natural place
to establish a state); a trap, which never returns. Does each kind need
its own state, or only the normal return?

(c) **First-class continuations** carry a convention in their type now.
Resuming one captured in one state from code in another is a conversion:
inserted where it is resumed, or where it is captured?

Decided (2026-12-14; the user: "Okay. Sounds good, you can record
this"):

(a) In layers. The normal return is static: a procedure's type says what
it ensures on exit (fixed, or a variable over states, one compiled copy per
instantiation), and the compiler matched it to the return point, so a
`ret` consults nothing. Statically too, each return point expects one
state, recorded once, when the code is made, for the runtime's use.

(b) Only the normal return needs a state in the types. An abort to a
prompt, a continuation given a value, and the stack cache's underflow are
done by the runtime, which establishes the state the target frame expects
before it jumps there. A trap never returns: only its entry state matters.

(c) A first-class continuation's type need not carry its frames' states:
resuming it, the runtime establishes each frame's. Its convention in its
type (`native-conventions.md`) then says only how the value is invoked.
So every state a runtime supports must be one it can establish from its
home (Q6).

What is fed to the runtime: one thing, static. For each return point, a
small number, the state its code expects (for the heap pointer, one bit:
in `r12`/`r13`, or in the cell), carried by the code bloblet when made code
is installed (`seal-code`, `native-procedure`): a default for the bloblet,
and the return points that differ (an entry that loads the registers and
calls code of the registers' state inside). The runtime finds a frame's by
its saved return address, which every walker reads already, and looks it
up only when it does the returning itself: underflow, a continuation
resumed, an abort. Nothing is computed or stored per call. A runtime that
supports one state needs no table (fixpt and kayak today).

It suffices, from the caller's return address alone, on three conditions:
1. each piece of compiled code assumes one state at each point (a copy per
   state, not one copy choosing at run time);
2. the runtime is entered only through routines whose entry states are
   declared (Q7), so the state the machine is in when it takes over is
   the routine's: the callee's `ret` is never needed, since the checker
   made the callee's exit satisfy its caller's return point;
3. nothing interrupts code at an arbitrary instruction (preemption is by
   fuel and `poll`, a trap a routine's call). A runtime that broke this
   would need the interrupted address and a state for every range of
   instructions.
A tail call keeps the return address truthful: its callee's exit must
satisfy the tail caller's own.

## Q4. In types

- Is `(conv C)` replaced by an entry and an exit state, or is there a
  kind of machine states beside `conv`?
- Subtyping: requiring less on entry, or ensuring more on exit, is a
  subtype (contravariant at entry, covariant at exit).
- `fx` dispatches on a closure's kind. Must a closure value say its entry
  state (a kind, a field), or does every crossing take an adapter?
- Is it an effect? Entry and exit states are a typestate, an indexed
  effect; subr types carry `maxeff` already. Do states ride in the effect,
  or with the convention?
- Inference and defaults: a convention is "never written unless wanted"
  (2026-09-27); the default state is inferred, and printed only where it
  differs.

Decided (2026-12-14; the user: "Okay sounds good"):
- The `conv` kind and its syntax stay; its descriptions gain structure: a
  convention is a runtime, an entry state and an exit state, each state
  giving each property its Q2 mode. A program writes `(conv C)`, or
  nothing; `C` a name its declaration binds to the three. (Whether `conv`
  subsumes `cellular` and `native` is Q8's.)
- Subtyping, property by property: at entry, contravariant (a callee
  that does not require P serves where one requiring P is expected); at
  exit, covariant (preserved, then ensured, then lost; preserved counts as
  ensured only where P was required on entry). Free at run time, as
  `native ≤ fx` is. Any other mismatch is a conversion the checker
  inserts, as now: an adapter running the establishing operations (Q6).
- `fx` dispatches on a closure's kind, how it is entered (Q8), as now. A
  closure value does not say its entry state (closures' layout is the
  runtime's, Q1): procedures of different states meet through adapters.
- With the convention, not the effect: an effect says what a procedure
  does in the language's terms; a state is the machine beneath, as `conv`
  is. The effect system is untouched.
- Inferred and defaulted as `conv` is: a state nothing determines is the
  program's machine's, printed only where it differs.
- One exit state to a procedure type. Asked (the user: "is there any
  world where we would have different conventions implied by Boolean
  formal parameters? Or by even returned Boolean values, Typed Racket
  style?"): an exit state depending on the outcome is several return
  continuations (C--'s `also returns to`; GHC's vectored returns, dropped
  in 2007 for code size and prediction). Left as a possible extension,
  and if ever built, as one return point per outcome, each of one state,
  never one return point whose state depends on a value (Q3's condition
  1). An entry state depending on a parameter is two entries: copies per
  value where it is known, a branch at entry where not; not in the model.
  The cases that look like it (the allocation's test, the barrier's skips,
  fuel) are sequences in line, not calls.

## Q5. Mixed stacks

Frames of both states could be on one stack, walked by the collector, by
continuation capture, by the stack cache's flush and underflow, and by the
scheduler suspending a task at a poll. Do frames differ only in what is
held in registers, so that a walker need not care? Or may the frame's form
differ too (kc's: every word a value, zeroed, scanned whole), so that each
frame says its form, through its return point's metadata?

Leaning: the frame's form is the runtime's, one per runtime, until a need
shows otherwise.

Decided (2026-12-14; the user: "I don't mind having it be a property of
the runtime. But it sounds like in general it will be a dynamically
determined property?", and "Okay" to this): frames describe themselves at
run time, and the types guarantee only that the description is truthful,
as a closure's kind says how it is called and the runtime keeps it so
(`fx`). A walker already reads each frame's contents from it (the stack
map stored before every call); what is fixed per runtime is how to read
it. Two things may become per frame and dynamic: the frame's form, if a
runtime ever has two (the description extends the map word, or metadata
before the return point); and the state the frame expects when control
returns to it (Q3), since some returns are not a call's the compiler sees
(the stack cache's underflow, a continuation resumed from code in another
state), so what resumes a frame finds out from it what to establish,
unless the types say only one state is possible. A runtime has one form
for now; the description is made with room for a second. kc's frames
(every word a value, zeroed, scanned whole) may be our map's "all live"
case, not a second form: kayak's to confirm, zeroing being what makes
"all live" safe.

## Q6. Establishing a property

What does the work, for each property? For a location, a **home** in the
state covers it: load from it, save to it (GHC's way). Is a home the
general mechanism? Some properties have none: the stack map stored, the
code distance, fuel's borrowing. Does a declaration state an operation (in
line, or a routine) for each, or do modes apply only to properties with a
home?

Decided (2026-12-14; the user: "Yes I think so"): Q1's properties are of
two kinds.
- **The runtime's values**: the heap's next word and limit, fuel, the
  stack limit, the state register, the code distance; one current value
  each for the run, in a register or in the state. Each has a **home** in
  the state, possibly through one cell (fixpt's next word: `(through
  (state top))`); establishing it is a load from its home, giving it up a
  save to it. Where the home and a location represent it differently, one
  translation is allowed, an address as base plus scale times index, the
  base a state word (fixpt's: `words + 8 × top`; kc's register holds the
  address). What a load or save so translated cannot express cannot have
  two states: no arbitrary routines. So each state of such a value is
  established from its home, which Q3(c) needs.
- **A call's own values**: the registers of arguments, result and
  closure, with no home. States differing in them differ by a shuffle,
  which an adapter does, as the checker's conversions do now.
Modes and states apply to the first kind. A declaration states, for each
such value, where it is in each state, its home, and the translation if
any. The two with none that the question named are not properties: the
stack map's storing is the frames' (the runtime's, Q1 and Q5), and fuel's
borrowing is how `poll` behaves (a routine's state, Q7).

## Q7. Routines as procedures

`cons`, `bloblet`, `poll`, `foreign`, `overflow` and the barrier's would
have entry and exit states as any procedure does, in place of their
special clauses (`may-collect`, `keeps`, `in`/`out`). Is that the shape?
The checking mode (§347's precedent: the runtime checks what code in line
decided) would then attach to a property: a routine checking on entry
that what is required holds.

Decided (2026-12-14; the user: "Why wouldn't we do it that way? It sounds
natural?"). A routine is not a procedure: no FX-26 value, never typed by
the checkers, an entry the runtime gives made code in a state field, for
what code cannot do itself (allocate past the fast path, collect, yield,
call what is not native, grow the stack, fail); nor an FX-26 syscall
(`docs/fx26.md`, "Syscalls"), which is a procedure the runtime provides by
name. But its contract is written as a procedure's: an entry and an exit
state in Q2's modes. The runtime provides each routine in every state it
supports (as the standard operations are provided in every convention):
on fixpt's, a registers' `cons` saves to the home, runs, and loads again.
`keeps` is a mode (not required, preserved: the callee-saved row); `in`
and `out` are the routine's own values, as a call's; `may-collect` (what
is held may move: the stack map stored before), the trap outcomes (a
continuation the runtime takes, Q3(b)) and the overflow's trigger (in
line) stay as they are. In the checking mode a routine checks on entry
that what it requires holds, written once for each property. Costs, none
decisive: `overflow` and `trap` are odd as calls only in the attributes
kept; a wrapper per routine per state in the runtime; kcrt states kc's
routines so too.

## Q8. `cellular` and `native`

How code is entered, by an interpreter or by a call, could itself be a
property of the entry state, the one `fx` dispatches on. Does the model
then subsume today's `conv` kind, rather than sit beside it?

Decided (2026-12-14; the user: "since fx is a generalization of native,
surely it cannot be 'states refine native only', since they should also
affect fx? Or no … the machine state needs to have all of its invariants
reestablished … before it can invoke either cellular *or* fx, since we
don't know? That actually makes sense. So maybe refining native only makes
sense"): states refine `native` only. `cellular` is as it is: a cellular
procedure has no machine state to describe, and how code is entered is no
runtime value with a home (Q6), but a closure's kind, which is data layout
(Q1). `fx` has fixed states, the runtime's default at entry and at exit: a
caller through `fx` does not know what it calls, so it establishes the
state that suits whatever could be there, a cellular closure (the
interpreter runs in the default) or a native one. So `native ≤ fx` holds,
free, only of a native procedure in the default state; one in another
state is given an adapter into `fx` (a closure not saying its state,
Q4). Code of another state (kc's) saves and loads around an `fx` call.

Not in the model, a possible generalization: the declaration language
describes one way into a closure (`(closures (kind 41) (code-field 2)
(code-always-runs))`), so it cannot state cellular entry. Several
**closure forms** to a runtime, each by kind with how it is entered (a
jump to a code field, or a routine with the closure and the arguments),
would make `cellular` a declared form and `fx` the declaration's own
dispatch, and would let kayak declare closures entered through `foreign`
rather than a stub in field 2 (C824). Weighed later, if kayak's stub or
another runtime asks for it.

## Q9. Where it lands

Both checkers, the lowering, the evaluator written in FX-26, every
machine; what a declaration states and what a runtime supports (a set of
states and the operations between them, rather than a set of whole
conventions); how kcrt would declare kc's; what §350 then builds.

Decided (2026-12-14; the user: "Why wait on phase B?", and "Yea" to doing
it straight after): two phases, the second straight after the first, not
waiting on kayak.
- **A, §350**: the declaration language (each runtime value's location in
  each state, home and translation; the states, the default; routines'
  modes), read and printed by `convention.fx`, the supported set a set of
  states with each routine in each; the runtime (a routine's wrapper for
  each state, the return points' states carried by code bloblets,
  underflow, a continuation resumed and an abort establishing what the
  frame expects); the generators (loading from and saving to homes, the
  allocation in line, code of a given entry state); both checkers
  accepting the declarations, and refusing where states differ, naming the
  conversion not yet built. Tested by an entry of the default state that
  loads the registers and calls code of the registers' state, which
  allocates in line and calls that state's `cons`, collections moving the
  heap. All kayak asked for.
- **B, §352**: the conversions, adapters between states in both checkers
  and the evaluator, so that program code calls a procedure of another
  state, and `fx` takes one (Q8). Built of A's parts (homes, wrappers, the
  return points' table), run first in A; and the state vocabulary in three
  places only once A has tried it. Kayak's feedback, if it comes
  meanwhile, folded in.
Each as always: both front ends and the evaluator, nothing called
available before it has run.

Built, A (2026-12-14): `TODO.md` §350, `declared-conventions.md`, "The
heap, and a runtime that keeps its pointer in registers";
`CLAUDE_CHOICES.md` 140 to 147. Two differences from the words above.
The modes are written as one rule for the registers a `heap` clause names
(required on entry, ensured on exit, of every call and routine), not per
routine: none needs another yet. And no table of return points' states
was built: in A nothing returns into a held frame but a held callee and
the stack cache's underflow, which keeps the registers and never
collects, and no continuation or abort can target one while no type names
the state; built, nothing would have run it. §352 decides whether its
adapters need it.

Built, B (2026-12-14): `TODO.md` §352; `CLAUDE_CHOICES.md` 148 to 156. The
held state is a fourth convention in types, named by the `define-convention`
that binds its declaration; both checkers convert where it meets the
program's own, as Q4 says, a call of a held procedure through an adapter
made of its operator; binders range over the program's own state. Two
adapters in machine code, each a stub frame that keeps nothing: out of the
held state, the registers taken from their homes, the call, the next word
given back; into it, the reverse. Still no table of return points' states:
the runtime returns into a frame itself only at a continuation's capturer,
a prompt's frame or a foreign call's stub, each of the program's own state,
since only the program's code captures, sets prompts and calls what is not
native; each return point of the held state, an adapter's among them, is
returned to by its callee's `ret` or by the stack cache's underflow, which
keeps the registers. Q3's condition 2 holds of the adapters as of the
routines. arm64's runtime has one state, so nothing there converts.

## Order

Q1, Q2 and Q5 first: they decide whether this refines conventions or is a
layer beneath them. Q3 and Q4 largely follow; Q6 to Q9 after.

## Coherence

The pass over the answers together (2026-12-14). Three of them needed an
amendment, and three others only their words put right. Amendment 1 was
discussed with the user and extended (below); 2 and 3 corrected our own
answers, recorded so.

Amendments:

1. **Registers of no meaning.** Q6 put modes on the runtime's values only,
   but Q2's last two rows, and Q7's `keeps`, are of registers that hold
   neither a runtime value nor a call's: scratch registers. So there are
   three kinds, not two: the runtime's values (every row of Q2's table);
   a call's values (shuffled by adapters); and the other registers, whose
   modes are only the rows of no requirement, preserved (callee-saved) or
   lost (caller-saved).

   References in them (the user: "Are scratch registers allowed to hold
   GC-references? If so, are they allowed to hold them over an operation
   that might move the referenced object?"): between operations that may
   collect, yes; across one, no. The collector finds references only in
   frames, by the stack map, and in a routine's declared inputs and
   outputs (`cons`'s car and cdr, its pair), so a value live across a call
   or a routine that may collect is kept in its frame, the map stored
   before (today's rule; every call of a procedure may collect). Preserved
   keeps a register's bits, and bits that pointed at a moved object are
   stale: so `may-collect` makes every reference in a register lost but
   the routine's inputs and outputs, and a callee-saved register keeps a
   reference only across what never collects (the barrier's `remember`).
   The heap pointer is ensured across a collection because it is an
   address the routine gives back, not a reference the collector scans.

   **Register roots, a request a runtime may refuse** (the user: "I
   suspect *eventually* we will want/need to support that OCaml pattern,
   at least for a subset of the operations … a request that a convention
   makes, that the runtime can then deny. This way, other runtimes like kc
   would have freedom to experiment"). A routine that may collect may
   carry `(register-roots)`: at each call of it the code says which
   registers hold live references, and the collector updates them in place
   (OCaml's frame descriptors). Static, per return point: Q3's table's
   entry a state and a mask of registers. The supported set compares it as
   any part of the convention: fixpt refuses it ("`register-roots` on
   `cons`: this runtime's collector takes references only from frames"),
   kcrt may accept it; the generators read it and refuse to make code for
   a convention that asks for it until one of them emits the masks.
2. **The state register has no home.** It points to the state, where
   every home is, so its home cannot be there: every state of a runtime
   has it in one place (required, preserved), and it is what makes the
   homes reachable. Q6 listed it among the values with a home.
3. **A home is needed only of a value a runtime has two states of.** Q6
   said each runtime value has one; Q3(c) needs one only where the runtime
   must establish a state from another. A runtime of one state (kayak's,
   whose heap pointer is only ever in `r12`/`r13`) declares none.

Words only:

4. Q1's list of properties lacks the state register and the code
   distance, which Q6 names; and "what a call loses" is not a property
   but a mode (Q2's lost).
5. Q4's "a convention is a runtime, an entry state and an exit state" is
   of `native` conventions only (Q8); `cellular` and `fx` are as they
   were, `fx` at the default states.
6. Q4's conversions, inserted where states differ, are phase B (Q9); in
   phase A the same place is a refusal naming the conversion.

Checked, and coherent: Q3's three conditions with Q4's copies per
instantiation, one state at each point; Q3's return points' table with
Q5's frames describing themselves; Q7's routines in every state with Q3's
condition 2 and with Q9's test; Q8's `fx` at the default with Q4's
closures not saying their state; the underflow stub with Q3(a): a
callee's exit satisfies its caller's return point, so the stub reads all
it needs from that point and disturbs nothing it names. And soundness in
phase A: made code of the registers' state given a closure of the
default's could only be so by a refusal ignored; the checkers refuse it,
and what made code does inside itself is its generator's, trusted as
`(io native)` marks.

What it changes elsewhere, when built: `native-conventions.md`,
"Conventions in types" (`native` structured; `native ≤ fx` only at the
default; conversions between states); `declared-conventions.md` (the
supported set a set of states; the `registers` clause's `pinned` and
`lost-across-calls` become modes; the `routines` clause's `keeps`; homes
and the translation; the return points' table; the `allocate` clause of
§350).
