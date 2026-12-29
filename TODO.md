# Things deliberately left undone

Milestones live in [`PLAN.md`](PLAN.md); intentional differences from the 1987
and 1991 references live in [`docs/divergences.md`](docs/divergences.md). This
file is for the third category: things noticed *while building something else*,
judged not worth doing then, and worth doing later. Each says what it is, why it
was deferred, and where to start — because the reason is the part that goes
stale first.

Only what is still to do is here. When something is done it moves to
[`DONE.md`](DONE.md), under the same section number, so "§19" means the same
thing in both files and numbers are never reused. A section partly done is in
both files: what is left here, the finished part there. A section done
completely is only there, which is why some numbers are missing below.

---

## 1. The eager reader: what it does not read yet

The eager reader does not yet handle:
- **FX profiles.** The FX REPLs still re-read each form with the Rust
  reader.
- **Datum labels**, `#n=` and `#n#`.
- **A position for a bad bytevector element.**

What is built: `DONE.md` §1.

## 2. Integrate known primitives: Scheme, a program's own procedures, shape

**Scheme.** It cannot prove a standard binding is never reassigned: it needs
an "integrate primitives" switch or a guard that de-optimises on
redefinition.

**A program's own procedures.** The 42.5% of instructions that were call
plumbing did not all go, because only *standard* bindings are integrable. A
program's own procedures — `loop`, `fib`, `go` in the benchmark — are
`letrec`-bound, so a recursive call still costs a global load and a generic
call.

Those are immutable too. A `letrec` binding with no explicit region lives in
`@=` exactly as a standard one does, so `(set! loop …)` is the same type error,
and a self-call could compile to a direct jump rather than a dispatch. That is
the obvious next win and it is the same mechanism: one more claim through the
same channel. `fib 24` gains least from the metadata (1.17×) precisely
because it is dominated by exactly this call.

**Shape, not just annotations.** The 2026-09-21 diagnosis found three things
lost at erasure: annotations, resolution and **shape**. The first two now
travel as `%fx-note` claims. Shape does not. FX-87's eraser still lowers
`(select r a)` to `(cadr (assv 'a r))`, an assoc-list walk
(`crates/fixpt-fx87/src/erase.rs`), although the checker knows the field's
offset. The reference's own default, `*order-independent-records* = #f`, has
`desc-of-select` stash that offset and emit `(vector-ref r N)`. `tagcase`
likewise becomes a linear `case`, though the checker knows the full set of
tags. The fix is in the eraser, not the channel: lower records to vectors at
checked offsets.

What is built: `DONE.md` §2.

## 3. Patch closures instead of boxing `letrec`

Assignment conversion boxes every binding of a `letrec*` whose initialisers
capture one of them, costing an indirection on every recursive call — see
`docs/divergences.md`. Where every initialiser is syntactically a `lambda`
(overwhelmingly the common case) the closures could instead be built with their
capture slots empty and patched once all of them exist. Nothing in the encoding
stands in the way.

## 5. The larger Larceny GC workloads

`tests/gc_workloads.rs` ports GCBench, `grow` and three parts of `permsort`.
Larceny's `test/GC` also has `nboyer`/`sboyer`, `earley`, `lattice`,
`nucleic2`, `nbody`, `dynamic` and `twobit` — substantial programs that would
exercise the whole engine rather than just the collector, and which are the
natural content for M8's benchmark story. Some may need `syntax-rules` (M9).

`gcold.sch` targets old-to-young pointers and write barriers. It was left off
this list while the heap was a single-generation Cheney semispace; since
2026-09-29 there is a nursery and a card-marking write barrier (PLAN, "The
collector"), so it now has something to test.

## 6. A standard input port

There is none: input ports hold a whole file as a heap string plus a cursor,
which is what lets a port survive collection and a heap image without a dangling
descriptor. Adding stdin would reintroduce the problem that arrangement avoids,
and one more besides — the REPL's own reader and a program calling `read-char`
would be competing for the same stream, with the editor having buffered ahead.
Worth solving deliberately rather than discovering.

## 7. Line editor gaps

`crates/fixpt-cli/src/lineedit.rs`, in rough order of how much they would be
missed:

* **No `^R`** reverse history search.
* **No bracketed paste**, so pasting a large form is processed a keystroke at a
  time and echoes messily.
* **Unix only.** Raw mode is `stty`.

What is built: `DONE.md` §7.

## 8. Syntax highlighting in the REPL: what is left

In rough order of value for effort:

* **The unclosed delimiter.** `form_status` already runs, and `ReadError`
  carries a `Span`. Underlining the offender is nearly free now that colour
  exists.
* **Binding sites.** Underline where the identifier at the cursor is bound, when
  the binder is on screen — a scope walk over the current form's datum tree
  recognising `lambda`, `let`, `let*`, `letrec`, `define`, `do` and named `let`.
  Bounded work, since the "view" is one form. It cannot reach binders from
  earlier REPL forms, which are not on screen; for those, "bound global" versus
  "unknown" is the honest signal.
* **Colour by kind**, for FX-91 and FX-87 (and FX-26): their checkers know
  what is a type, an effect and a region, and nothing else in either language
  makes that distinction visible.

**Cost.** Re-parsing per keystroke is O(n), so O(n²) over a line. Fine at REPL
sizes — but highlighting is what makes per-keystroke parsing routine rather
than occasional, which is the condition under which §1's
continuation-checkpoint reader stops being a luxury.

What is built: `DONE.md` §8.

---

## 9. Delimited control: what is still not right

SRFI 226's control features: what is still approximate, and why each was
left.

- *Winding on `call/cc` and composable application is Dybvig's, not exact.*
  An abort leaves extents one at a time, cutting to each extent's own frame, so
  every `after` runs in exactly its `dynamic-wind`'s context. Applying a
  continuation instead runs the `after`/`before` thunks from the call site
  (`%continuation-apply` in the prelude), as the old code did. Making it exact
  means reinstating a continuation in stages, running each `before` with only
  the extents outside it live; the step mechanism `%abort` uses would work, run
  in the other direction.
- *`call/cc` captures the whole machine.* SRFI 226 delimits a non-composable
  continuation by the default prompt. Here it crosses prompts, as before. Since
  every input runs under a default prompt, this only shows in programs that
  install their own.
- *A composable segment's bottom marks are appended, not merged.* If the frame
  a segment is composed onto already has a mark for the same key, both are
  visible. SRFI 226 would make them one frame's marks.
- *Not implemented:* `call-with-immediate-continuation-mark`, `parameterize`
  and parameter objects (there are none yet at all), `call-in-continuation`,
  `continuation-prompt-tag` handler conventions beyond the default.
- *Fatal escapes do not unwind.* A step-limit overrun, or a hole reached where
  there is no top-level prompt, leaves the engine without running `after`
  thunks. Nothing leaks, because the mark stack is reset with the machine, but
  the thunks do not run.
- *One held hole.* `,resume` continues the most recent; reaching a new hole
  replaces it. A stack of holes needs a way to name one that does not collide
  with `,resume`'s argument.
- *FX holes are not held.* The FX dialects answer a hole by checking and by
  evaluating the siblings the effect system allows; they do not run *to* it, so
  there is no continuation to hold. Doing so needs `%hole` to have an FX type.
- *`%prompt-result`.* A prompt is installed in argument position of an identity
  primitive, which guarantees it a frame of its own in both engines. A real
  frame kind would say so directly.

**References.**
- J. Clements, M. Felleisen. *A Tail-Recursive Machine with Stack
  Inspection.* TOPLAS 26(6), 2004. The CM machine; marks without losing tail
  calls.
- M. Flatt, G. Yu, R. B. Findler, M. Felleisen. *Adding Delimited and
  Composable Control to a Production Programming Environment.* ICFP 2007.
  Prompts, composable continuations, `dynamic-wind`, dynamic binding and
  exceptions together, and how they interact.
- M. Flatt, R. K. Dybvig. *Compiler and Runtime Support for Continuation
  Marks.* PLDI 2020. The attachments-stack implementation in Chez, the
  design to copy.
- SRFI 226, *Control Features*. The specification.

What is built: `DONE.md` §9.

---

## 10. Syntax parameters: `identifier-syntax` with a `set!` rule

Not needed yet:
`identifier-syntax`'s two-clause form with a `set!` rule (R6RS), which would
let `(set! it v)` mean something.

What is built: `DONE.md` §10.

---

## 11. Speculative analysis as you type, and moving the tooling into FX

**The idea.** The eager reader reports *read* errors as they are typed. The
same should hold for expansion errors and, in FX, type and effect errors, by
analysing each form speculatively while it is still being written. Anything run
speculatively must have no effects anyone could notice, and the language that
can *check* that is FX. So the REPL's own machinery — the eager reader, and
eventually the expander — should move from Scheme into FX, where the effect
system says what may be run on every keystroke.

**What "safe to speculate" should mean.** It is not "pure". The eager reader
returns its checkpoint continuation to its caller, so its `comefrom` effect
cannot be masked. What makes it safe is that its effects are confined to
regions the caller owns: allocation, and control on its own prompt. The
criterion to aim for is no `read` or `write` on a region the REPL shares with
the user's program.

**Left, in order.**
1. Speculative `syntax-rules` expansion for Scheme, against a throwaway copy
   of the expander state. Stop at procedural macros, which run arbitrary
   Scheme.
2. The expander and the speculative checker in FX-26.
3. Carrying more of FX-26's facts (region and control claims) through the
   lowering; and the shape loss in FX-87's eraser (§2).

What is built: `DONE.md` §11.

---

## 12. What the benchmark ports found hard to write (2026-09-29)

Nine agents ported 87 benchmarks (`scheme-bench/`, `mllang-bench/fx/`);
each header says what its port worked around. The same things came up
in batch after batch. In `PLAN.md` they are queue item Q11; the bigger
ones (identity, integers, floats, unions) are items of their own.

- **`define-rec` and the globals its members read.** A local `letrec` now
  infers them; `define-rec` still needs every global read, transitively,
  datatype constructors included, named in each member's effect (a
  `define-rec*`, or the same inference).
- **One answer type per prompt tag.** OCaml exceptions caught at several
  types need a wrapping sum, allocated at every `handle`; and a prompt
  rarely masks `goto` when a free variable's type mentions the tag's
  region, so helpers that abort must be bound inside the prompt body.
  (Proposed: a note on tags whose prompts choose their answer type.)
  Waiting on the user.
- **`quote` takes only symbols.** Constant lists of numbers, strings or
  booleans become `list` calls or `cons` chains, or an in-file reader.
  Quoted literals typed `(listof T acyclic)` would do (and §17). Waiting on
  the user.
- **Names.** `sum` is reserved; defining `get`, `null?` or `pair?`
  silently shadows the standard one for the rest of the program. Waiting on
  the user.

What is built: `DONE.md` §12.

## 13. Checker limitations the ports met

Each has a small reproduction in the port that met it:
- A `cons` in one branch of an `if` gets a fresh region instead of the one
  the other branch or the expected type fixes; a lambda passed to a
  polymorphic procedure is not checked against the solved result type. (The
  `let` case of the same is decided: left as it is.)
- Facts through the disjunctive side of `or` and `and` (the then of an `or`,
  the else of an `and`): `(if (or (= n 0) (null? xs)) …)` learns nothing in
  its then. Waits on logical types and occurrence typing, PLAN Q7.

What is built: `DONE.md` §13.

## 14. Standard operations the ports wrote themselves: the rest

- `map`, `for-each` and `fold`, which take procedures and so cannot be
  runtime primitives: they wait on a standard prelude written in FX-26
  (§22).
- `string-ci<?`.
- A `make-array` with no fill element.
- An n-ary `string-append` (PLAN Q13, O8).
- A mutable string, or an array of chars to a string without a list.

Some become generic operations by dictionary (`PLAN.md` Q8).

What is built: `DONE.md` §14.

## 15. Tools the ports wished for

- **The native REPL's definitions named.** Inner lambdas are named within
  their definitions now (`DONE.md` §15), but the native REPL compiles a
  definition as a thunk, `(lambda () init)`, so its words are
  `lambda@N` and `lambda/lambda@N` there. Name them for the definition by
  telling the compiler, not by rewriting the text: bound by a `let`, the
  definition compiled differently, and no longer inlined
  (`direct.rs`, `inlined_calls_see_a_redefinition`).
- **Start-up that grows with the program.** Before the front end was cached,
  native start-up was 2.9–3.5 s before the first iteration for `boyer`,
  `ratio-regions`, `tyan`, and 6.3 s for `parsing` with its 28 KB string.
  The front end's part is gone (0.19 s, `DONE.md` §21); what grows with the
  program is its own checking and compiling: separate compilation (`PLAN.md`
  Q9) and faster checking would both help. Re-measure first.

What is built: `DONE.md` §15.

## 16. FX source indentation (the user's, 2026-09-29)

The lint (`fixpt_tidy`) should check that `.fx` code is indented as Lisp and Scheme are: a form's
arguments under its first argument or its body indented two past its head
(`define`, `lambda`, `let`, `tagcase`, `cond` and the like), and an `if`'s
branches under its test. The user found an `if` whose else branch, itself an
`if`, sat at its parent's column (`k-synth-app-plain`, now a `cond`). An
indenter in `sexp-edit` would compute what the lint compares against.
`fx26-mode` (`editors/emacs/`) now indents as the repository does, and
re-indenting the front end with it changes 3% of the lines: those are what
the lint would report first, and the two indenters should agree.

What is built: `DONE.md` §16.

## 17. `(list CONST …)` as a constant (the user's, 2026-09-29)

The register compilers' `r_const` (and the FX-26 mirror) should recognise
`(list c …)` whose elements are all constants as a constant itself: a
frozen list made once, at compile time, as sums and products of constants
are. The type allows it: `list` gives `(listof T acyclic)`, which cannot
be written, and FX-26 has no `eq?`, so no run can tell a shared list from
a fresh one. Today each call makes its pairs at run time (inline, natively).
The rewrite of code and benchmarks to use `list` will turn up constant
lists, which is where this pays.

## 19. `eq?`: what is left (PLAN Q5)

- maybe an equality kind, as SML's `''a`, to refuse `eq?` on procedures;
- tables keyed by bloblets;
- `uniqueof` for interning, and the two-level tables, both below;
- maybe never (the user's, 2026-09-30), an `eqv?` as R7RS has it (numbers
  and characters by value, otherwise `eq?`), for tables keyed by any value
  (PLAN.md "Next", item 11).

**Later: `uniqueof`, for interning** (the user's, 2026-09-30). Interning
(hash-consing) needs exact identity, so that `eq?` is structural equality,
and contents read purely, so that interned values act as values. Today
each is had only without the other: immutable data reads purely, but
`eq?` of it is only "`#t` if equal"; a bloblet never written has exact
identity, but each read costs `(read r)`, which spreads to everything that
looks at the structure (a checker's types, say), and it is not `data`.
Symbols have both, as a special case. FX-87 and FX-91 had the general one
(`GiffordHistory/mit-psrg-fx/fx87/dist/standard.scm`, lines 225–244;
`crates/fixpt-fx91/src/fx-module.fx`):
- `(uniqueof t)`, a standard generative type;
  `unique : (subr (alloc @uniqueof) (t) (uniqueof t))`, `value` pure, and
  `eq?` exact on it.
- The allocation is at a global region, as FX-87's `@uniqueof`, not a
  region parameter: a `letregion` or `letfreeze` could mask an allocation
  at `r`, leaving a pure expression a compiler may fold or merge, which
  exact identity forbids. (Our reading; the sources give no reason.)
  FX-91's `init` effect does the same work.
- An interning table: `intern`, given a hash and an equality on `t` (a
  dictionary), gives the existing node or makes one with `unique`; its
  effect `(alloc @uniqueof)` and the table's region's.
- Weak references, or an interning table keeps every node it made alive.
- One effect with `gensym`'s (`TODO.md` §292, 2026-11-17): `@uniqueof`
  and FX-91's `init` are what `gensym` is, an allocation of no region,
  which no `letregion` discharges and no compiler merges or duplicates;
  `gensym` the symbol case of `unique`, the atom renamed to fit. Weighed
  with the user, 2026-11-17: a marker intersection `(and t unique)`
  instead would have no introduction but a generative one, and every
  type-directed copy of `t` (`r_const`, `apply`'s sharing, §17) would
  have to know it; `(uniqueof t)` opaque, represented as a fresh `t`
  itself where `t` is heap-allocated, costs as little and needs none of
  them to.
  The heap has them since 2026-10-05 (`Heap::weak_add`, for collecting the
  REPL's code); FX-26 does not yet.

**Later: an `eqtable` in two tablets, as Larceny's** (the user's,
2026-09-30; the single stamp is fine for now). With one stamp, the first
operation after any collection relinks every entry, though a minor
collection moves none of the old keys: a large, long-lived table used in
a loop that allocates pays O(entries) every nursery's worth (8 MB). Our
heap suits the split: a minor collection promotes everything live, so old
keys move only at a major one, and every young key has left the nursery
after one minor collection; the heap counts the two apart (`gc_count`,
`minor_count`).
- An old tablet stamped with the major count, a young one with the total.
- A key goes into the young tablet if it is in the nursery (the heap
  would need a cheap test for that), otherwise the old.
- On a stale stamp: after a minor collection, rehash only the young
  tablet, its entries into the old; after a major one, both.
- Check whether a collection ever moves what a `letrena` region holds,
  before its keys count as old.
- First, a benchmark: a million old keys looked up in a loop that
  allocates, to show the cost now and that the split removes it.

What is built: `DONE.md` §19.

## 20. Shape conflicts during inference are errors, and checking goes on (the user's, 2026-09-29)

A polymorphic call's result, then its arguments, are checked by outermost
shape before any binder is found unsolved. What is left: conflicts below
the outermost shape, the hint for `list`, and checking on after an error.

The problem is general, not `list`'s or `cons`'s (the user's point). `unify`
walks a pattern against an actual type only to solve unknowns, and says
nothing when their shapes differ. Every use of it in inference ignores such
a conflict. In `infer.rs` those are:
- the expected type against the result;
- each argument against its parameter, in both passes;
- a polymorphic argument instantiated at its parameter;
- `instantiate_against` (a polymorphic variable at an expected type).

`k-unify`'s uses in the FX-26 checker are the same. Any polymorphic call can
show it: `(car xs)` where a `string` is wanted and `xs` holds ints;
`(map f xs)` where an `int` is wanted; a projection at the wrong type. Below
the outermost shape, the error then comes from whatever fails next, an
unknown not solved or a later subtype check, not from the conflict itself.

To do:
1. **Make `unify` report a shape conflict** at any depth: a type constructor
   against a different one, as opposed to an unknown merely left unsolved.
   Each of its uses should then report it at once, as the mismatch it is,
   naming what was being matched: "argument 2 is a pair, `(pairof int ? r)`,
   where an `int` is expected". No choice of the unknowns could make a pair an
   `int`. Unsolved unknowns stay a hint, as now. (Alternatively, defer "not
   yet known" errors until the result has been checked against the context;
   reporting at once is simpler and names the right place.) Then add hints
   where a common mistake has an obvious repair, such as the standard `list`
   given a `cons` or `list` argument: "did you mean `(cons 1 (cons 2
   nil))`, or `(list 1 2)`?"
2. **Keep checking after an error**, to report the errors that follow from the
   same mistake, which often point at the true one. Both checkers now stop at
   the first error, because failures are returned. Going on needs:
   - errors collected, not returned;
   - a failed expression given a stand-in type that unifies with anything
     and is itself reported no further, so that one mistake does not cascade
     into noise;
   - both checkers agreeing on the list of errors, not only on the first.

What is built: `DONE.md` §20.

## 21. Verified after: certificates (the user's, 2026-09-30)

The user asked whether type and effect information carried in the code would
let the check be done once, the code cached, and later passes merely verify
it.

1. **Verifiable register code, for separate compilation (PLAN Q9)**:
   annotations a verifier checks in one linear pass, as the JVM's stack
   maps, WebAssembly's validation, Typed Assembly Language and
   proof-carrying code do. In order of difficulty:
   - types of registers and slots at entry and at branch targets;
   - each word's latent effect, the instructions' effects summed within it;
   - regions (entered and left, `letfreeze`, `acyclic`), which register
     code now forgets: typed as capabilities (Walker, Crary and
     Morrisett), a design, not an extension;
   - termination, below.
   The verifier joins the checkers in what must be right; the soundness
   notes would then need "verified code is safe", not only "checked source
   is".
2. **Termination as a checkable proof**, so that the size-change search is
   not trusted:
   - each edge of a call's graph with its local reason (a `cdr` of a
     parameter at `acyclic`; `n - 1` under a test bounding `n` below), which
     a verifier checks against the code and its types (regions first);
   - the closure's success as a ranking function, lexicographic in
     practice (Lee, "Ranking functions for size-change termination",
     TOPLAS 2009: every group that passes has one, possibly large), checked
     by one pass over the call edges; `up`'s ranking is `bound − i`;
   - where no small ranking is found, the graphs themselves, the verifier
     redoing the closure under the same limit (`MOST_GRAPHS`).
   First, cheaply: have `terminate.rs` try to extract a lexicographic
   ranking from each group that passes, over the test programs, the front
   end and the benchmark ports, and report those it cannot.

**Measured (2026-10-22, x86_64, release): where checking goes.** The
Rust checker on the whole front end takes 1.85 s; loading it lowered
takes 1.85 s more to check, 0.13 s to lower, 1.6 s to load the Scheme.
By phase, each phase's own time (timed at its entry, 2.0 s with the
timers):

| phase | share |
| --- | --- |
| synth and check, the rest | 37% |
| subtyping | 12% |
| parse (syntax to AST, types included) | 11% |
| cyclic types (`cyclic`) | 9% |
| regions (`regions_in`) | 8% |
| knots (`no_knot`) | 7% |
| module selects (`resolve_selects`) | 7% |
| substitution (`subst_memo`) | 6% |
| termination (size-change) | 1.3% |
| effect inference (`->*`, `define*`) | 1.3% |
| unification (instantiating at calls) | 1.0% |
| recording uses, for redefinition | 0.5% |

Inference proper (effects found, instantiation, the termination search)
is under 4%: the front end writes its types. A verifier of an
elaborated source form would redo most of the rest, so would save
little; what would save the 1.85 s, and the 1.6 s of loading, is a
verified *compiled* form (item 1), whose types are resolved and whose
selects, subtyping and regions are already settled. Apart from that,
the checker spends much in hashing (`RandomState`, SipHash: 8% hashing
`DVar`s, 5% cloning `SubState`'s assumptions in `sub`); a faster hash
and an assumption set not cloned per branch would be a cheap gain.

What is built: `DONE.md` §21.

## 22. A prelude, and a standard library in FX-26, after modules (the user's, 2026-09-30)

The user wants as much as can be moved out of Rust into FX-26: `map`,
`for-each` and `fold` first (they take procedures, so they cannot be
runtime primitives, which cannot call back into FX-26), then what is a
primitive today only for want of a library (`append`, `reverse`,
`array->list`, `list->array`, `max`, `min`, `zero?`, the comparisons), one
at a time, each kept only if native code stays in the ballpark.

**Waits on modules** (the user's): a prelude's names must not mix with the
REPL's globals. A module would give it separate names, exports that
cannot be reassigned (so that using `map` is a constant, adding no `(read
(globals map))` to a caller's effect, as a global would), and one check
and compilation, cached as the front end's register code is (Q9: `(unit
…)` files with `.fxi` interfaces). The prelude is then the first module
every program imports. Open with the user: first-class modules, as
FX-91's, or second-class units; how the REPL opens one. (Since
2026-10-01 first-class modules exist, PLAN Q12's M1–M7, `load-module`
among them; units and their cached compilation, Q9, do not.)

What was measured and found (2026-09-30), for when it is built:
- **Native speed.** `append`, a list's length and `max` written in FX-26
  against the Rust primitives, 20,000 rounds over 1000-element lists:
  0.380 s against 0.355 s, about 7% slower, the same allocation (44.7 M
  words) and collections. In the ballpark.
- **Termination without `spin`.** A walk of a list at a writable region
  needs `spin` (it may have been made cyclic), where a primitive checks for
  a cycle and fails instead. A library walk avoids it in two phases, one
  `letrec` group: first a fuel of, say, 1024 steps counted down; only if
  the list is longer, the rest's length by a cycle-checking pass
  (`list-length`), then that many steps. Each loop counts down a natural
  and the first hands over to the second once, so size-change accepts it:
  the type is `(subr (read @l) (ints) int)`, as a primitive's. Lists under
  the threshold pay a counter; longer ones one more pass over the rest; a
  cycle always passes the threshold and fails as the primitives do. If the
  procedure mapped lengthens the list, the second phase stops at the
  length it found. (Resetting the fuel within one procedure does not
  check: that call makes nothing smaller.) Prototype:
  `docs/research/examples/fuel-walk.fx`.
- **Step limits.** A primitive is one step; a library procedure is every
  step it takes, so a program near FX-26's default limit (20M) may need
  more fuel than before. Only interpreted paths count.
- **Stack depth.** A naive recursive `append` recurses as deep as the list
  is long; library procedures that build lists should use an accumulator
  and reverse, so that a long list cannot overflow the native stack.
- **Sorting**, wanted by an editor (2026-10-18): `list-sort` and
  `vector-sort`, stable, taking the order as a procedure; none exists.
  The Larceny prototype (`~/Dev/Emacs/yank`) sorts in 48 places
  (completions, buffer lists, the analysis's results).

## 23. What trailers cost fields-only bloblets: measure, someday (the user's, 2026-09-30)

Not now; a measurement to take at some point. Nearly every bloblet is
made with a trailer, fields-only data too (sums, products, records: a
zero-length suffix): a 2-field sum is 4 words where it could be 3.
Statically typed code reaching a known field never needs the header; the
trailer serves the collector and dynamic checks (`docs/object-model.md`,
"The fast path: the trailer"). The one bloblet without one, the
`eqtable` record (`fixpt-runtime` `eqtable.rs`), lacks it by oversight.

The measurement, or something like it: on the scheme-bench and
mllang-bench ports, how many allocations are fields-only, and what share
of words allocated their trailers are. Only if that share is large is
either change worth weighing:
- drop the trailer where the layout is static, and let the collector and
  dynamic accessors take the backward scan;
- or point at the header for fields-only bloblets, reviving tag `010`
  (`layout.rs`: "retired: pointed at an object's header"), chosen per
  object at allocation and kept for its life, so that each object has one
  pointer form and `eq?` stays a comparison of bits. Field offsets then
  do not depend on *F*. The cost is two object tags wherever one is
  tested. Find first why the uniform suffix pointer won when that tag was
  retired.

## 24. A peephole pass over register code, if the frame traffic is worth it (the user's, 2026-10-01)

In each register compiler (the Rust one, `cellular/regcode.rs`, and the
FX-26 one, `regcode*.fx`, word for word), over the items made before they
are assembled, where branches still go to labels and nothing needs moving:
- `store k s … load j s` becomes `movereg k j`, and `stack s` becomes
  `reg k`, where REGk is untouched between (no call, no call-out, no
  write of it);
- a `load j s` of the slot REGj was just stored to goes;
- a store to a slot never read after it goes;
- `save` and `pop` go once no slot is used.

This is most of what keeping parameters in registers until the first call
would buy in procedures that keep a frame, without changing how either
compiler generates code. A peephole cannot reorder, so shuffles whose
values are fetched after their registers are overwritten keep the frame;
those are what tail calls in leaves (2026-10-01, `docs/performance.md`)
already handle in the generators.

First, the data: what share of the instructions native code runs are a
frame's loads, stores, saves and pops. Tail calls in leaves removed this
kind of work and measured nothing, so build the pass only if the share is
large. Register code runs only on the native machines, which have no
counters; the ways in:
- `FIXPT_PROFILE` on the Rust cellular machine counts cells by word. The
  stack code's slot cells are a proxy for register code's frame traffic,
  not the same thing.
- A counting build of `direct.rs`, an increment per frame `ldr`/`str`
  and per instruction run, behind a feature; or a small register code
  interpreter in Rust, written only to count (exact, and slow).

## 25. Emacs: an LSP server, a REPL that lasts (the user's, 2026-10-05; PLAN Q14)

The user edits in Emacs, stock 30.2 with no configuration of its own:
`eglot`, `flymake`, `eldoc`, `xref`, `completion-at-point` and
`project.el` built in, `project.el` already knowing this repository. So
the most for the least Elisp is an LSP server that `eglot` drives, beside
a small major mode and a comint REPL. After `fx26-mode`:

2. **`fixpt lsp`.** JSON read and written by hand (`fixpt` has no external
   crates); diagnostics from both checkers with start and end, in
   characters (Emacs counts characters; our messages use `…`); hover with
   the type and effect at point, which needs the checker to keep types by
   span (it keeps only effects by span, `Checker::effect_summaries`);
   definitions' spans for `xref`; names in scope for completion. The
   speculative checker (`fixpt-cli/src/speculate.rs`) already checks
   half-typed forms and believes only errors about finished subforms: what
   diagnostics on each keystroke want.
3. **The rest of what a REPL running all day needs.** Output, results,
   errors and notes kept apart (tagged, or `--format sexp`, which Elisp's
   `read` takes as is); `C-c C-c` (SIGINT) stopping a running form, by the
   resumable fuel trap of §26.

Deferred because: the user is to use step 1 first, to learn what they
actually reach for before the server is built.

What is built: `DONE.md` §25.

## 26. Debugging compiled code: names for `lldb`, then decide (the user's, 2026-10-05; PLAN Q15)

`docs/research/debugging.md`. `lldb` already unwinds through native
frames (verified); every compiled frame is a bare address. In order:
names through the GDB JIT interface (in-memory Mach-O objects with
symbols, the registry `fixpt-native/src/faults.rs` keeps under
`FIXPT_FAULTS` made always on); source spans carried through both
compilers (for `lldb`'s lines and for our own debugger alike, and for
run-time errors' locations); then the user decides between `lldb` lines
and formatters, and a debugger of our own in the REPL, whose first piece
would be a fuel trap that calls out and resumes rather than abandoning
the run (also `^C` for §25, and a sampling point for a profiler).

Deferred because: the user is not yet sure which debugger they want; the
first two steps serve both.

Since (2026-10-27): names and frames, on Linux x86_64, for `gdb` and
`lldb` (`docs/research/debugging.md`, "Since"); the user asked for lines
and values too. Lines and values done since (DONE §142, §143). Left: arm64 (Mach-O on
macOS); the front end's own lines; the names of the values in a frame (the
compilers carrying variables' names to slots); `fixpt_lldb.py` tried on an
lldb whose Python loads; a debugger
come to a running program waits some seconds while every object is made
again with frames (fewer, larger objects would help: merge them while no
debugger is here); the underflow stub named where a return address is
one past it.

## 27. The collector's next spaces: static, large objects, and regions that reclaim everything (the user's, 2026-10-05; PLAN Q16)

What the heap has today (`crates/fixpt-heap/src/heap.rs`): a nursery,
minor collections promoting into one old semispace through a card-marking
write barrier; major collections a Cheney copy of everything live; the
regions' arenas and reaps; and the non-moving code area. What it lacks:

- **A static area.** What lives forever (a loaded image: the standard
  library, the FX-26 front end the REPL loads) is in the old space, copied
  by every major collection. The user's idea: a static area, never
  collected, with a remembered set of its own for what it points into the
  collected generations. Larceny has a static area
  (`~/Dev/LangPlay/accomplice`, `src/Rts/Sys/static-heap.c`): to read
  before designing ours.
- **A large-object space.** Every object is bump-allocated and copied,
  however big. Past a size, an object would get blocks of its own (whole
  pages), never moved: swept when the heap owns it.
- **Regions that reclaim everything they allocated.** The user's
  semantics for `letrena` and `letreap`: leaving the scope reclaims at
  once every object still allocated in it. Today
  (`heap/regions.rs`, its module comment) an object bigger than a chunk
  (64 KiB), or one allocated once the region's area is full, goes to the
  heap instead, to be reclaimed only when a collection finds it dead. With
  a large-object space, a large object allocated in a region is owned by
  the region and freed with its chunks when the scope ends (a reap's
  address range kept back, as its chunks are, until a collection finds no
  reference into it; its pages given back at once). The area being full
  (2^31 words reserved) is then an out-of-memory error, not a fallback.

Deferred because: a design to agree with the user first; each changes the
collector's core.

## 28. Introspecting the heap from inside: SRO with referrers, typed (the user's, 2026-10-05; PLAN Q15)

The retention leak of 2026-10-05 (PLAN Q13, O2) was found by asking the
heap, from Rust, who refers to what: `Heap::sro_referrers(kind, N, …)`,
the user's generalisation of SRO, gives every reachable object up to N of
its referrers (an object and field, or a root), or "more than N"; one
trace, no target. Walking back from every object of a kind (all live
cellular words, say) and tallying what the walks pass through finds what
holds things, without knowing beforehand what should be dead.

1. **From the Scheme REPL.** `%sro-referrers kind limit` (and `%path-to
   obj`), as `%sro` is an engine operation (`fixpt-runtime/src/prim.rs`:
   only the engine knows its stacks), and a test that finds the
   `c-made-now` leak again from Scheme, against the old compiler.
2. **From FX-26, typed.** What is expressible now: each object as an
   opaque mirror, `heap-object`, a standard type as `identity` and
   `eqtable` are (identity, its kind, its field count; holding a weak
   reference, so asking does not keep the answer alive); a referrer as a
   `sumof` (root, global, symbol, a field of a mirror, many); the table in
   a region the caller names, an arena say. What is not: the effect.
   Introspection reads every region, private ones too, which masking says
   no one outside can observe; and its answer depends on reachability,
   which collection timing and the optimizer (inlining, CSE, constants made
   once) change. So a new effect atom, `(introspect)`:
   - never masked: a function that introspects is never pure, whatever it
     allocates privately;
   - in effect summaries with `comefrom` and global writes, so that no
     transformation moves, merges or drops across it;
   - outside the formal core's soundness claim, as `datum`'s acyclicity
     is by contract (A3), or given a semantics there that says what it may
     observe.
3. **What delimits it.** Who may introspect what, so that a library's
   private regions or abstract types are not laid open to any caller.
   Racket's answers, *from memory, to check* (a research agent may read
   the Racket reference): **inspectors** (`make-inspector`,
   `current-inspector`) make a struct transparent only to an inspector
   superior to the one it was made under, and reflection opaque to others;
   code inspectors the same for compiled code. **Custodians** group and
   shut down resources (threads, ports) and account and limit memory per
   group. **Guardians** (Chez Scheme's; Racket's wills and executors) say
   when an object has become unreachable, which our weak references
   already do in part. For FX-26 the question is how an inspector-like
   capability shows in types: perhaps `(introspect r)` on a region (an
   inspector as a region one must be given), so that what a scope
   allocates privately stays out of reach unless it hands the capability
   out.

Deferred because: the debugger (§26) is the first client; item 1 is small
and could come first.

## 32. Remove `,redefine b|r` (the user's, 2026-10-05)

`,redefine b|r` says ahead what the next redefinition that would break
definitions does, and `ask_redefine` asks it at a terminal
(`fixpt-cli/src/fx26.rs`; `Fx26Session::next_redefine`, `Redefine`). At
the REPL re-runs now wait (`DONE.md` §29), so no redefinition breaks
anything there, and neither is ever reached. Remove the command, the
question and their help line; keep `Redefine` only if a session that
re-runs at once still wants to refuse (the `tests/redefine.rs` cases
`keeping_a_value_and_refusing` use it), else remove it too, and the
paragraph of `docs/fx26.md`, "Redefinition", that describes it.

Deferred because: the user's choice; nothing is wrong meanwhile.

## 33. Shape and how a type is defined: two axes, two kinds (the user's, 2026-10-05)

`docs/research/shapes.md`, "Two axes, not one". The shape of the run-time
values (flat ≤ tree, no sharing, perhaps `linear` ≤ acyclic ≤ graphic,
today's `data`, perhaps `serial` ≤ a top with functions and generative types, which cannot be sent over the
wire) is one property; how the type itself is defined (PolyP's
fixed points of one-parameter functors ≤ regular ≤ `type`, purely static,
with casts of no run-time effect between definitions of the same
structure) is another. `data` mixes them today. Generativity per
constructor (`docs/research/generative-types.md` §6, 2026-11-13)
would make the serializable values a type's non-generative fragment. To do: name both, say how
each is written in type expressions and how they compose, and where each
is checked.

Deferred because: the user's, to think through before designing; it bears
on Q8's generic operations and on shapes' syntax, both open.

## 35. Provenance in the names of our code (the user's, 2026-10-05)

`FIXPT_SYMBOLS` names (`docs/performance.md`, "Profiling with `sample`")
say what kind of code a frame is (`word`, `register word`, `native`, the
machines' routines and stubs), not which compiler made it (the Rust one or
the one written in FX-26), which assembler placed it (`assemble_word` or
`native.fx`), nor how (inlining, specialization, versions). A profile
comparing the oracles with the FX-26 pieces wants that. The map's name is
free text, so the cheap form is a tag, `k-check [register code; FX-26
compiler; Rust assembler]`; the word records none of it, so it needs a
field on the word, or a tag given to `install` by whoever assembled it.

Deferred because: names first; add provenance when a profile needs to
tell the two apart.

## 36. A Scheme session recompiles its whole program at every evaluation (found 2026-10-05)

`Session::eval_forms_raw` keeps one program arena for the session; each
evaluation expands the new forms into it, then runs `fixpt_core::analyze`
over all of it and `Prepared::update`, which compiles all of it again
(`build_thunk` → `compile` → `assign::convert`, which clones it). So the
k-th evaluation costs in proportion to everything evaluated before it, and
a session of N evaluations is quadratic. Loading the lowered front end
form by form was 3 s of every session's start until it was done in one
evaluation (`docs/performance.md`, "Loading the lowered front end in one
evaluation"); the Scheme REPL, and anything that evaluates form by form,
still pays it. Compile only the new top-level forms, against what earlier
ones defined (their closures already hold their own code, as `update`'s
comment says), and analyze only them.

Deferred because: the front end's loading, the cost the suite paid, is
fixed; this is the general case.

## 38. Re-exported module members that name other members (found 2026-10-05)

A re-export of a member that names no other member is inlined now
(`DONE.md` §38). Left, deliberately (the user's: the re-exports are a
crutch while the front end moves into modules; fast enough, not every
cycle):
- **A member that names another member** is still called, not inlined:
  its body, inlined outside the module, would name a member that is only
  a slot of the module's code. To inline it, the compiler would compile
  such a name as the member's field of the module in its global (two
  loads), behind a guard on that global; or make a top-level module's
  members hidden globals.
- **Native code** does not inline re-exports: the loop of `DONE.md` §38
  natively, 400 M calls, 0.57 s against 0.51 s direct, unchanged.

Measure a hot file moved into a module before doing either.

## 39. A checker's arena grows for the whole session (the user's, 2026-10-06)

Every type node, binder and generative type a checker makes is an entry
in a vector (`Arena`'s `tys`, `Checker::generatives`; the FX-26 checker's
`k-tys` and its tables), named by its index, and none is ever removed: in
a long REPL session, the types of definitions since redefined, and every
form's intermediate types, stay. An index names nothing a collector can
see, so the heap's collector cannot help, nor can a weak table keyed by
them.

Two parts, in both checkers (they must agree on what they print):
- **A nursery per REPL form**: check each form in a scratch arena, copy
  what the new globals reach into the session's, drop the rest. Most of a
  form's types (inference variables, intermediate and error-path types)
  die with it. Old generations, a generative type redefined, stay.
- **The FX-26 checker's types as heap objects**, pointing at each other,
  links included, instead of indices into `k-tys`: the heap's collector
  then reclaims what nothing reaches, and the tables that must not keep a
  type alive (memo and fact tables) become weak tables. The Rust checker
  keeps its arena (`Rc` would leak recursive types, which are cycles); for
  it, an occasional copying pass from the session's roots, renumbering.

Done first: the ids are checked (`DONE.md` §39).

## 40. A call graph from the code, not from names (the user's, 2026-10-06)

The front end's cycles were found by a regular expression over names
(definitions, and the names their bodies mention): enough to size the
cycles, not to trust. A tool that extracts the real call graph of an FX-26
program, from the checked trees (a call's callee known statically, or by
a control-flow analysis such as k-CFA where it is a value), would serve
the cycle work (`TODO.md` §34), dead-code checks and the profiler's
callers.

## 41. One set of decisions, two back ends (the user's, 2026-10-06)

The stack and register compilers call each other: the register compiler
makes each word's twin as the stack compiler makes the word, and calls it
back for words it needs (specialized copies). A middle phase would make
the decisions they share once, so that each is a back end over a decided
program and the front end's last hook cycle between them goes:
`docs/research/compiler-middle-phase.md`, for review before any code.
Steps 1–4 done in both compilers (2026-10-06): copies memoized, the
procedure table, every call decided in the plan (inlined bodies and
copies included), and twins as a phase, the hooks `c-register-code` and
`c-standard-register-code` gone. Step 5 (2026-10-06): the register
compiler's own three hooks (`r-module-code`, `r-reshape-code`,
`r-leaf-call`) removed by folding their knot into `regcode-core.fx`'s
recursive group, 1127 lines, over the 1000-line limit by the user's
decision (`crates/fixpt-tidy/fx-size-debt.txt`).

To revisit (the user's: "we can think about coming back here and
addressing this in a cleaner way later"): bring `regcode-core.fx` back
under the limit without hooks. The options weighed: pass the recursion
explicitly (the module and leaf-call code take `r-exp`, `r-exp-as-is`,
`r-lambda`, `r-make-frozen`, `r-into` as parameters, and move before the
core); the same as a functor module (M5) over the core's procedures; or
split the core group at a seam (calls, inlining and specialization,
~300 lines) with the recursion passed across it.

## 42. Constant globals folded where they are used (the user's, 2026-10-06)

Neither compiler folds a global defined as a constant: every use of
`tag-pair` or `n-base` (`layout.fx`, `native-layout.fx`), and of any
program's `(define k int 5)`, is a `global` load, in stack code and in
register code alike, because a global may be redefined. Checked: a
top-level `(define tag-a int 5)` and a module member re-exported as
`(define tag-b (with m tag-b))` compile to the same `global` load, so
making the generated files modules changes nothing here, but neither is
folded.

What would let them fold, types first (no new syntax): a global the
checker sees defined once as a literal (or a constant expression of
literals and such globals) and never assigned, whose definition no later
form redefines. The front end is checked whole, so for it that is known
at compile time; a REPL session is not, and a redefinition there must
still be seen, as inlined calls see one now: behind a guard on the
global, or by recompiling what folded it.

To decide with the user: whether redefining such a constant should stay
allowed (and pay a guard, or a recompile), or be refused for globals
defined by a module (`layout-module` and its kin), where nothing outside
the module can assign them. Measure first: how many `global` loads of
constants the self-compile and the native compiler run, and what folding
them saves.

Measured (2026-10-07; `FIXPT_PROFILE_PHASE` with `FIXPT_PROFILE_GLOBALS`,
which counts each `global` read by name on the Rust machine): of the
self-compile's global reads, constants are few. Check: 34.5 M reads, 31 K
of constants (0.1%, seven of them: `k-int`, `k-bool`, …). Compile: 6.8 M
reads, 420 K of constants (6.2%, 73: `routine-slot`, `register-regs`,
`rop-field`, …). Natively each is a load or two: folding them all would
save about a millisecond of the self-compile. Statically, 932 uses of 229
constant globals, 601 in `native.fx` (arm64's register numbers), 94 an
operand of arithmetic or a comparison; none reached through a `with` in
a procedure body (a path, the user's: to generalize to when it occurs).
`native.fx`, which the self-compile does not run, is not measured yet.
What the reads are instead: procedures, at calls. Check reads `k-resolve`
9.6 M times, `k-get` 5.2 M, `k-has-id?` 3.3 M: a call of a global through
its cell, a check that it holds a closure, and the call. That is PLAN's
"the rest of known calls", worth more than this. (No: natively a global's
procedure is already bound to its code when its machine code is made,
`global_value`'s `Field::Code`, so those calls are direct; the counts
were the stack code's on the Rust machine. Lesson recorded: predict a
compiler's gain from the native code, not from an interpreter's counts.)

Measured natively (2026-10-07), the best case for folding: a loop of 10^9
iterations whose only work is adding a constant, `(+ acc k)` against
`(+ acc 3)`, under `--calling-convention native`: 0.564, 0.559 s against
0.556, 0.558 s, under 1%. The global costs four instructions an
iteration (a load of the cell, of its value, a tag test, a move), none
on the loop's dependence chain, so the processor overlaps them with the
loop's own. Folding would save code, not time: not built. Worth looking
at again only if a constant's folding would decide a test or remove a
branch in hot code (immediates alone do not pay), or for code size.

Built after all (2026-10-07, the user's: "the reason to constant fold is
because of the *other* optimizations it unlocks downstream"): a fast
version folds the constant globals its body names (`r_consts_named`;
`r-consts-named`), each behind a `value-guard` at its start, the
assumption the inlining guards make for closures, here of the same word
(an immediate, or an object by identity, so it scales to constants that
are objects); everything downstream then sees a constant (`RLoc::Const`,
`rl-const`): tests decided, branches gone, immediates, constant arguments
to inlined calls. Both compilers; every machine runs `value-guard`, and
the native compiler drops it where the cell holds the value when the
code is made. Left: the REPL folds nothing yet (each form is compiled
apart, and the session would have to tell the compiler the constants, as
it tells it inlining candidates); globals reached by a path; constants
that are objects (only immediates are noted as constants so far). And
the fast versions themselves are rare in the front end (2 procedures
fold a constant), being kept only for leaves and loops whose effect
allows: what folding unlocks there depends on that policy.

One guard since (2026-10-07, the user's: one guard "that checks if the
global was written", not one per kind of value; and no tracking of who
depends on a write, which could leak, "keep the opening check"): a
`global-guard g n` tests that `g` has been written `n` times, a count
every machine's write adds to (`docs/performance.md`, "One guard"). So
the guard is the same for a procedure, a constant of any kind (a list or
array literal costs no more than an immediate) and a module. Constants
reached by a path are folded now: a `with`'s member of a global module
that is a literal, behind the module's guard; and a `with` in a leaf
keeps its values in registers. Left: the REPL folds nothing yet (each
form is compiled apart, and the session would have to tell the compiler
the constants); constants that are objects (only literals are noted).

## 43. A survey of list searches in the front end (the user's, 2026-10-07)

"Seems like we keep hitting this": a list searched once per item of
something that grows with the program, so the work is quadratic. Found
one at a time so far: `c-field-index` (a table since), printing a type
(quadratic in the type names in scope, `docs/performance.md`, "Printing
a type was quadratic"), a `with` binding its whole module (only what its
body names since), and the FX-26 compiler's count of writes (`c-writes`,
a list appended at each of the front end's 4479 definitions and searched
at each: `fx words` 252 → 262–272 ms, a table by name since). Survey the
rest instead of waiting for the next. A first pass by pattern (a helper
recurring on `(cdr …)` and comparing `(car (car …))`, or named `-in`,
`-of`, `-named`, `-without`, `-find`) finds about 60 in the front end:
13 in `compile-programs.fx`, 8 in `compile.fx`, 6 each in `regcode.fx`
and `regcode-exps.fx`, 5 in `evaluator.fx`, 4 each in `compile-plan.fx`,
`check-types.fx` and `check-terminate.fx`, and fewer elsewhere. For each:
how long its list gets on the self-compile (the front end) and how often
it is searched, counted on the native path (`docs/performance.md`; not
on an interpreter's counts); then a table where both grow with the
program, and nothing where the list stays short (a module's members, a
lambda's parameters).

The survey, first pass (2026-10-07): the compile phase of the front end
compiling itself, as register code on the Rust machine, cells by word
(`FIXPT_PROFILE_PHASE=compile`, `tests/bootstrap.rs`'s
`probe_phases_as_register_code`): 781.6 M cells. The searches at the top:

| word                                   | cells  | share | its list                         |
| -------------------------------------- | -----: | ----: | -------------------------------- |
| `c-find`                               | 71.7 M | 9.2%  | a procedure's locals, per name   |
| `standard-primitive`                   | 69.6 M | 8.9%  | a `cond` of 293 `string=?`       |
| `c-with-in`, `c-with-places-in`        | 61.0 M | 7.8%  | every `with` (1431), per `with`  |
| `exp-start`, `exp-end`                 | 67.1 M | 8.6%  | (a dispatch, not a search)       |
| `r-where`                              | 26.8 M | 3.4%  | register code's locals, per name |
| `c-member?`                            | 24.2 M | 3.1%  | free names, bound names          |
| `p-inline-named` (and `r-inline-named`)| 22.3 M | 2.9%  | every inlining note, per call    |

Done, where the list grows with the program or is large for nothing: the
`with`s indexed by where each starts (`c-with-index`); `standard-primitive`
generated as a `cond` on the name's length, then the names of that length;
the inlining notes kept by name too (`c-inlines-by-name`, beside the list
genv pruning walks). The compile phase: 781.6 M → 632.6 M cells (−19%);
the front end compiled by FX-26 (`fx words`), back to back against HEAD,
four runs: 273.8 / 280.9 / 313.4 / 284.4 → 251.9 / 249.5 / 278.5 / 255.0
ms (about −10%). Left: `c-find` and `r-where`, scans of a procedure's
locals, which grow with a procedure, not the program (a long `let*`
pays); `c-member?`'s callers (17), sets of names kept as lists; and
`c-genv-limits`, which walks every inlining note at each global made.

Second pass, the check phase (2026-10-11, after `DONE.md` §69's bucket
fix): `FIXPT_PROFILE_PHASE=check`, the same probe (nine minutes), 5.23 G
cells. The top, by word itself:

| word                      |   cells | share | what it is                     |
| ------------------------- | ------: | ----: | ------------------------------ |
| `k-has-name?`             | 433.6 M |  8.3% | a name in a list of names      |
| `k-resolve`               | 335.3 M |  6.4% | a type's link followed         |
| `k-on-path?`              | 250.9 M |  4.8% | the cycle walk's path, a list  |
| `bucket-find` (tables)    | 228.1 M |  4.4% | a table's bucket searched      |
| `k-cyclic-from?`          | 205.7 M |  3.9% | the `acyclic` check's walk     |
| `k-length`                | 182.0 M |  3.5% | a list's length, counted again |
| `rehash-bucket`, `-array` | 251.0 M |  4.8% | tables growing                 |
| `k-strail-in?`            |  85.3 M |  1.6% | a subtyping trail, a list      |

These are the Rust machine's cells, not native time: a memo of
`k-with-used`, `k-has-name?`'s largest caller by reading, changed the
native `fx check` by nothing measurable. To do: time natively (with
`FIXPT_SYMBOLS` and `fixpt-symbolize`) the callers of `k-has-name?`,
`k-on-path?` and `k-length` before changing any; tables that grow from
empty might start at the size they reach. Natively the top FX-26 word of the
whole front-end compile was the assembler's `arm-times-pow2`: fixed
(`docs/performance.md`, "`fx arm64` halved"). And the Rust checker's
`lookup` (with `is_standard` and a dozen like it) scanned every binding in
scope for a name: an index now (`Bindings`), `check` on the front end
568 → 520 ms. Its `mask` walks each masked expression's free names
(`free_into`, about a fifth of the Rust `check` now): a node's free names
could be kept as it is checked, if `with`'s facts allow.

## 44. One simplifier: propagation, folding and reduction together (the user's, 2026-10-07)

"We probably need to combine these things together. Eg arith eval yields
more constants which can then be propagated, and so on." Constant
propagation, arithmetic folding and reduction (`x*1`, `x+0`, constants
combined across operations), and branch reduction (a known test; a test
repeated on a path; `tagcase` on a known variant) each make work for the
others, and inlining makes more for all of them; run as separate passes,
each misses what the next would have shown it. The classic results:
Wegman and Zadeck, "Constant Propagation with Conditional Branches"
(TOPLAS 13(2), 1991), sparse conditional constant propagation, which
finds more constants than propagation and dead-branch removal apart;
Click and Cooper, "Combining Analyses, Combining Optimizations" (TOPLAS
17(2), 1995), the general case; Twobit's pass 2 (Clinger), an iterated
simplifier of inlining, folding, copy propagation and dead code removal.

The shape: one simplifier per lambda body, in the middle phase (where
the plan, inlining and specialization are decided for both back ends),
before register code. An environment maps each name to a constant, a
copy of another name, or unknown; each step does what applies (fold an
operation, decide a test, drop an unused binding, inline a small known
call, reduce an identity), and it repeats until nothing changes, within a
bound, its growth kept as the inline limits keep it. Inside an arm the
test is known (`x` is 0 in `(if (= x 0) …)`'s then-arm). It works under
a fast version's assumptions, so the globals and module members folded
behind guards (§42) join in; in a plain version it stops at a call's
guard. Only what is pure is moved or dropped (the effect summaries), and
integers are folded only where neither compiler can overflow. Both
compilers, agreeing.

First, a baseline (`fixpt regcode-survey`): what the register code made
today still leaves to fold, decide or reduce, in the benchmarks and the
front end, so the simplifier can be judged against it.

The baseline (2026-10-07, `fixpt regcode-survey`, static counts over
register code, the Rust compiler's, which FX-26's matches; what is known
is forgotten where branches meet, so an under-count of what a simplifier
that merges paths finds). The benchmarks: nothing left, in every
category. The front end (2904 words, 439 786 cells), counts with those
in loops in parentheses:

| finding                                  | as made  | literals propagated |
| ---------------------------------------- | -------- | ------------------- |
| operation on constants                   | 2 (0)    | 59 (0)              |
| branch on a constant                     | 0        | 30 (0)              |
| identity (`+ 0`, `* 1`)                  | 0        | 0                   |
| test repeated on a path                  | 1 (0)    | 1 (0)               |
| pure operation repeated                  | 86 (52)  | 90 (52)             |
| global load of a literal                 | 996 (80) | —                   |
| global module's literal member read      | 263 (10) | —                   |

"Literals propagated" (`--propagate`): the globals and module members
holding literals taken as known everywhere, not only in fast versions,
and `+ - * < = eq` on constants worked out, so what they make is known
in turn. So in the code as written, the cascade is small: 59 operations
and 30 branches more, none in a loop. What is left in loops is `car`
taken twice (63 of the 86; list searches testing `(car (car xs))` and
returning `(cdr (car xs))`), which common subexpressions do not merge,
a pair's field not being known not to change; and 80 loads of literal
globals. A planted case (`(if (< x k) (if (< x k) (+ x 0) 2) (* k 2))`)
shows what is missing today: `(+ x 0)` kept, the second test kept, and
`(* 3 2)` not folded even in the fast version that knows `k` (`*` is a
primitive the folding does not know). What the survey cannot see is what
inlining would expose once these are done; it counts what is there.

`car` taken twice, timed (2026-10-07, the user's question: merge it where
the pair cannot change?): an association list of 200 searched 20 000
times, `(= (car (car xs)) k) (cdr (car xs))` against `(car xs)` bound
once, three rounds in both orders, best of 9: natively 3.6 / 3.6, 3.6 /
3.6, 3.5 / 3.5 ms; register code 3.7–5.1 ms either way, by order. No
difference: the second `car` reads a word loaded a few instructions
before, from L1, beside the comparison. Merging it would not need the
pair immutable (nothing between the two reads writes anything, which the
effect summaries say), but it is not worth building for time.

List literals propagated (the user's idea, 2026-10-07): where a list is
known, `car`, `cdr` and `null?` fold, and a recursion over it can be
unrolled. Where it occurs: the front end, nowhere (3 `(list <literal>
…)`); the benchmark ports, 82 in 17 files, nearly all built with computed
elements (`dynamic.fx`'s `(list 'quote syntax-arg)`), the exception
`parsing.fx`: eight global sets of token kinds, `(define k-list syms
(list 'lparen 'quote …))`, each tested by `(one-of? t k-list)`, a
recursion over the list. Unrolled by hand into `(or (symbol=? t 'lparen)
…)` at its 10 sites, at 100 iterations, best of 5: register code 92.2 →
81.7 ms, and 91.9 → 81.6 ms in the other order; compiled words 834 → 787
ms. About 11% of the benchmark.

What it takes: the list must be immutable by its type. `syms` is
`(listof symbol @heap)`, which a `set-car!` anywhere may write; a list
built in order may be `acyclic` with no `letfreeze` (`docs/fx26.md`,
"Finite data"), so the port would say `(listof symbol acyclic)`. Then:
a list of constants in `acyclic` or `const` is constant data, made once
while compiling as sums and products are; `car`, `cdr`, `null?` of it
fold (reading frozen heap data is pure); and a call of a small recursive
procedure with a constant list argument is unrolled, inlining it once
for each element, bounded by the list's length and a size limit: the
simplifier above, its first customer.

Built (2026-10-07): constant lists, folded and unrolled, both compilers.
- Both checkers note each top-level definition typed a list in a frozen
  region (`frozen_defines`, the fact -501); its value, if built of
  literals, is made once as constant data (`const_list`; `c-const-list`),
  seen through calls of small procedures noted for inlining, so a helper
  that builds a list (`parsing.fx`'s `syms5`) is no obstacle (the user's
  question: "why aren't we inlining sym5?"). `nil` is a constant list.
- `car` and `cdr` of a constant pair fold (`r_const`; `r-fold`).
- A small procedure that calls itself (`unrolls`; `c-unrolls`, by name) is
  unrolled where called with a constant list, a constant here or a global
  holding one: its body inlined with the list known, its call of itself on
  the rest unrolled in turn, at most 16 deep, until the test that ends the
  list is decided. Behind guards on the procedure's global (at the
  outermost call only; its body writes no global) and each global a list
  was read from; where one fails, the call, the list read from its global
  again. Not planned: each level knows a different list.
- The FX-26 compiler keeps its constant lists apart from the other
  constants, by name, and its unroll notes by name (the user's: segregate
  what a call asks of, rather than a flag to skip asking).

`parsing.fx`'s token sets typed `acyclic` (the user's approval): register
code 91.7 / 92.0 → 84.0 / 83.6 ms at 100 iterations, against HEAD back to
back; the hand-unrolled version, 82.5–82.9. The front end compiled by
FX-26 (`fx words`): 265.4 / 261.5 → 273.5 / 265.3 ms, the front end itself
1.2% longer. Tests: `programs/run/unrolled-lists.fx` (`register_code.rs`,
`direct.rs`, with `k` redefined).

The planted case's gaps closed (2026-10-07, the user's "smaller, self
contained thing" first), both compilers: `*` folds on constants whose
product is under 2^30; `x + 0`, `0 + x`, `x - 0`, `x * 1`, `1 * x` are `x`
(`r_identity_arg`); and a comparison of places and literal constants that
an `if` around decided is known in its arms (`RLoc::Test` in Rust's
environment, `rl-test` in FX-26's: scoped as bindings are, so not seen in
an inlined body or a lambda). The planted case's fast version: 72 → 53
cells, the second test and `+ 0` gone, `(* k 2)` the constant 6
(`register_code.rs`, `identities_decided_tests_and_products_fold`). The
FX-26 compiler's cost: the front end's `fx words` 264.3 / 264.2 → 272.6 /
272.5 ms, 3%; a first version that keyed decided tests by a symbol made
from a string cost 10% (the key built at every comparison `r-known` sees),
the second compares structurally, and only for comparisons. To look at
again with §43.

## 45. Cdr-coding frozen lists (the user's, 2026-10-07)

The user's idea: we control the value representation, the allocator and
the collector, so a list's spine could be laid out compactly: a cell whose
successor is the next cell in memory, rather than a pointer to another
pair. The classic design (Hansen 1969; Clark and Green 1977, who found most
`cdr`s point to the very next cell; Bobrow and Clark 1979; the MIT Lisp
Machine and the Symbolics 3600's 2-bit cdr codes; Li and Hudak 1986;
Shao, Reppy and Appel, "Unrolling lists", LFP 1994, for typed languages
with immutable lists). Papers, as they are found, under
`docs/research/papers/cdr-coding/` with `SOURCES.md` (uncommitted).

Why FX-26 may do better than the Lisp machines did: their cost was
`rplacd` of a cell in the middle of a run, which needed forwarding
("invisible") pointers that every access had to follow. FX-26's types say
which lists nothing writes, `acyclic` and `const` (the constant lists of
§44 among them), so compacting only those needs no forwarding at all; and
`eq?` on frozen data already promises only that `#t` means equal
(`docs/fx26.md`), so a run may be copied or shared.

What it would take, and what to measure first:
- A representation: a spare bit in a cell's car word, or a run as an
  object kind of its own; `cdr` of a compacted cell the address of the next
  cell, so a pair's identity stays its car's address.
- The collector: a run copied as one object; pointers into its middle
  (what `cdr` returns) mapped back to the run, or each cell able to find
  its run's start.
- Who makes runs: `list` of known length; the copying collector, copying a
  frozen spine as one run (Clark and Green's data says copying already
  almost lays lists out so); constant lists made while compiling.
- Measure first: after a collection, how many frozen pairs' cdrs already
  point to the adjacent cell, and how much of the benchmarks' and the
  front end's time goes to walking frozen spines; then whether halving a
  spine's words pays natively (`car`/`cdr` stay one load; the gain would
  be cache and allocation).

What the papers say (a research agent's reading, 2026-10-07;
`docs/research/papers/cdr-coding/SOURCES.md`; Hansen, Clark and Green, and
Li and Hudak are paywalled or unavailable, read at the abstract only):
- Adjacency: Bobrow and Clark's Table II, five Interlisp programs: 53.7–
  75.8% of cdrs within one cell before linearizing, about 99% to the next
  cell after a cdr-first linearizing pass.
- `rplacd` is the difficulty: about half of all cells see one, counting
  the list primitives' own; the answer was the invisible cell (its car
  forwards to the real cell), with `eq` made to see through it, and on
  the CADR the car moved and a forwarding pointer left.
- Collectors: a copying or compacting one builds the runs; Moon (LFP
  1984) copies about depth-first, so children land near their parent.
- Benefit claimed: about half the space, at little cost on microcoded
  machines. Against it on modern machines: Shao, Reppy and Appel (1994)
  find run-time cdr-coding unattractive, its tag test on every `car`
  lengthening control dependences, and unroll immutable lists at compile
  time instead (two items a cell: a quarter fewer words and loads for
  lists past two, half the cdr links and nil tests). Read before quoting
  their measurements. Nothing after the 1990s re-measures run-time
  cdr-coding that the agent found.
So for FX-26: the frozen subset removes the `rplacd` problem; Shao et
al.'s point (a test on every `car`) is what to measure natively, and their
compile-time unrolling, chosen by type, is the alternative to weigh.

## 46. A `case` on atoms (the user's question, 2026-10-07)

FX-26 dispatches on a sum's variants with `tagcase`, and on anything else
with `cond`: there is no `case` on symbols, integers, characters or
strings. Where a program means `case`, it writes a chain of comparisons
or a search of a list: `parsing.fx`'s `(one-of? t k-list)`, whose Scheme
original is `case` (§44 unrolls it back), and the generated
`standard-primitive`, a `cond` of 293 `string=?` (§43 now splits it by
length first). A `case` whose data are literals by definition would say
what is meant, need no constant-list unrolling, and let the compilers
choose the dispatch: a jump table or range test on small integers and
characters, a compare chain or a hash on interned symbols (`eq`), a test
of the length first on strings. Typing is plain: the key's type, the data
of it, every arm's result the `case`'s. Both checkers, both compilers, the
lowering (Scheme's own `case`) and the evaluator.

**First step, done (2026-10-07):** `case` as a derived form in both
parsers, as `cond` is: `(let ((%case-key key)) …)` and a chain of `if`s,
each datum compared by its kind's equality (`=`, `char=?`, `string=?`,
`symbol=?`, `bool=?`), several data to a clause as an `or`. The data are
of one kind and distinct, floats and `#u` refused, `else` required; the
parsers agree on the trees and on each refusal
(`tests/parser.rs`, `case_parse_errors_agree`), and
`programs/run/case.fx` answers the same lowered, on the Rust machine and
natively. Every checker, compiler and machine sees only what it already
handled. **Left:** the dispatch, as a recognition of comparison chains on
one variable in the compilers, which helps a hand-written `cond` as much;
then the front end's own `cond`s on a symbol rewritten as `case`.

**Dispatch (2026-10-07).** A `case` of many data is two searches by
halving, made when it is expanded (both parsers, the same trees): the
clause's index from the data sorted by the integer, or by the key's hash
computed once (`string-hash`, `symbol-name-hash`, their values known at
parse time from the same functions, `fixpt_heap::heap::string_hash_of`,
`symbol_hash_of`), leaves of three or fewer testing the key itself (so a
collision is only slower); then the body from the index. With a clause per
datum and an `else` of one atom, each leaf gives its body and the `else`,
with no second search. From how many data, measured natively (register
code, 2M dispatches, against the same `cond`): integers 8 (32 with an
index), symbols 32 (64), strings 16; characters never (`char->integer` a
call-out against `char=?` one instruction). At 64 symbols 53 -> 22 ms, at
32 strings 96 -> 39 ms, at 32 integers 21 -> 13 ms. The FX-26 evaluator
learned `string-hash` and `symbol-name-hash`. Test
`programs/run/case-tree.fx`, both forms of each kind, every machine.

**Front end rewritten (2026-10-07).** Every `cond` in the front end that
compares one variable with literals is a `case` (the generated
`standard.fx` and `native-layout.fx` from their generators): 63 whole, 11
whose other tests go in the `else`, moved after the literals only where
each such test is a predicate on a literal set found disjoint from the
literals after it (`region-form?`, `bloblet-form?`, `k-module-type-head?`,
`std-eq-name?`, `region-prim?`, `+`/`-`), and `char-in?` on a literal
string as its characters. A `case` on a variable compares it as it is,
with no `let` (both parsers), so it compiles as the `cond` did: of the
front end's 1294 words, all compile the same but `parse-form`,
`k-parse-type-form`, `k-synth-app`, `apply-prim` (reordered) and
`read-hash` (no `char-in?` scan). No nested `if`s compared one variable
twice. The source is 8 KB smaller, its lines 4 fewer; the front end's
times the same. Clauses keep the first on the `case`'s line, as fx26-mode
indents it, where that fits in 100 columns.

**Hygiene (the user, 2026-10-07).** An expansion's own variable is named
for what its form does not mention (`fresh_name`, `fresh-name`: `%case-key`,
else `%case-key1`, …), in `case`, `confirm-length`, `acyclic` and
`confirm-nat`, the same in both parsers; nothing refers to a name it does
not write, so it captures nothing (`programs/sizes/fresh-temporaries.fx`;
not under `run/`, which the FX-26 evaluator runs too: it has no
`length-is?`, `acyclic?` or `nat?` yet, and `evaluator.fx` is at 992
lines, so they wait on a split).
**Done (2026-10-07): the names an expansion calls.** They could be
shadowed or redefined (`(let ((= (lambda ((a int) (b int)) #t))) (case 2
((1) 'one) (else 'other)))` answered `one`). Now every expansion calls
`(with #%fx name)`, the standard binding whatever binds `name` there
(`docs/fx26.md`, "`#%fx`"): both readers read `#%fx` (no other `#%`), both
checkers type it and refuse it bound, every rule keyed on a standard name
asks `standard_ref`/`k-std-op`, which accepts it, and where nothing shadows
`name` both checkers note it plain (fact -502) and both compilers read it
as the plain `name` from that fact alone (`Compiler::exp_at`,
`c-plain-fx`; the tree is not rewritten), so `case.fx` compiles to the
same code to the cell. Shadowed, the lowering, both
compilers' stack and register code, and the FX-26 evaluator give the
standard operation (`programs/run/standard-refs.fx`, every machine). The
audit of name-keyed rules found F15 and F16 (`soundness-findings.md`).
**Left:** `(with #%fx nil)` is not of the type `nil` where nothing says
which list, as `nil` is (`DONE.md` §48). (Where a type is expected, a
polymorphic value through `#%fx` is instantiated as the plain name is,
since 2026-10-08, for `quote`'s sake.)

**Prior art (the user's pointer):** Clinger, "Rapid Case Dispatch in
Scheme", Scheme Workshop 2006 (`docs/research/papers/case-dispatch/`,
gitignored; `SOURCES.md` there). Larceny's Twobit recovers the clauses
from `if` chains of `eq?`/`eqv?`/`memq`/`memv` on one variable, so it
helps code with no `case` in it (p. 64); below 12 constants it keeps the
sequential search (p. 64; `src/Compiler/pass2if.sch:15-21`). Otherwise it
dispatches three times: on the type (characters, symbols, other
constants, then fixnums), to a clause index, then by binary search on
that index (p. 63, fig. 1). Fixnums and characters (as their codes) get
a range check, then a table if `hi - lo < 5 × intervals`, else a binary
search on intervals (p. 65; `pass2if.sch:454`). Symbols get a closed hash
table probed in straight-line code to the largest distance the compiler
found (`pass2if.sch:572`). The hash is computed at intern time and stored
in the symbol (p. 65; `Lib/Common/oblist.sch:36`); it is a function of the
name alone, `string-hash` (`Lib/Common/string.sch:269`), which Twobit
duplicates by hand (`pass2if.sch:764-794`). At 1000 symbols the result was
.13 s against 3.94 s sequentially, per million dispatches (Table 1, p. 68).
Ours already has that hash: each symbol's slot 1 is FNV-1a of its name,
made by `intern` (`crates/fixpt-heap/src/heap.rs:1196`), so a compiler can
compute it from the datum. One function shared by the heap and the
compilers keeps the two the same, with no copy to keep in sync. FX-26 is
typed, so the dispatch on the type is not needed: the key's type is the
data's kind.

## 47. Second-class `cwcc` and `certify-*`: revisit (the user's, 2026-10-07)

F15 and F16 (`docs/research/soundness-findings.md`) were closed by making
`cwcc`, `certify-length`, `certify-acyclic` and `certify-nat` second class:
named only as a call's operator, past `proj` and `the`, so that every call
meets the rule that finds it by name. That is a restriction, not a typing:
the rules still rest on a name, not on anything a type says. Come back to
it, and ask whether the types themselves can carry what the rules check,
so the operations can be first class again:
- `cwcc`: F3 and F9's question is whether the receiver's continuation can
  outlive the call. An effect or a region on the continuation's type (it
  escapes only into storage the type names) would let a `cwcc` passed as a
  value be checked where it is called through any name.
- `certify-*`: a certificate is a fact about one variable at one place.
  A type that only a test can produce (a refinement, `(nat s)` as the
  result of `nat?`'s true branch, or a token type a test hands to its
  branch) would make the certify operations ordinary functions of that
  token.
- Meanwhile, every new rule that finds a standard operation by name must
  either only add facts (an alias then loses precision, never gains) or
  join the second-class list; the audit in F15's note is the template.

## 49. `sexp-edit indent`: re-indent as fx26-mode does (the user's, 2026-10-07)

Rewriting the front end's `cond`s as `case` (§46) needed a one-off script
to keep clauses aligned: `cond` becoming `case key` moves every later
clause, and a shortened test moves what is aligned after it. An `indent`
command in `sexp-edit` (by definition name, or a line range) would do it
generally: Emacs's `lisp-indent-specform` rules with fx26-mode's table
(`fx26-indent-specs`: a count of distinguished arguments, `defun`, the
`define-rec` and `tagcase` members as definitions; otherwise the
arguments lined up), so that what the tool writes is what TAB in Emacs
would leave. One table for both, generated from one place, keeps them
from drifting; a test that re-indents every front-end file and finds
nothing to change keeps the files to it. It never rewraps a line: a line
past 100 columns after re-indenting is reported, for extraction.

## 50. Sets for FX-26 code, imperative and persistent (the user's, 2026-10-07)

The front end keeps sets as lists and searches them (`k-has-id?` over a
walk's `seen`, `k-kseen-has?`, `k-sc-has?`, `k-named-has?`): §43's survey
and the 2026-10-07 profile found them quadratic and hot, and their fixes
each built a set on `table.fx` by hand (`k-seen`, the knot search's table
by type, the size-change calls by members). A library, beside `table.fx`,
with the hash or order passed as tables' are (dictionary passing):
- **Imperative**: `(set K R)`, `set-add!`, `set-has?`, `set-add-new!`
  (has it, and if not adds it: every walk's "seen"), `set-count`, a fold.
  Small sets cost as much as a table: start as a short list and become a
  table past a size, since most walks meet a handful of types.
- **Persistent**: Clojure's hash array mapped trie for unordered sets, and
  an ordered one (a balanced tree, or the sorted lists the checker now
  merges, `k-merge`) where order matters: effects and regions kept sorted
  (`k-atom-cmp`) so that equal sets compare equal. Shared structure, `acyclic`
  so it can be frozen into a place.
- Then: the hand-made ones above replaced, and §43's remaining searches
  (`c-find`, `r-where`, `c-member?`) looked at again.
- Later (the user's, not yet): reader syntax for table and set literals,
  made once as constant data, as §51's quoted lists would be.

## 51. Quoted list literals, with their shape (the user's, 2026-10-07)

FX-26 reads `'x` as a symbol and nothing more: `'((a b) c d)` is not an
expression. Read it as constant data, made once (as §44's constant lists
are), and typed by its shape: `(listof … acyclic)` for now, whatever the
nesting (a `datum`, or nested `listof`s where the elements agree). Later,
infer the precise category of the lattice (`docs/research/shapes.md`):
- **tree** (acyclic, no sharing), **flat** (no pointers into the heap),
  **atomic** (no parts: integers, characters, symbols, bignums), and
  **flatomic**, the user's name for both flat and atomic (fixnums,
  characters, booleans). Bignums and symbols are atomic but not flat: they
  point into the heap. This refines the `atomic` kind planned with Q7's
  unions (§46): `flatomic ⊂ atomic`, `flatomic ⊂ flat`.
- Both parsers, both checkers; the compilers make the datum once, as a
  frozen constant, and fold `car`/`cdr` through it as §44 does.
- **Progress (2026-10-08).** `datum` is no longer opaque: a union, `(union
  int f64 char bool string symbol nil (pairof datum datum acyclic) vector
  bytevector)` (`check::DATUM`), in both checkers' standard environment,
  with `vector` and `bytevector` new opaque shapes and `f64?`, `vector?`,
  `bytevector?` new tests; `car`/`cdr` of a union's pair member count as
  parts for termination. So a quoted list's type can be `datum` with no
  new type. A cyclic counterpart (datum labels) would be the same union at
  `const`. The `datum-` constructors, predicates and accessors are
  retired (2026-10-08): `car`/`cdr` of a union with a pair member are
  checked as of a pair that may be `nil`; the identity casts
  (`datum-int-value` and kin, unchecked at run time) became tests or
  `typecase`s. Natively: `deriv` 2.69 → 0.92 s, `dderiv` 3.38 → 1.65,
  `earley` 3.77 → 3.34, `peval` 7.18 → 6.77, answers the same; `parsing`
  8.1 → 8.3 (same allocation and collections: to look into).
- **Progress (2026-10-08).** `quote` of any datum and `quasiquote`, with
  `unquote` and `unquote-splicing` and R7RS depth, in both parsers
  (`docs/fx26.md`, "Datums"). Quoted data are interned, a weak
  hash-consing table in the heap (the user's; its entries weak pairs since
  2026-10-08, `docs/research/weak-references.md`): made once at compile time
  where all literals, one object for equal quotes and inlined copies, a
  quasiquote's constant parts too, `eq?` alike on every machine and the
  FX-26 evaluator (a table of its own, `ev-intern`). Register code folds
  `car` and `cdr` of a quote made at compile time, as of a constant list.
  Left: a splice before a dotted tail; a quoted
  bytevector; and the lattice's categories, above.

## 52. Deep recursion in native code: what is left (the user's, 2026-10-07)

Larceny's stack cache, stages 1 and 2, is done (`DONE.md` §52;
`docs/research/deep-recursion.md`): native code recurses as deep as its
heap allows (up to `FIXPT_NATIVE_STACK_MAX`, 2^28 words by default), its
stack in the nursery, flushed in place at every collection and overflow.
Left:

- **Deep recursion and the return stack predictor** (2026-10-11,
  `docs/performance.md`, "Native returns by `br`, tried and undone"):
  past a few dozen frames every native `ret` is mispredicted (`closures`
  21.4 ms, against 9.2 returning by `br x30`); but `br` costs shallow
  calls (`fib`, `peek` about 10 %). To try: `br` only where a recursion
  is deep, e.g. a second entry for calls made deeper than the predictor
  holds (a depth counter in the frame), or returning by `br` from frames
  that a stack-cache flush or a counter marks deep.
- **A capture copies its frames** (sampled 2026-10-11): `captures` is
  slower natively than as register code in the cellular convention (9.4
  against 7.5 ms). A third of its native time is `Heap::vector_with`,
  `chunks_of` copying the 20 frames each capture takes into a heap
  vector (about 1.3 ns a word, so the copying itself is not slow; that
  it happens each round is). Ideas, for later: copy lazily (the frames
  stay on the stack until a resumption or a collection needs them), or a
  capture that its handler resumes at once (as here) not copying at all.

- **What the stack costs the collector, measured (2026-10-07).** Unlike
  Larceny, which flushes the stack at every collection, minor or major
  (`src/Rts/Sys/nursery.c:211-216`), so its collector never walks one,
  fixpt's collections take the native frames as roots, each by its stack
  map; and an overflow's chunks go to the nursery, to be copied again when
  promoted (the user's two questions). `(dive D 200000)`: a recursion `D`
  deep that allocates nothing, then 200 000 lists of 100 made and dropped
  at its bottom, about 38 minor collections (`direct.rs`, a scratch test,
  not kept; default cache, 2^25 words):

  | depth `D` | total ms | minor ms each | M words flushed, then copied by minors |
  | --------: | -------: | ------------: | -------------------------------------: |
  |        10 |       41 |          0.03 |                                      0 |
  |   100 000 |      100 |          0.13 |                                      0 |
  | 1 000 000 |      732 |          1.39 |                                      0 |
  | 3 000 000 |    2 118 |          4.31 |                                      0 |
  | 4 500 000 |      458 |          2.01 |                             33.6, 33.6 |
  | 8 000 000 |    2 935 |          7.59 |                             33.6, 33.6 |

  - The collector's scan of the frames: about 1.4 ns a frame a minor
    collection (Cheng, Harper and Lee's problem).
  - Gathering them, before it: about 17 ns a frame a collection, most of
    the total (at 1M deep, ~650 of 732 ms). `native_frames` builds a
    `Vec` of runs per frame (`traced`) and a slice per run, every
    collection: `malloc` and `free` lead the profile, `collect_minor`
    well behind. A quick win whatever the design: hand the collector the
    runs without a `Vec` per frame.
  - Flushing beats scanning even copied twice: 4.5M deep (one overflow,
    33.6M words flushed, then all of it copied by one minor collection)
    took 458 ms; 3M deep, all in the cache, 2 118.
  - So the copying cache paid both costs Larceny's design avoids: frames
    in the cache scanned at every collection, frames past it copied
    twice. Larceny pays instead an underflow per frame returned to after
    each collection. Adopted (the user's, 2026-10-07): stage 1, the stack
    flushed at every collection, and stage 2, in place in the nursery, are
    done (`DONE.md` §52: 1M deep 732 → 88 → 65 ms); stage 3 is below.
- **Stage 3, underflow in line: not worth it yet (measured 2026-10-07).**
  Larceny's `memory.s` gained 15-50% on deep recursion by doing its
  underflow in assembly, but it switched context for every frame; fixpt's
  call-out restores up to 256 words each time. `,native down 150000000`
  (3.75 s), by samples: the minor collections promoting the chunks about
  33%, `memmove` (mostly theirs) 20%, the native code 17%, `restore`'s
  copying 11%, `flush_in_place` 8%, the frames' list collected into a
  `Vec` (`frames_from(…).collect()`, per overflow) 7%, the call-out
  machinery 1%. The copying is the cost, not the call-out; the `Vec` is
  the cheap win. Measure the window (Hieb, Dybvig and Bruggeman:
  "determined only by experimentation") against one frame, as Clinger,
  Hartheimer and Ost recommend, if underflows ever show.
- **A nested run's room**: a native call from cellular code a native run
  called (`call_native`) runs below the outer run's frames; its overflow
  flushes only its own, so an outer run that filled the stack leaves it
  little. Flush the outer run's too, or give the nested run a fresh area.
- **Control frames past the limit**: a prompt's or a mark's frame checks
  only against the limit less 32 KB (the next procedure's frame flushes
  it): about 680 control frames with no procedure frame between would
  overflow the stack.
- **Return addresses as addresses, for images** (the user's question,
  2026-10-07): a chunk keeps a frame's return address, and a native
  continuation where it resumes (`Pos.pc`), as fixnums of addresses. The
  code area does not move, so they stay right while the process runs; a
  heap image that carries native code would need them as offsets.
  - Today nothing is unsafe: an image refuses any heap with native code
    in it (`Heap::image_parts` asserts the code area empty), a native
    continuation's included, by a panic. Making that an error saying why
    is a small change, wanted sooner or not (the user's to say).
  - Larceny converts at every flush and every restore
    (`src/Rts/Sys/stack.c:159`, `retaddr - (codeaddr + 4)`; and
    `stk_restore_frame`, `stack.c:236-249`, `(codeaddr + 4) + retoffs`,
    from the procedure in the frame's `REG0` slot; a slot of 0 keeps the
    address raw, for code that never moves). Its code vectors are
    bytevectors in a moving heap, so it must: a raw address would go stale
    at the next collection.
  - fixpt's code does not move, so only an image needs offsets. The plan
    (the user's choice): convert when the image is made, walking every
    chunk and native continuation, and back when it is loaded; nothing on
    the flush and restore paths. Each procedure frame keeps its code
    bloblet in a slot, the base for its offset. To decide then: the frames
    with none (a 16-byte stub's, whose return is into its caller's code; a
    prompt's landing, into its owner's; the run's outermost, into the
    machine's trampoline, which is not the heap's), as Larceny's `REG0 = 0`
    frames are.
  - Part of the same change as images carrying the code area at all
    (`docs/object-model.md`, "A collected code area").
- **"Never collects"**: the overflow allocates (never collecting; the next
  call-out that may collects); an inference of procedures that never
  collect (discussed with `never_collects`) must count a frame-making entry
  as allocating.


## 54. Propositions in procedure types (the user's, 2026-10-07)

What a test's result says of its arguments is not an effect (what a call
does) but part of its type: Typed Racket's latent propositions (a
function type `τ → σ ; ψ+ | ψ− ; o`, propositions where the result is true
and where false, about an object such as parameter 1; Tobin-Hochstadt
and Felleisen, ICFP 2010), TypeScript's `x is T`, Python's `TypeIs`; in
refinement terms a refined `bool` that depends on an argument.

FX-26 has several, each hard-coded in both checkers: `null?` (and Q7's
shape predicates, `pair?`, `int?`, …) narrowing a variable; `<`, `=` and
`null?` of a `nlist` giving size facts; `length-is?` and `acyclic?`
certifying. One mechanism would take their place, the built-ins then
ordinary standard types, and let a user's `item-null?` narrow too
(`docs/research/logical-types.md`, question 5).
- A form in `subr`'s result, `(bool (then P …) (else Q …))`, `P` and `Q`
  conjunctions of facts about parameters: a shape (`(shape 0 pair)`, cheap,
  since union members' shapes are disjoint), a size relation (the linear
  facts the checkers solve already), a certification.
- A call on variables gives the facts for its branches; `not`, `and`, `or`
  combine them as now (conjunctions only).
- Checking a `lambda` against such a type: its body's own propositions
  must imply the declared ones (what makes a user's predicate sound).
- Subtyping: proving more fits asking less, covariantly, as a result does.
- After Q7's stage 2, whose built-in predicates are the first instance.
- Types on paths (the user's, 2026-10-07): what a proposition is about is
  an object, as Typed Racket's are, a path from a variable — `(car x)`,
  `(cdr (cdr x))`, `(extract p 1)` — not only a variable, so `(if (int?
  (car x)) (+ (car x) 1) …)` narrows. Sound only where nothing between
  the test and the use can change what the path reaches: through frozen
  pairs, products, sums and immutable bindings, never a mutable pair, a
  `ref` or an array (whose writes would have to forget what is known, as
  `set!` would). A proposition in a procedure's type names its object by
  parameter and path (`(shape (car 0) int)`).
  Done (2026-10-08), by the effects rather than immutability alone (the
  user's): a test's fact of a path from a variable (`car`, `cdr`,
  `extract`) lasts, in the order of evaluation, until an effect writes a
  region the path reads through, or one that may be it, or transfers
  control; not in closures' bodies; through frozen data and products for
  the branch. Sound under the concurrency rule written into
  `docs/fx26.md`: only tasks whose effects do not interfere run
  interleaved, and every suspension is a control effect. Not yet:
  propositions in a procedure's type about its parameters' paths, `(shape
  (car 0) int)`, which wait on checking a `lambda` against such a type.

The user's word (2026-10-07): once stage 2 works, reframe its narrowing as
explicit latent propositions in the predicates' standard types, a coherent
type-signature model for the analysis; checking a `lambda` against such a
type can wait.

Begun (2026-10-07), the shapes: a procedure's result may be `(bool (then P
…) (else Q …))` (the user's dislike of `tests`; `proves` is the lemmas'),
each proposition `(shape i S)` or `(not (shape i S))`; the shape
predicates' standard types say what they prove, and both checkers narrow
from the callee's type, not a table of names; a call's own type is
`bool`. Then (2026-10-08) the size facts and certifications too: `(<
a b)`, `(<= a b)`, `(= a b)`, `(not (= a b))` of terms (an argument as a
natural, `(length i)`, `(lit k)`), and `(acyclic i)`, `(nat i)`, `(length
i j)`; `<`, `=`, `null?`, `acyclic?`, `nat?`, `length-is?` say theirs in
their types, and both checkers read every test's facts from its callee's
type, none from its name (`sizes/latent-alias.fx`: aliases at their types
do as they do). Left: checking a `lambda` against such a type (until then
refused, its body a `bool`). Paths done too (2026-10-08, below).
Checking a `lambda` against such a type waits on a concrete motivation, a
program that needs its own predicate to narrow (the user's, 2026-10-08).
Since 2026-10-23 the form is an `ensures` (§116); the rule against a
`lambda` claiming it covers an `ensures`'s `(implies r …)` conjuncts too.

## 58. `sum` cannot be a keyword (the user's, 2026-10-08)

`(sum tag expression)`, the injection into an anonymous sum, takes the
name `sum` from every program: writing the `datum` union's test program, a
`(define* sum …)` was read as a malformed injection (`(sum tag
expression)`), in both parsers (`parse.rs`, `parser-exps.fx`). A program's
own definition should win, as a local binding does for an ordinary name.
Likely through modules (§34, §37): the core forms as a module's names,
imported by default and shadowed or qualified (`(with #%fx sum)`, as
standard references already are, §46). The same holds for the other
forms written as names a program would want (`product`, `extract`,
`new`, `get`, `set`, …): a survey of which are keywords, which are
standard bindings, and which could move from the first to the second.

Folded into §341 (2026-12-08), which plans it whole.

## 59. Weak tables: ephemerons, and an eqtable that holds keys weakly (the user's, 2026-10-08)

Weak pairs are in both collectors (`docs/research/weak-references.md` §3),
and the intern table is made of them. A table keyed by identity whose keys
are held weakly needs more: its value may refer to its key (a property
table, a memo table of a pure function, such as the derived equality and
hash of `polytypic.md`), and with weak pairs that value keeps its own key,
and so its entry, alive. That is what ephemerons are for (Hayes, OOPSLA
1997):
- An `ephemeron` kind beside `weak-pair`: key and value traced only once
  the key is reached otherwise, by a fixpoint in both collectors (a queue
  of ephemerons met, rescanned until only unreached keys remain; Chez's
  collector keeps them pending per segment instead), then both cleared.
- A weak-key `eqtable` (`fixpt_runtime::eqtable`) of ephemeron entries,
  pruned at its rehash after a collection as the intern table is.
- Its type and effect: invisible as long as a program cannot tell an entry
  went (a cache of a pure function); a lookup that can tell is an
  observation of the collector, and carries an effect.
- Then, if wanted: guardians (or argument-only cleanups, as Go's
  `AddCleanup`) for what no region owns, the poll an effect; and regions
  that own resources (custodians) with the async work (`async.md` §5).
- **An editor needs it** (2026-10-18): a buffer's marks move with its
  changes, so the buffer must reach them; one held only by the buffer
  should die, or every mark a command makes and drops lives as long as
  its buffer (the prototype keeps a list of them, and leaks so).

## 60. Type-family applications kept, unfolded on demand (the user's, 2026-10-08)

A family (`(define-type (stack (t type)) …)`, a `define-datatype` with
parameters) is expanded by substitution where it is used ("Type
abbreviations with parameters", `docs/fx26.md`), so a message shows
`(stack int)` written out, and a datatype of one shows its expansion at
every use; closed types keep their names (`closed_named`, 2026-10-08), an
instance of a family cannot. The user's suggestion: do not beta-reduce the
application and force the substitution; keep `(stack int)` as an
application with its arguments (an environment for the body's
parameters), and unfold it only where an operation needs its structure.
Then substitution maps over the arguments and shares the rest, and the
printer shows the application as written, families that are not regular
(a recursive use at other arguments) included, since nothing needs to
unfold them whole.
- Precedent: OCaml keeps an abbreviation as `Tconstr` and expands it
  lazily (`Ctype.expand_head`), with a cache of expansions; FX-26 itself
  keeps generative types as `Ty::Named` and description functions as
  `Ty::App`.
- Each structural operation (subtyping, unification, shape, narrowing,
  `closed_data`) unfolds one level on demand, under the trails it has; an
  application against the same family's application compares arguments
  first (by variance), and unfolds only if that does not decide.
- Both checkers; the printing then needs no matching of a type against the
  families. Ties to the non-regular work (`docs/research/nonregular-*.md`).

## 63. Fixed-width values as sizes (2026-10-08)

`i64` and `u64` are below `int`, with literals (`DONE.md` §63). Left:
fixed-width values could also count as sizes (`nat` terms), since each is
an integer the checker knows the range of.

## 65. Named parameters in `subr` types (the user's, 2026-10-08)

`(subr pure ((x val)) (bool (then (shape x int))))`: a `subr` type may name
its parameters, and a latent proposition refers to them by name, as a GADT
guard refers to a type variable (`docs/research/gadts.md`, "GADTs and latent
propositions"). Numbered references stay for unnamed parameters. Both
checkers, both printers (a named type prints its names), and the standard
predicates' types rewritten to use names. Names are not part of the type's
identity: `(subr pure ((x int)) int)` and `(subr pure (int) int)` are the
same type.

## 68. The front end as modules: what is left (the user's, 2026-10-08)

The conversion is done (`DONE.md` §68). Left from it:

- Profiled (2026-10-09), against 452274e^ (before phase 2), back to
  back: the front end's text grew 34% (29,878 lines to 40,019; 3,946
  more definitions, nearly all imports). Three costs had grown far
  faster, each a walk along something phase 2 made long, and each fixed:
  the Rust checker's masking walked the regions of every free variable's
  type, signatures included, at each node (now kept by type, `69d9fc2`:
  1300 ms to 540, from 677 before phase 2); the FX checker looked for
  each type among the closed named ones in a list (now a table,
  `c9485fa`: 5.36 G cells to 4.51 G, from 4.43 G); and the FX compiler
  looked for each expression among every module reshaped (now indexed by
  start, `7989f6f`: 5.37 G cells to 1.04 G, from 0.80 G; 646 ms to 301,
  from 252). Left: every phase but one now grows no faster than its
  input (`fx check` +23%, `fx words` +19%, `fx arm64` +21%, `fx read`
  +27%); `fx parse` (11.3 ms before phase 2, 23.6 after): its search for
  each load's file among all 850 is gone (`2980a06`), and each loaded
  file is read at its base rather than its syntax moved there afterwards
  (`77d7ec5`): 13.9 ms, 27.6 M cells (26.0 M before phase 2). In the FX
  compiler, `c-find` (90 M cells to 181 M) and `c-member?` (38 M to 116
  M) walk lists of names that the imports lengthen; in the FX checker,
  `k-has-name?` (160 M to 317 M). §69 and §70 shorten the imports; these
  may be worth tables then. `probe_profile_check` names each word by its
  loaded file's number now (`lambda/k-…@1009:…`), so its count of the
  checker's own cells says 0: to fix.
- Effects written naming globals that are now a module's imports,
  `(read (globals exp-end exp-start))` and the like (`regcode.fx`,
  `compile-programs.fx`): checked, as they say more than is done, but
  naming what is no longer a global.
- The size debts phase 2 raised by imports alone: `check-rules.fx` 1358
  lines (from 998 before it was made by the conductor), `regcode-core.fx`
  1419 (from 1125); each split moved into `check-rules.fx` raised it two
  lines more. After §69 and §70 shrink the import blocks, set each entry
  to its new size, or split the file if it is still over 1000
  (`crates/fixpt-tidy/fx-size-debt.txt`).
- A constructor imported from a types file, `(with X-types ctor)`, is not
  known code to either checker, so a call of it may `spin` where its own
  module's call would not (found in the pilot, 2026-10-08). Phase 2 put
  such imports in nearly every file, so more of the front end's effects
  say `spin` than need to, which hides from the compilers what the types
  prove. Wanted: an import of a known procedure or constructor from a
  module as written is known, in both checkers, agreeing; then count the
  front end's `spin`s before and after.

## 69. Combining modules: what is left (the user's, 2026-10-09; nothing to do: a hidden abstract type in an exported one stays refused, 2026-11-13)

`(extend e0 e1)`, `(include m)` and `(hide item …)` are done (`DONE.md`
§69), all made one way: a module of hidden items its values are taken
from by path (a reshape, as a module given where fewer values are wanted
is). Left:

- A hidden abstract type in an exported one: refused (the user's,
  2026-10-09; kept so 2026-11-13, the user's: shown, a generative type is
  abstract outside all the same, and hidden it would be a type no client
  could write, FX-26's definitions declaring their types). The refusal
  says both ways out: show `t`, or hide `v` as well. The existential
  reading, and the view that generativity is a constructor's property and
  existentialness a name's: `docs/research/generative-types.md` §6. Likewise an `extend` whose `e1` replaces an
  abstract type of `e0`'s own that a value kept still mentions (`DONE.md`
  §69, `modules/extend-abstract-replaced.fx`).
- Done (2026-10-11): an `include`'s types in scope inside the module;
  they were already, by `with` shadowing (§69's `with` work), but an
  item was not checked against the type it declares (its `(with
  %include e)` synthesized), so `cons` there made its pair at a fresh
  region; now a `with` checked against a type checks its body (`DONE.md`
  §69).
- Done (2026-10-11): the pass these were wanted for (`DONE.md` §69):
  5,684 import lines in the front end's files down to 637, by `(hide
  (include m) …)` of the modules each file is given and the types files
  it loads. What stays: a module whose value the file's signature gives
  on (an include would give it twice), a types module whose type family
  the file uses (an included family is not yet applied in a declared
  type: to do), and re-exported types' lines.
- The cost, measured on a quiet machine (2026-10-11, the commits before
  and after the pass built side by side, alternated four times). Running
  the compiler (peval's `fx` phases): about 3 % slower, `fx check` and
  `fx words`; an item's lambda's body is `(with %include …)`, so each
  call loads the included names it uses from the bucket, where an import
  bound them once. Done (2026-10-16, `DONE.md` §69): the names bound once,
  at the module, as the import lines did. Checking the front end itself,
  much more: `check` 575 → 762 ms,
  `fx check` 1295 → 2127, 223.6 → 273.9 M words. Mostly the bucket made
  quadratically, each name looked for in a list of those so far, in both
  checkers; fixed (`DONE.md` §69): `check` 555, `fx check` 1475, 228.7 M
  words; and since the front end's integer arithmetic went in line
  (`docs/performance.md`), 1233, below before. Was left: `fx check`
  still about 14 % over; not `k-with-used`'s scan
  of the bucket for each item (a memo of it changed nothing). Profiled
  with `FIXPT_SYMBOLS` and `fixpt-symbolize`, before the pass and after
  the fixes: no one place; the difference spread over collections (+56
  samples of 7,302), copying, the assembler over more code (+25) and
  `k-has-name?` (+8).
- Done (2026-10-11): an included type family applied in a declared
  type (`DONE.md` §69). Left: the front end's files that kept
  table-types's import lines for it could now include it.

If `extend` is ever n-ary, `(extend m1 m2 m3)` should be a left fold (the
later wins), not "all at once", which would blur it and `include` together:
`extend` is ordered, binary and nested, the later and deeper winning;
`include`s are unordered, side by side, as a module's own definitions are.

## 70. Short names for the modules a file binds, after §68 phase 2 (the user's, 2026-10-09)

Once every file is made by the conductor, a pass that alpha-renames the
modules each file binds locally to succinct abbreviations: the types
files its `let*` loads (`check-types-types`) and the modules its
`lambda` is given (`check-subtype`, typed `check-subtype-sig`), wherever
they are named in the file (`(select check-types-types k-map)`,
`(with check-subtype k-subtype)`). Today each is its file's full name,
which makes the import blocks long and wide. Mechanical, a commit for the
pass; the conductor's own names are untouched (they are its bindings, not
the file's). To decide with it: one abbreviation per module for every
file (so `ct` means the same everywhere), and how it sits with §69,
which may remove many of these names outright, so perhaps after §69.
The tools that know which name comes from which file and module are in
`scripts/conductor/` (`deps.py`, `registry2.py`; see its README).

## 74. A list one element short, said of its length (the user's, 2026-10-10)

`(the (nlist int 4) (cons 1 (cons 2 (cons 3 nil))))` is told, at the
`nil`, `a (nlist int 1) is expected here, and this is a (listof int
acyclic)`: the size wanted is pushed through each `cons`, and `nil`, read
as a list, is shown as one. Wanted (the user's): an error about `nil`'s
reading as `(nlist T 0)`, the list being one element short; better still,
said at the `the` of the list's length, 3 where 4 are wanted. The user's
thought: `nil` as `(listof T acyclic) & (nlist T 0)`; the singleton type
`nil` (`check.rs:2874`) is already below both, so what is wanted is the
message choosing the `nlist` reading. One too long is told likewise, at a
`cons` against `(nlist int 0)`. For later.

## 75. `string->int` and `string->number` (the user's, 2026-10-10)

There is `int->string` and `f64->string`, and no way back: a program
reading a number from text parses its digits by hand (`k-digits`, in
`check-print-parts.fx`, which reads the variable numbers out of a
message's marks, did, 2026-10-10). Wanted: `string->int` (an `int`, a
bignum past 60 bits, as `int` is) and `string->number` as Scheme's, with
Scheme's answer to text that is no number (`#f`: here a union, `(union
int false)`, or a `sumof`). What `number` is depends on §76; until then
`string->int`, and `string->f64` beside it, are what can be typed. A
candidate for §22's library written in FX-26, no Rust at all (the
user's): digits to an `int` is a loop over `string-ref` and `*`/`+`.
- **An editor needs `string->int`** (2026-10-18): `goto-line`'s line, a
  prefix argument typed in the minibuffer, a number in a user's setting.

## 76. Scheme's numeric tower, perhaps by module functors (the user's, 2026-10-10)

FX-26's numbers are `int` (a bignum past 61 bits), the fixed widths
(`u32`, `i64` …, each with its own operations, `u32+`), and `f64`; there
is no `number`, and no rationals or complex numbers. Look into adapting
Scheme's tower (R7RS §6.2: integer ⊂ rational ⊂ real ⊂ complex, exact and
inexact), and how it fits a language whose operations are named per type:
a `number` type that is a union and operations that dispatch on it; or a
signature of arithmetic (`(moduleof (abs n type) (val + …) …)`) with one
module per kind of number, and functors over it building the next (the
rationals from any integers, the complex from any reals), generic code
taking the module, as dictionaries are passed today rather than code
copied per type. Rationals and the tower are candidates for §22's library
written in FX-26, no Rust at all (the user's). Open: what `(+ 1 1/2)`
means without a union; literals `1/2` in the reader; native speed of the
`int` path once a tower is there (it must not pay for the rest).

## 77. Suffix refs: what is left (the user's, 2026-10-10)

The runtime is done (`DONE.md` §77): tag `010`, made, projected, read and
written through the runtime's `%suffix-ref…` primitives, followed by
every collection, the verifier, images and graph copies. Left:

**The language side, after the runtime** (the user's, 2026-10-10). Suffix
refs are what FX-26's flat data will be reached by:
- **`flat` is a kind of its own**, not a subkind of `type`. Its members
  today are the six scalars `flatlayout` has (`f64`, `f32`, `i32`, `u32`,
  `i64`, `u64`); to come, `productof`, `sumof` and `arrayof` as flat
  constructors, of kind `flat → flat`, at least conceptually.
- **A flat instance is not a value.** A composite need not fit a word, so
  no `t : type` can be instantiated with one, and it is not atomic: it is
  reached at most indirectly, through `(ref F R)`, `F : flat`, which is
  first class and is a suffix ref. Projection (a field of a flat product,
  an element of a flat array) is a suffix ref at a further offset.
- **Only word-sized scalars come out as values**: reading `(ref f64 R)`
  gives an `f64`, as FX-26 has it today; that is the only place a flat
  thing becomes a value one can manipulate (the user's reading (a): a
  stored flat element is not a value; `f64` results stay first class).
- Open: how `get`/`set` know a scalar's width (the owner's layout, as a
  flat array keeps it in field 2, or the type, statically); layout of
  flat sums (a tag word, alignment); `new` of a flat ref (a one-element
  flat array, a ref at offset 0).

**Done so far** (`DONE.md` §77): the kind `flat` (the scalars), the type
`(blobref B F)`, and its operations (`blobref-at`, `blobref+`,
`blobref-owner`, `blobref-offset`, `blobref-get`, `blobref-set!`), flat
products and arrays (`extract`, `blobref-index`), flat sums
(`blobref-variant!`, `tagcase` on a blobref); in native code, a numeric
key's tag, a blobref's step by a constant, `blobref-index`,
`blobref-set!`, `blobref-variant!` (`prim3imm`) and an `f64` read raw,
in line, and a flat `tagcase` in a leaf; an index key's tag and variant
too, and `blobref-at` at a literal offset (2026-10-11). Next: each step
of a blobref takes its owner apart again (`suffix_owner`, about 20
instructions, two loads that depend on each other: the trailer, then the
header for the suffix's length), which a loop could do once. Proposed
(2026-10-11, for the user: it changes when an error comes), from what the
types already say: let `(blobref O F)` promise that all of `F` lies in
the suffix, checked where a ref is made, by the layout's size, which the
checker knows there (`blobref-at`, `blobref+`; `extract`, `blobref-index`
and a variant keep it by construction). Then no step or read needs the
length: a read is the owner's word, the offset and a load (about five
instructions), a step by a constant one `add`, and `blobref-index`
compares with its constant `n` only. The change: `(blobref-at b 10)` of
an `i32` in a 12-byte suffix would fail where it is made, not where it
is read; a wider index into
the owner's fields than a byte (`(key symbol u16)` was proposed); and
flat arrays of a length not literal, decided below. The rule
(the user's): no operation copies more than a word unless its name says
so.

**Flat arrays of a length not literal** (decided with the user,
2026-10-12): built (`DONE.md` §77), an array that runs to the end of the
suffix, its length named where its blobref is bound, `blobref-length`,
and an index shown in bounds recorded; a new blobref's flat checked whole
in the suffix where it is made, so that its type's length holds;
`blobref-length` in line natively. Measured (2026-10-12, a loop summing a
million `i64`s, ns an element): 9.4 with `blobref-length` a call-out, 3.2
in line; a read with no owner found 2.8; and a proved index with no check
at all 2.7. So leaving out checks the proof makes needless gains 15% at
most here, and the index's part nothing measurable: not done, as memory
safety would then rest on the checker. What remains of the loop's cost
is the length found again each time round (its owner, a division), and
an `f64` total's box (about 7 ns, `fixpt bench`'s concern). Heap
arrays' bounds are shown as flat ones' are (`narrayof`, `DONE.md` §77),
34 of the ports' 732 indexes; more would need indexes counted as `nat`s,
facts of a count down (`(>= i 0)` before `(- i 1)`), or arrays of arrays'
lengths, each waiting on a need. A non-last array of a length a `(nat n)`
in scope gives (offsets after it computed from `n`), waiting on a need.

**Flat sums: their key** (the user's, 2026-10-10; the goal: a "flat
world" with Rust's model of values, for apples-to-apples benchmarks).
FX-26's labels are names (a positive integer only a spelling, interned
as a name; a sum value holds a symbol), and a sum has no key type. A flat
sum says its key, which decides the encoding:
- **None given, the default: the tag is an index into the owner's
  fields**, which hold the labels as symbols (`u8` wide; wider not yet):
  so a flat sum's tags mean what a value sum's do, and sum types
  interoperate (the user's choice, for that). A read loads the byte, then
  the field; a `tagcase` with no arm for what it finds fails at run time.
  Done so: no static table; `(blobref-variant! r 'b)` finds the first
  field holding `b`, a write failing where none does; the program puts
  the labels in fields itself (`(make-bloblet n 'a 'b)`).
  Sound whatever the bytes say: flat scalars have no invalid bits, so a
  wrong tag only reads bytes as another variant (the payload area sized
  for the largest). Nothing keeps the labels unique or stable (the
  user's, 2026-10-10: "we'll see how it goes"): a label in two fields
  reads back the same through either index, the lowest one written; a
  label field overwritten turns every value tagged with it into the new
  label's variant. Declared tables (singleton symbol types, which FX-26
  lacks: its unions are of shapes, and every symbol has one) would make
  both static: distinct labels a condition of the type, and a field of
  type `'a` holding only `'a`.
- **A key, `(sumof u8 …)`, `u16`, `u32`: numeric labels, stored as they
  are** (0 allowed, everywhere now), compared against constants: Rust's
  model; and sum types sharing codes agree on them with no indirection.
  `u8`/`u16` only as key widths, no value types. Done; written as a bare
  first item, not `(key u8)`, which a variant named `key` could be.
- Reading through a flat sum (done): a `tagcase` on a blobref to one binds
  each arm to a blobref to its payload (no copy); `else` binds the blobref
  as it is, and may later be refined to the tags left, the run-time check
  keeping it sound under aliasing. The payload at the widest variant's
  alignment, the size padded to it.

**Field indices in flat data** (the user's, 2026-10-10: to be leveraged).
A suffix ref has one owning bloblet, recoverable from it, so a flat
component can be a small index (a byte) naming one of the owner's fields:
pointers held in tagged fields, named from flat data, with the suffix
still holding none (the collector traces fields only, a store goes
through the field and its barrier, and the flat data stays
position-independent when the owner moves). Open:
- the connection need not be in `F` (the user's, 2026-10-10): the index
  is a plain byte, and code makes the connection explicitly, through a
  primitive from a blobref to its owning bloblet (the runtime's
  `%suffix-ref-owner`). Open is that primitive's result type: (a) the
  blobref's type carries the owner's, `(blobref O F R)`, so field accesses
  are checked statically; (b) a bloblet of no known fields, checked at run
  time or cast; (c) none: code that needs the fields keeps the typed
  bloblet it made the refs from;
- an index's width: a byte (255 fields), or by the layout;
- who establishes and keeps "field k holds a T", and aliasing (two bytes
  naming one field);
- a frozen suffix with fields not frozen: layout fixed, pointers mutable,
  which the flags already allow.

**Bloblet types by width: an interface for a family** (the user's,
2026-10-10). If a blobref's type carries its owner's bloblet type, it must
respect subtyping: one type covering a family of bloblets with more fields
and a longer suffix. Today `(bloblet (fields T …) R)` declares each
field's type, the suffix has none (bytes), and subtyping demands the same
number of fields (`check.rs`, mutable fields invariant, frozen covariant).
Width subtyping looks sound by the layout: a program's field `i` is the
object model's `i + 2`, counted *from the suffix* outward, so a bloblet
with more fields (further out, as `bloblet_extend` adds them) keeps every
field's offset, and a longer suffix every byte's. Checked 2026-10-10:
compiled code reaches a field by that offset alone (`cellular.rs`'s
`self.field(code, i + 2)`, `lower.rs`'s `%bloblet-ref b (i+2)`), and the
rest (freezing, bytes, length) through runtime primitives that read the
header; nothing uses a static field count. So:
- `(bloblet (fields T₀ … Tₙ Tₙ₊₁ …) R) ≤ (bloblet (fields T₀ … Tₙ) R)`,
  each shared field as today (invariant, or covariant if frozen). Every
  bloblet type then reads "at least these fields": the interface needs no
  form of its own, unless something comes to need an exact count (an
  inline header read by a static F), which could be marked then.
- With a suffix layout in the type, `(bloblet (fields …) F R)`, likewise
  by prefix: `F₁ ≤ F₂` where `F₂`'s layout is a prefix of `F₁`'s.
- Kept: freezing is still a change of type, never a subtype.
- **Exact or a lower bound, both** (the user's, 2026-10-10: fine to tell
  apart a type that declares its exact field list from one that declares
  only a lower bound). Proposed: `(bloblet (fields T …) R)` stays exact,
  today's meaning and what `make-bloblet` gives; `(bloblet (at-least
  (fields T …)) R)` is a lower bound, and `(at-least (frozen T …))` with
  it. Exact ≤ exact when the counts are equal; exact or at-least of m
  fields ≤ at-least of n when m ≥ n; at-least ≤ exact never. Shared
  fields compared as today. What exact buys: field access is by offset
  from the suffix either way, but an exact count puts the header at
  8(F+1) bytes before the suffix, so compiled code could read the length,
  frozen flags and kind in line, without the trailer or a backward scan.
  The suffix's layout likewise: `F` exact, or `(at-least F)`, a prefix.
- **Is the exact form needed?** (the user's question, 2026-10-10.) Not for
  speed: nothing uses a static field count today. But exactness does a
  soundness job now: every bloblet type lists every field, so it mentions
  every region its fields reach, and `letrena`/`letreap`'s escape check
  (`close_region`: the regions a value's type mentions) and masking rely
  on that. A lower bound forgets its hidden fields' regions: a bloblet in
  `@heap` with a hidden `(ref int r)` field, viewed as `(at-least (fields
  int))`, would escape `(letrena r …)` and dangle. (Products have no width
  subtyping either, likely for this.) So a lower bound must say what it
  hides: proposed, it names the regions its hidden fields may reach,
  `(at-least (fields T …) (regions r …))`, and widening is allowed only
  where every forgotten field's regions are among them (a coarser rule,
  "hidden fields reach only regions outliving the bloblet's", needs
  outlives facts FX-26 does not generally have). To check too: whether
  the `data`/`acyclic` shape analyses (`check.rs`) need every field seen.
- **Done** (`DONE.md` §77): width subtyping, by the rule below. Left: a
  message saying which field could not be forgotten and why; the
  suffix's layout in the type, by prefix, once `F` is there.
- **Plan (the user's, 2026-10-10): today's syntax *is* the lower bound**;
  an exact form waits for a need. Checked against `check.rs`'s walks of
  a bloblet's fields: the region-only ones (`regions_walk`, the escape
  check and masking; `storage_regions`; `data_places`; `writes_in`) stay
  sound if forgotten fields reach no other region; but `data_walk` (a
  frozen bloblet is data only if every field is) and `knot_in` (recursion
  tied through the store, for termination) need more, and a lower-bound
  type cannot say whether anything is hidden, so they would have to
  assume the worst of every bloblet, changing existing verdicts. So
  widening checks what it forgets, against one fixed rule that keeps a
  type's hidden fields invisible to every analysis: a field may be
  forgotten only if (1) it reaches no region but the bloblet's own
  (whether `@heap` may be left out: see `storage_regions`), (2) it is data
  where the bloblet is frozen, and (3) it holds no procedure, directly or
  through storage. Every analysis then keeps reading the listed fields
  alone, existing programs keep their verdicts, and the common widenings
  (fields of numbers, flat data, same-region structure) pass. An exact
  form, or a way past the rule (a hidden-region list), when needed.

**`(blobref F R)` or `(ref F R)`?** (the user's, 2026-10-10: open to a
type of its own, since a suffix ref is "a pretty special snowflake".)
Leaning to a type of its own: its parameter is of another kind (`flat`,
not `type`); it has projections a box has not (a field, an element) and
reads only at scalars; writing through it marks no card and stores no
pointer; and `ref`'s rules (variance, `new`, `get`'s type) would each
need a case by kind; and if the owner's type rides along (`(blobref O F
R)`, above), `ref` cannot carry it. To decide with the user.

**Native code.** Compiled code reaches suffix refs only through the
runtime today. Once the language types them: read and write in line, the
owner by `ubfx` (bits 3..37), the offset by `lsr #37`, at heap base +
owner<<3 + offset.

**Not planned:** refs into fields or pairs (a locative would need another
encoding), the direct-address variant with owner hints, segment tables, a
boxed fallback for owners of 128 MiB or more.

## 79. Intersections of procedure types, `overload`; true unions (the user's, 2026-10-11, 2026-11-04)

Designed, not built: `docs/research/logical-types.md` (decision 4 and
§8, "Proposed syntax") proposes `(overload (subr …) …)`, intersections of
`subr` types only, with Davies and Pfenning's restrictions (introduced
only by checking a `lambda` against each arm, no distributivity),
ordered selection at a call, one convention; `PLAN.md` Q7 has it as
"later", its open questions the user's (`logical-types.md` §9).

A use that came up (kayak's `length` report, 2026-10-11): `length` of a
`(listof T acyclic)` now checks by subtyping (`b5ae910`), but of a list at
a region it is refused, `list-length` being the operation for that. One
`length` for both would be
`(overload (poly ((t type) (n size)) (subr pure ((nlist t n)) (nat n)))
(poly ((r region) (t type)) (subr (read r) ((listof t r)) nat)))`: each
call the more precise member it fits, its own effect. Arms that are
polymorphic are a question the note leaves open (its examples are
monomorphic). To settle with the open questions: how a call's choice is
shown in messages, principal types, inference's interaction with the
choice; both checkers must choose alike. The compilers need nothing for
`length`, whose arms are one list walk at run time; arms with different
code would.

**A second use, and the user's direction (2026-11-04).** In encoding Herman
and Wand's λm ("A Theory of Hygienic Macros", ESOP 2008; §182's source)
with structural types, the user made its sorts sub-sums of one another:
`expr`'s variants are among `sexp`'s, under the same tags, as the grammar
`s ::= e | op | (s̄)` reads, so an `expr` is an `sexp` with no injection.
The paper's α-equivalence (§3) is Gabbay and Pitts' swapping, one
definition over every sort: `swap : (sym sym D) → D` for each D of `v`,
`expr`, `op`, `macro`, `pat`, `sexp`. Defined at `sexp` alone, its callers
lose the proof that the sort is kept; as a `poly` over D it is wrong
(parametricity forbids taking a D apart, and a bound D ≤ sexp still gives
no way to build one) unless D's constructors are passed in. What fits is
§79's intersection with one body: `(overload (subr pure (sym sym expr)
expr) … (subr pure (sym sym sexp) sexp))`, the body checked against each
member, its recursive calls seeing the whole intersection. Uniform
representation throughout. Davies and Pfenning's refinement types are
this case. What it adds to the design (proposals, not decisions; the
questions are the user's, `logical-types.md` §9):

- **Dead arms while checking a member.** Checked against the `expr`
  member, the body's `tagcase` arms for `sexp`'s other tags cannot run;
  they are skipped, not refused as "has no tag" (`k-tagcase-arms`) nor
  checked. The only new rule the swap body needs; a node rebuilt from
  swapped parts is then an `expr` as it stands.
- **A call takes every member it fits; its result their meet.** With
  sub-sums several members fit and none need be best: an `expr` fits
  `expr`'s and `sexp`'s; a variable fits `expr`'s, `op`'s and `sexp`'s, of
  which `expr` and `op` are apart. Ordered selection (above) is fragile
  there. ∩-elimination at every member that fits gives the call each of
  their results: their meet, which structural sums and products always
  have (the tags in common, their payloads' meets); swapping in a
  variable gives `expr ⊓ op`, the variables. No choice to show in
  messages. Needs results with meets; `subr` results, to think about.
- **Shape-directed conversion** (`(Z X)^σ · s`, the paper's §3.1) is the
  same intersection over sorts, its arm chosen by the shape σ as well.

The paper the user brought for the theory: Liquori and Stolze, "A
Decidable Subtyping Logic for Intersection and Union Types" (Inria
hal-01488428, 2017): ∩ as one term's several typings (its typed
calculus' ∩I asks both sides' erasures β-equal), ∪ dual, and a decision
procedure for subtyping in BCD's theory Ξ, distributivity and (σ→ρ) ∩
(τ→ρ) ≤ (σ∪τ) → ρ included, which §79's restricted design leaves out.

**The user's direction:** proper intersection *and* union types in FX-26
first, before macros (§182). Part of it: telling a union from a disjoint
union. What FX-26 calls `union` today is the disjoint kind by
construction (`logical-types.md` L1: members of distinct run-time shapes,
so a shape test splits it; §8.4 rules out overlapping members as "hidden
tags; write a sum"); the user thinks it is the disjoint variant and
should be named as one (a name to choose: "partition", "parts"), beside a
true union. To settle: what a true union of overlapping members admits
(only what holds of every member: no test splits it), and how it relates
to sums, whose width subtyping already makes the union of two sub-sums
their join (`(union expr op)` would be the sum of both's tags, refused
today as two sums of one shape); the meet above is an intersection of
non-procedure types, which §8.4 also rules out (refs unsound; products
positional), so which types may meet; and the renaming of today's
`union` in both checkers, the front end and the ports.

Designed (2026-11-04): `logical-types.md` §8.5 (five rules: per-member
introduction; dead arms; one body, one code, as agreeing facts; every
fitting member and the meet of results, defined only where exact and
sound; ∪E at a call's arguments), §8.6 (soundness note), §8.7 (stages U0
to U5), §9.2 (the user's questions 9 to 15).

Settled with the user (2026-11-05, `logical-types.md` §9.2): the formers
are `anyof` (true union), `oneof` (today's `union`, renamed; members
separated by shape or, for sums, by disjoint tags; the same type as
`anyof` of its members) and `allof` (was `overload`); rules 2 to 5 as
proposed, rule 3 strict; no mutable members of an `anyof` yet; U0 to U3
before macros (§182), U4 and U5 after.

U0 done (2026-11-05): `oneof` in both checkers, its sums told apart by
tags and made one; every `(union …)` renamed. Left of it: `union`, read
as `oneof` for now (CLAUDES_CHOICES.md, "U0"), to remove once Heist and
kayak have moved.

U1 done (2026-11-05): `allof` of monomorphic `subr` members, in both
checkers (`logical-types.md`, "U1, as built"). Left of it:
- ~~`spin` judged per member~~ (done 2026-11-05, `logical-types.md`,
  "Termination per member"): `len` with a `pure` member on `acyclic` lists
  and a `spin` one on `@heap` lists checks.
- ~~The verifier of typed cellular code (`typed_cells.rs`)~~ (done
  2026-11-06, `logical-types.md`, "The verifier of typed cellular
  code"): calls, words at each member's signature with that member's
  type notes and operations, closures, unreachable ways, `car` of an
  `anyof` of pairs. No `allof` or `anyof` word is a known gap.
- ~~A call's arguments must each have a type of their own and be below a
  member's parameters as they are~~ (done 2026-11-05, `logical-types.md`,
  "Arguments at an `allof` call"): a `lambda` without parameter types, a
  conversion and a reshape are taken; an integer literal beyond `int`'s
  type is not.

U2 done (2026-11-05): `anyof` in both checkers (`logical-types.md`, "U2,
as built"). Left of it:
- A member below another is not dropped, only one the same as another
  (CLAUDES_CHOICES.md, "U2"): `(anyof int nat)` keeps both.
- Cells, and writable pairs and lists, that share a shape: refused until
  a program needs them (question 14).

U2b proposed (2026-11-05, the user's direction: normalize lazily, on
demand): `logical-types.md` §8.8, head forms by shape, a shape's greatest
member for inference, splitting an immutable field only when a whole
comparison fails, a budget on splits, caches whose answers never change a
verdict. Questions 16 to 20 there, for the user. Then U3.
Built already (2026-11-05): the greatest member of a shape, for inference
(piece 2), so `car` of an `anyof` of a `nat` list and an `int` list
checks; and splitting products, sums and frozen pairs at a field (pieces
1, 3, 4; the user's answer to question 18), with a budget of 64.
U3 done (2026-11-05): rule 5 for a call's argument that is a variable of a
union (`logical-types.md`, "U3, as built"). Then an `anyof`'s sums kept as
written, made one only where needed (the user's), so `swap` of an `(anyof
expr op)` is an `(anyof expr op)`. Left of it: arguments that are not
variables; `extract`; the verifier of typed cellular code, which has no
rule for a call split by members (known gaps, as `allof`'s). Arguments
that are not variables: done 2026-11-05 (`logical-types.md`, "Rule 5 at
any argument").
Left of U2b: questions 16, 17, 19 and 20 (built on the proposals,
provisional); a message of its own past the budget; head forms and
greatest members kept on the node, and the answer cache, once measured
on programs that use `anyof` (the front end has none yet).

## 80. Real literals as `f32` where one is expected (kayak's request, 2026-10-11; deferred: rounded or refused, the user's to decide)

Since `fb86975` an integer literal checks as any fixed-width integer type
it is in the range of. kayak also asked for a real literal checked
against `f32` to be one (the user's, 2026-10-11: left as a TODO for now).
Unlike the integers, this changes the value's representation: a real
literal is a boxed `f64`, an `f32` an immediate (subtag 9), so the
checker must tell every compiler (the lowering, the cellular and register
compilers in Rust and in FX-26, the evaluator) to make an `f32` constant
there, through a fact on the literal. To settle: a literal that does not
round-trip through `f32` exactly (`0.1`): accepted, rounded, as Rust and C
do, or refused.

## 81. Register code to machine code, in FX-26: `fx-regs-fxjit-nativecc` (found 2026-10-11)

Done for the native convention (2026-10-31, CLAUDES_CHOICES.md "The
native convention compiled by FX-26 on arm64"): `native-direct-arm64.fx`
and the files beside it, `procedure` step for step, every procedure of
the front end and of every test program the same as Rust's;
`fx-regs-fxjit-nativecc` runs on arm64. Left: register code to arm64 in
FX-26 (`fx-regs-fxjit-cellcc`, x86_64 only); the driver, Rust's on both.
What follows is the section as found.

Naming the machines by who generates code, what code, and what runs it
(§78) showed a gap: there is no `fx-regs-fxjit-nativecc`. `native.fx` ports only
the cellular words' assembler (`fixpt-native/src/cellular.rs`'s
`assemble_word`, about 935 lines of FX-26), which `--cellular-machine
fx-compiled` uses. The compiler from register code to arm64, `direct.rs`
and `direct/reps.rs` (about 4,900 lines of Rust), has no FX-26 twin, so the
fastest machine, `fx-regs-rsjit-cellcc` (the default since §78), depends on Rust
for its last step: "FX all the way down" (`PLAN.md`) holds for the
cellular machines only. A port would follow `native.fx`'s pattern: the
Rust compiler as its oracle, the same instructions for every procedure
(as `tests/native.rs` checks `native.fx`), over the encoder `arm64.fx`.
Size: about five times `native.fx`, and `direct.rs` is still moving
(blobrefs, flat sums, raw `f64`s in §77's follow-ups), so a port is best
started once it settles.

Register code to arm64 is done (2026-10-31): `native-arm64-regs.fx`, the
port of `cellular/regcode.rs` over `native.fx`'s assembler, every register
word of the front end the same instructions as Rust's (CLAUDES_CHOICES.md
"Register code compiled by FX-26 on arm64"), so `fx-regs-fxjit-cellcc`
runs on arm64. Left: the native convention, `direct.rs`, above.

## 83. GADTs: constructors that refine their type's parameters (the user's, 2026-10-11)

Planned in `docs/research/gadts.md` (stages N1–N6) and listed in
`PLAN.md`'s queue (item 7, "GADTs (N4, to design with the user)"), but
until now with no section here. What is done: N1, nominal families; N2,
declared variance, invariant by default; N3, lemmas (`proves` types,
erased identity coercions); N6, the `data` kind and `acyclic`. On the
propositions' side: §54's latent propositions and §65's parameters by
name. Left, N4, GADTs proper, in both checkers and both front ends:

- **A variant states its result type.** `(tag field … => (expr int))`,
  with a leading list of binders, `((b type) …)`, for the constructor's
  own type variables; one not in the result is existential. A variant
  without `=>` means `(expr a)`, as `define-datatype` does today.
- **Refinement in `tagcase` arms.** With the scrutinee's type `(expr a)`,
  `a` rigid (a `poly` binder from a declared signature), an arm checks its
  body under the equation its constructor states (`a = int`). Equations,
  not inequalities, which is why indices are invariant (gadts.md, E8).
  The bidirectional checker already has the signature in hand.
- **Impossible arms and escape.** An arm whose equation cannot hold
  (`vnil`'s `0 = n + 1`) is not needed for exhaustiveness. An
  existential's type may not leave its arm, as a `letregion`'s region may
  not leave its body.
- **One grammar of propositions** (gadts.md, "GADTs and latent
  propositions"): a type equation `(= a int)` is one more atom beside
  §54's; `given` means "holds under" everywhere (lemmas already use it);
  `=> (expr int)` is sugar for `given (= a int)` on a variant of result
  `(expr a)`, which is how the checkers would elaborate it. Two rules in
  the checkers, not one: values narrow by a meet and die at a write;
  type variables refine by equations and need invariance.

**To decide with the user first** (PLAN.md's "Unknown"): the spelling
(`=>`, binders, `given`); how GADTs meet subtyping (an index covariant
only under Scherer and Rémy's upward closure, which few FX-26 types meet
given width sums and region and effect subsumption; or invariant
always); and which program motivates it first. Candidates: E1's typed
evaluator (`docs/research/examples/gadts/`), whose `eval` could then be
typed precisely, and perhaps the FX-26 evaluator's `val` (`eval-values.fx`);
E5's sized `head`, a size guard, which would want N5.

**A third candidate, and a debt it would pay: §364's one checker for
macros** (2026-12-19, the user's, for prioritization). Without
refinement, a family's eliminator (`m-famK-case`) cannot teach an arm
that a member's shared world is the scrutinee's, so it hands the arm a
token, `(m-same a b)`, sealed over `unit` and made by the library
itself, and a cast per family (`m-famK-cast`) moves a value along it
(CLAUDE_CHOICES.md 248). A Leibniz equality was no way out: FX-26 checks
one as a parameter's type, but no code can build `∀f. f a → f b` at two
distinct variables without a cast or refinement. The token is only as
sound as `up-m-same` is private, which it is not until the library is
sealed in a module. With N4, a family is a GADT whose constructors share
the world variable, an arm learns the equation by matching, and
`m-same`, the casts and the generated eliminators go away: soundness by
the checker, not by a promise of the elaborator. What it would take
besides: a family's value today is the use's datum sealed unchecked, so
`up-m-famK` would become a typed parser from datum to the GADT (no cast
needed, the constructors being polymorphic in their inner worlds), at
some cost at expansion. Not solved by N4: the zip of two groups still
refuses at expansion, and when worlds get inclusion, refinement meets
subsumption (the question above). The generator of `m-same` and the casts
is one function per front end (`worlds.rs`'s `family_tools`,
`macros-templates.fx`'s `family-tools`), so the switch would not touch
the elaborator's loops.

**After it:** N5, size indices as their own sort with their own decision
procedure, for `confirm` (CF1, CF3), where a variant's type would say its
size.

**Where to start:** the toy examples' `; proposed` forms in gadts.md as
the first test programs (refused today, accepted after, both checkers
agreeing), then the variant's result type in both parsers.

## 84. I/O: what is left (kayak's request, 2026-10-12; deferred; to do: a note to kayak of our questions)

All five stages are built (`DONE.md` §84): `u8`, `i8` and bytevectors;
the `io` effects under one ordering rule, `write-out`, `write-err`,
`exit`, `main` and the exit status; files; the clock and the arguments;
the standard input. Left:
- **A note to kayak, to write** (the user's, 2026-11-13: not now, but
  owed): the questions below that wait on them, what we built in their
  stead, and what is still missing, so that they confirm or ask.
- **kayak to confirm** what was proposed back to them and built so: the
  allocating primitives taking a region; `io-error`'s kind a sum; bytes
  not UTF-8 a failure of their own kind; bytevectors written in place
  (no builder); and the lines cut off in their message, which were
  filled in as R7RS has them (`bytevector-copy`'s start and end,
  `bytevector-copy!`'s `to at from start end`).
- **Bytevectors**: one in a place (`rmake-bytevector`). (A quoted
  bytevector, and `#u8"…"`, since 2026-11-24, §306; reads, writes and the
  length in line natively since 2026-10-12.)
- **Later members of the family**, as kayak listed them: subprocesses,
  sockets, signals (terminal modes and bytes from the standard input are
  built, `DONE.md` §95); each a new kind of `(io k)` under
  the same ordering rule.
- **What an editor needs of them** (2026-10-18): subprocesses with pipes
  whose output is read through `pselect` beside the keyboard (`M-x shell`,
  `compile`, `grep`); and signals: `SIGWINCH` (the terminal resized,
  redisplay at the new size) and `SIGTSTP`/`SIGCONT` (`C-z`, then the
  terminal's modes set again).
- **Files: what is missing** (2026-10-18): whether a file exists; its kind
  (a directory?), size and modification time (a file changed on disk
  since it was visited); rename (saving by writing a new file and
  renaming it over the old); delete; the current directory. There are
  `read-file`, `write-file` and `list-dir`.
- **The environment** (2026-10-18): `getenv`, for `HOME` (the init file),
  `TERM`, `SHELL`, `EDITOR`; a new `(io k)` kind, or `(io args)`'s.

## 86. Failure as proof debt (the user's, 2026-10-12)

From `docs/research/failure-and-blame.md`: "may fail" read as a debt the
code carries, a precondition it has not discharged; inferred, not
written; blamed on the site that took it. In order, each stage deciding
how far the next goes:
1. Measured (`DONE.md` §86; the note's section 7, "Results"): "may
   fail" would leave 62% of the front end's definitions and 53% of the
   ports' failure-free; most spread is by calls, from few sources: `car`
   and `cdr` of a `listof` (the front end), indices (the ports).
2. Decided (the user, 2026-10-12): `error` keeps no effect; it is the
   panic, `pure`, never dropped. A failure a layer exports is a `raise`
   of §89's condition library, typed there.
3. **Debt inference in both checkers**: each expression's and
   procedure's debts, each with its site, and whether it is owed within
   or passed to callers. Replaces §85's conservative rule for `(pure)`.
4. **Blame in failure messages**: a failed run names the site that took
   the debt (a consumer, or a trusted assertion), not only the primitive
   that tripped. Debts are static, so the site can be compiled in.
5. Not for now (the user, 2026-10-12): inferred debt is enough. Later,
   perhaps, `total`, a promise a signature may make, verified.

Beside it:
- **The trusted boundaries, audited**: the standard operations' types,
  data from the host (A3), and `error` are the only places blame can
  land beyond consumers. Write the list where
  `docs/research/soundness-findings.md` keeps its assumptions, and check
  each I/O primitive's type against what the runtime guarantees.
- **Debts discharged statically**: N5's array bounds
  (`docs/research/gadts.md`) and facts that a divisor is nonzero each
  remove a class of debt; stage 1's measurement says what each is worth.

## 87. What a callee does, summarized for its callers (the user's, 2026-10-12)

Several facts are computed about a callee and wanted by its callers:
whether it may fail (§86), its effect summary (0 to 3), whether it never
collects (`never_collects`, so far for primitives only), whether it needs
a frame, and which registers it clobbers. Each wants the same three
things:
1. **A summary bottom-up for known callees**, over the call graph, a
   recursive group's settled by a fixpoint (as the checker's effect
   summaries are).
2. **Types to carry it to unknown callees**, a closure passed in or a
   higher-order procedure's argument. `subr` types already carry a
   calling convention (`cv-cellular`, `cv-native`, `cv-fx`) and
   convention variables (`cv-var`), so `map` is polymorphic in its
   argument's convention, and instantiating it brings the callee's facts
   along. A summary is effect-like: summaries join under `maxeff`, one
   fits where a larger is expected, and a procedure that saves and
   restores a register before returning masks it, as `letregion` masks
   a region. Inferred, never written, as §86's debts are.
3. **A guard where a fact can change underneath**: a global redefined by
   `define*` (F14 already guards the procedure a global is bound to; a
   summary taken from its old code needs the same guard, or its callers
   recompiled); a closure from outside whose real convention is wider
   than expected, given an adapter that saves the rest, as
   `%fx26-convert` makes adapters between conventions now.

**First instance: registers kept live across calls** (an "extra-flexible
calling convention"). Native code keeps no Value in a register across a
safepoint (`docs/research/native-conventions.md`): every call may
collect, and the collector updates only the frame's slots the stack map
names, so a pointer left in a register would be stale after a moving
collection. A Value may stay in a register across a call only when the
callee (with all it calls) never collects (no allocation that calls in,
no call-out that collects) and captures no continuation (effect summary
below 3: a copied stack holds no registers), and does not clobber that
register. Checked 2026-10-12: running out of fuel, or of stack, traps and
ends the run (`direct.rs`, `common_trap`), so a fuel check does not count
against a callee. A raw `i64`, `u64` or `f64` is not traced, so for one
only the clobber set matters.

**Measure first**: in the native code of the MLton ports, how many calls
are to callees that never collect, and how many values are spilled to the
frame around them. A code-generation trade-off, so timed on the MLton
ports both ways, not only `fixpt bench`'s eight. Other summaries this
would serve later: a frame's size, for the stack-limit check; bounded
work, for fuel checks; an allocation bound.

## 89. Conditions: raise and handle, design B (the user's, 2026-10-12)

`docs/research/conditions.md`. Decided with the user: Common Lisp's and
R6RS's model, a handler found in a continuation mark and called where
the condition is raised, before anything unwinds, returning a value to go
on with or escaping to a prompt (a restart); escape-only exceptions are
the handler that always escapes.
- **Standard procedures**, not syntax, for now (the region, key and tag
  written or inferred; syntax later if the bookkeeping proves heavy).
- The escape-only kind of prompt tag is built (`DONE.md` §89); the top
  effect, named `yolo`, kept for later.
- **Condition types: start small**, one type per key, and find what more
  is needed by using it.
- **`error` stays the panic** (§86): `pure`, never dropped, ending the
  run; caught only at a task's boundary, once there are tasks, never in
  place.
- First large user: the front end's `k-sfail`, a hand-made abort to a
  prompt today.
The first library is built (`DONE.md` §89). Left: inference into a
rank-2 argument (its parameters' types and the library procedure's
instantiation are written today; or syntax for `handle` and
`with-handler`, if that proves the better way); condition types grown as
programs need them; the front end's `k-sfail` moved onto it; a panic
caught at a task's boundary, once there are tasks.
- **An editor needs `condition-case`** (2026-10-18): a command that fails
  ends with its message in the echo area and the editor going on; §106
  is the rest of that.

## 91. Each native stack frame a bloblet (the user's, 2026-10-12)

Built (`DONE.md` §91): every native frame laid out as its bloblet, the
chain of flushed frames linked frame bloblets, and `f64`s kept raw in
frame slots, as the suffix. Left:
- **Copies leave out the alignment word** of a stub's or control frame's
  (and capture's cost, 8.75 → 10.5 ms on `captures`, the frames' header
  words): a frame copied into the heap need not keep the word that aligns
  it on the stack, its region rebuilt from its header.
- **Raw `i64` and `u64` slots**, as `f64`'s are (`raw_slots` takes only
  `f64`'s webs).
- **Deep recursion that collects as it goes costs more**: `merge` 0.66 →
  0.73 s (natively 438 → 519 ms, 95 collections each), a frame now an
  object the collector copies one by one (`copy_object`) where a chunk
  was one copy, and each restore scanning back to a frame's header (no
  trailer on the stack: a trailer word in every procedure frame pushed
  `merge`'s 50 000 frames past the stack cache, 500 collections, 1.97 s).
  Measured (2026-10-12, `merge` × 3000, best of 6: 2.91 s before §91,
  3.34 after): the collector's per-object costs (two forwarding words, a
  header read, the crossing map), about 4 ns a frame, where a chunk paid
  them once; and restore, frame by frame where a chunk was one copy.
  Tried and dropped (the user's suggestion, and the user's caution that
  Cheney's loop is hard to beat): copying ahead along a run of objects
  each linked to the next in memory (frames flushed in place), in one
  walk or by one `memmove`: 10% of minor collections' time, nothing end
  to end. Kept: restore looks for a frame's header where the frame before
  it ended (`native_frame_parts_after`), half of `merge`'s found so, 1%.
  A restore of adjacent frames by one copy needs them adjacent, which
  only the dropped run copy kept them. A trailer where a frame has a word
  to align it would not help `merge` (its frames have none).
- **Raw `f64`s at more calls** (known calls done, `DONE.md` §91; the
  user's, 2026-10-13: no masks). A call passes `f64`s raw only to a
  procedure known where it is compiled; and a procedure takes a parameter
  raw only where its code shows it an `f64`, so `nbody`'s `put`, whose
  `v` goes only to `flatarray-set!`, takes it as a value (120 M words).
  The `subr` type says `f64`, but polymorphism can hide it from a caller,
  which is why a mask was needed for unknown callees. The user's
  question (2026-10-13): unboxed floats as a kind of their own that no
  type variable ranges over, as `flat` is, so that every call agrees from
  the types; a design to write up and decide (GHC's `Double#`, OCaml's
  layouts). Written up (2026-10-16): `docs/research/raw-scalars.md`, a
  kind `raw` of types `(raw F)`, conversions inserted by the checker;
  its open questions are the user's, and it suggests measuring first
  (`nbody`'s `put`, an analysis fix; an integrator over a procedure).
- **Last, `f64`s in floating-point registers in the abstract register
  machine**: only once the `fmov`s between `x` and `d` registers show in a
  disassembly, and once register code keeps values in registers across
  more of a procedure (today nothing across a call, and parameters and
  `let`s in slots): a register allocator's project.
- **Later, frames' uniqueness restored by a collection** (the user's,
  2026-10-12). A frame (or chunk) gets a "shared" header flag, set when a
  continuation capture takes a reference to it; underflow or a resume
  that finds it clear moves the frames back and reuses them in place, not
  copying (a dynamic one-shot continuation). A collection clears it again
  where it finds exactly one reference: in a copying collection, the
  first reference reached copies the frame and leaves, in the old copy
  beside the forwarding pointer, a back pointer to the slot that reached
  it; a second reference follows that back pointer to mark the slot
  shared, and leaves a "shared" sentinel for any after. The old copy is
  garbage, so this takes no space in the live object; to-space slots and
  roots stay put during the collection, so the back pointer stays good. A
  minor collection sees every reference to a nursery object (roots, the
  nursery, the remembered set's cards), so it is exact for young frames;
  old ones wait on a major collection. Suffix refs count as references to
  their owner, roots and register code's registers too; weak references
  do not. Worth it once a workload captures often (PLAN queue item 7,
  `docs/performance.md`: capture is a small cost today). A uniqueness bit
  in every pointer is a separate, later question: no tag is free, and the
  mutator would mark a pointer shared at every copy that stays live.


## 92. Concurrency: processes and `par` (kayak's request, 2026-10-13)

Built, all three of kayak's stages (`DONE.md` §92; the design,
`docs/research/processes.md`; the forms, `docs/fx26.md`, "Processes and
`par`"). Left:
- **The cost of a switch** (the actors note's A4): measured, 585 ns for a
  message's two switches, after 890 (`DONE.md` §92). What is left is the
  call-out from native code and the frames copied to capture and
  reinstate: one-shot stack segments, a task's own stack switched to.
- **A time slice of one poll makes no progress** (found 2026-10-14):
  `FIXPT_SLICE=1` never ends even a native-only program of 30 iterations,
  on the old binaries too, and on the Rust cellular machine: the slice a
  task is given after a preemption (`take_grace`) is spent before its
  next poll, it seems. Testing uses 3 and more; nothing else sets so small
  a slice.
- Out of scope, as kayak asked: transfer of mutable data (by consuming a
  place's handle, after H3), session types, distribution, and links
  (monitors are built, `DONE.md` §94).

## 93. Cellular code calling native code, where the native convention declines (2026-10-13)

Found while making `append` and `string-append` `vsubr`s: on the REPL's
machine, a form the native convention declined runs as cellular code on
the arm64 cellular machine, and a typed call there of a global holding a
native closure entered it as a cellular one, a crash (`(stay-cellular (g
1))`, `g` native). Fixed (`DONE.md` §93): typed calls check for a cellular
closure as untyped ones do, and call anything else out to the Rust machine,
which calls native code; the check's cost to assembling words mostly
recovered (`DONE.md` §93). Left:
- **A prelude in FX-26** (raised by the user with `append` and
  `string-append`, 2026-10-13): standard procedures written as FX-26
  definitions every program sees, a module file built in and loaded
  implicitly, as `fx26:processes.fx` is for its forms. What it would cost:
  a variadic definition's call makes the list of its arguments, where a
  built-in primitive takes them as they are; and every machine would load
  and compile it.
- **Calls between the machines nest on Rust's stack**: recursion that
  alternates between native and cellular code is bounded by the thread's
  Rust stack, a few million deep on the CLI's, then a stack overflow
  (`DONE.md` §93; it crashed before), where native recursion goes on
  through the heap. Unbounded would need the calls not to nest:
  each machine resuming the other from a loop, not calling it.

## 97. Code bloblets a program makes and runs (kayak's request, 2026-10-14)

Design: `docs/research/declared-conventions.md` (its steps are the plan).

Built (2026-10-14), the note's steps 2 and 3: `seal-code`,
`native-procedure`, `native-code?` and `(io native)`, on all nine
machines (`programs/made-code-arm64/leaves.fx`, `fixpt-cli/tests/made_code.rs`).
And step 4: `define-convention`, fixpt's declaration generated from its
constants, both checkers comparing a program's with it
(`programs/made-code-arm64/declared.fx`). And step 5: code that is not a leaf, with `poll` and `cons` routines
(`programs/made-code-arm64/frames.fx`). And step 6: the declaration as data a
generator reads (`fx26:convention.fx`, `programs/made-code-arm64/generated.fx`).
And on x86_64 (kayak's request, 2026-10-18; CLAUDES_CHOICES.md "Code a
program makes, on x86_64"): its own declaration, `native-x86_64.conv`,
which `native-convention` gives there and both checkers compare with, and
each program above twinned in `programs/made-code-x86_64/`, made by
`fx26:x86_64.fx`.
Left:
- **Native code cannot call back the bytecode VM's procedures**: a
  primitive cannot run the VM again, so on `rs-scheme-vm` a made procedure
  given a procedure of the program fails, saying so.
- **A scheduler defined as cellular code does not preempt on the
  native-convention machine** (found 2026-10-14): declining the hidden
  global of `fx26:processes.fx` natively (it ran as cellular code) left
  `preempt.rs`'s spinning process unpreempted, and a `processes.rs` test
  hung. Only `load-input`'s hidden globals are declined now, so the
  scheduler is native again; the cellular path is still to fix.
- **Closures with captured values, when kayak asks** (2026-10-15).
  `native-procedure` makes a native closure of no captured values, and
  neither a program nor its made code can make one with them: the
  `bloblet` routine (`DONE.md` §97) makes only plain bloblets. Not a
  routine, as calling a primitive is not one: let `native-procedure` take
  them, `(native-procedure c v …)`, an FX-26 operation extended, no clause
  added to the contract (`closures` already lays them out). Made code
  making closures as it runs reaches that operation through a field and
  calls it by `foreign`, as `programs/made-code-arm64/linked.fx` calls `*`; it
  reads the captured values by the `closures` clause. Until then a
  generator can convert closures itself (the environment an extra
  argument, a pair of code and environment in a bloblet), which works
  now; only closures that the program calls as its own procedures need
  this.
- **An adapter from the native convention to the cellular one runs on
  only some machines** (found 2026-10-14, a made procedure typed
  `cellular`, which `native-procedure` now refuses): the cellular closure
  `%fx26-convert` makes (`cellular_adapter`) fails on the arm64 cellular
  machines ("no routine is numbered 27") and the bytecode VM ("attempt to
  call a non-procedure"); the Rust cellular machine and the evaluator run
  it.

Kayak is writing FX-26's native code generators in KFX, which may use only
what FX-26 has, and FX-26 has no way to place machine code it made and run
it. Asked for, as our own code is (`docs/object-model.md`, "A collected
code area"): code beside its fields, in the code area mapped twice.
- **Layer 1, the smallest useful.** Make a code bloblet in the code area,
  given its fields (traced values) and its suffix's size; write the suffix
  with the existing suffix writes; seal it (the suffix frozen, the header's
  bit 13, which `set_bloblet_byte` already refuses past; the instruction
  cache flushed; runnable); make a procedure of a sealed one at a type the
  program states, with an effect of its own, `(io native)`, or a
  capability; and ask whether this machine runs native code at all.
- **Layer 2, the contract** native code needs beyond leaf arithmetic,
  part of FX-26's definition so that the same code runs on fixpt and on
  kayak's runtime: the value layout (`layout.rs`), argument, result,
  closure and pinned registers, call-outs (allocation, collection,
  primitives, failure), how frames are described to the collector, fuel.
  The native convention (`docs/research/native-conventions.md`) the
  candidate.

Kayak's questions, and the answers proposed (not yet decided with the
user):
- **Both layers, or the first now?** Not leaf code only (the user's,
  2026-10-14): code a program makes may do all that ours does, so the
  contract comes with layer 1, *declared*: a convention is a description
  that means something, not a version number. Proposed:
  - `(define-convention NAME clause …)`, each clause a role bound to where
    it is: the target (`arm64`); the registers (arguments `x1`–`x8`, result
    `x0`, closure `x10`, link `x30`, frame `x29`, pinned: state `x24`, fuel
    `x28`, the stack's limit `x27`, the code area's distance `x26`; the
    rest lost across a call); the value layout (tags, header fields,
    closures' and frames' shapes); frames (header at `x29 − 8`, link,
    return, stack map at `x29 + 16` with its 48 live bits, values from
    `x29 + 24`, raw words after); the state's fields code may use, by
    offset; call-outs, each named with its arguments and whether it may
    collect (allocation, primitives, foreign calls, capture, reinstate,
    abort, poll, overflow, traps); fuel (where it is decremented and
    checked, what a spent slice calls); the write barrier (the card table,
    a card's size).
  - What a convention is, is its normal form: two declarations that
    normalise alike are the same convention. A program's declaration is
    accepted when it is one the implementation supports, and is then that
    convention (so `≤ fx`, and every machine calls it); otherwise refused,
    naming the first clause that differs. For the first deliverable the
    supported set is one declaration, fixpt's `native` as it is.
  - The declarations are generated from the implementation's own tables
    (`layout.rs`'s tags and fields, `DState`'s offsets, `direct.rs`'s
    registers and `Callout`s), as `standard.fx` is from `lower.rs`'s, and
    a test checks them against the code; so a change to the convention
    changes the declaration, and a program written to the old one is
    refused with the difference, not run. Kayak's runtime publishes its
    own set; where the two meet, the same code runs on both.
  - The declaration is also data a generator reads (registers, offsets,
    call-out numbers), so kayak's generators are written against it, not
    against numbers copied out of fixpt.
- **First-class, or called through a primitive?** First-class, a `subr`
  of the native convention at the stated type, latent effect included:
  every machine already calls native closures (cellular ones through the
  Rust machine, §93), so nothing new is needed to call one; and only the
  making carries `(io native)`, where the stated type is trusted. An
  effect over a capability: it is how FX-26 makes every other outside
  power visible, and both checkers see it; a capability can come later as
  a handle on top, if a program must hand the power on.
- **Meeting the collector?** As ours do: in the code area, never moving,
  mark-swept, fields updated in place, the procedure holding its code
  bloblet in a field so that it lives while the procedure does. A heap
  image carries no code area yet, so making an image of a program holding
  one is refused until images carry it.
- **A test in fixpt?** Yes: an FX-26 program that assembles a leaf adding
  two fixnums and one returning its own field across a collection that
  moves the field's value (as `fixpt-native/tests/code_exec.rs` does from
  Rust), run on every machine; the no-native-code branch run by a switch
  that turns native code off.

## 105. A program's own code at run time: the editor as the session (the user's editor, 2026-10-18)

The user is writing an Emacs-like editor in FX-26, extended in FX-26;
its prototype, in Larceny Scheme, is `~/Dev/Emacs/yank`. Its extension
is `eval` in Larceny's interaction environment: the init file, `M-:`,
`C-x C-e`, and `define-command` at run time, all seeing the editor's own
definitions. A running FX-26 program has nothing like it: no procedure
that reads, checks, compiles and runs new code against the program's
globals and types. Two ways, to decide with the user:
- **(a) The editor is the session** (recommended): as Emacs is an image,
  the program asks the session that runs it to take a form, which is
  checked, compiled and run as a REPL form is, with redefinition's
  rules (`docs/fx26.md`, "Redefinition"), and gets back its value or its
  failure. Wanted: that request (an `(io session)` effect, perhaps), and
  a say in which of the editor's globals user code sees.
- **(b) The front end as a library in the program**: it is FX-26
  modules already (`reader.fx`, `conductor.fx`) and §97 runs made code;
  the hard part is the code checked against the program's own globals
  and types, which rebuilds (a) by hand.
Either way, the type user code is checked against: a command's effect
fixed (an editor effect beside `(io terminal)`), so hooks and keymaps
are lists and tables of procedures of one type.

## 106. A failing command, and `C-g` (the user's editor, 2026-10-18)

An editor goes on when a command fails, and stops a command on `C-g`.
- **Failure**: `error` is a panic (§86), ending the run unless a
  monitored task group catches it (`docs/fx26.md`, "Monitors"). Each
  command run as such a task may be enough; to try, with a stack
  overflow and the step limit failures caught the same way (both end a
  run today). §89's conditions for what handles a failure in place.
- **`C-g`**: a key arriving cancels the running command. `race` cancels
  the branch that loses, so a race of the command and a wait for `C-g`
  may say it; but the wait must not take the keys typed ahead, so it
  needs a look at the input that leaves it there. To try.

## 107. Unwind protection for programs (the user's editor, 2026-10-18)

`dynamic-wind` is used inside the compiler (a region's exit, `lower.rs`)
but no program can name it. An editor needs it: `save-excursion` and
`save-window-excursion` put back point and the windows on any exit, and
the terminal's modes must be put back on every way out of the editor,
a panic included. The prototype uses it 19 times. Its interplay with
one-shot and composable continuations is the design question (what the
after thunk means when a continuation re-enters).

## 108. Per-buffer settings, typed (the user's editor, 2026-10-18)

An Emacs-like editor keeps settings by name, with a default and a value
per buffer (`tab-width`, `fill-column`, a mode's own), and hooks as such
settings holding lists of procedures; each has its own type. FX-26 has
no type of every value. Proposed: a setting is a typed key, as a
continuation mark's key is, `(define-setting tab-width int 8)` making a
key of `int`, and a buffer's settings a table from keys to values whose
lookups are typed by the key. Dynamic binding of settings (Emacs's `let`
of a special variable; the prototype's `parameterize`, 15 places) is a
mark with that key. To decide with the user against a type of every
value taken apart by `typecase`.

## 109. Text that changes: a buffer's characters, and building strings (the user's editor, 2026-10-18)

FX-26's strings do not change (no `make-string`, `string-set!`,
`string-copy!`), and there is no way to build one by pieces but a list.
An editor's buffer is a gap buffer of characters, and its redisplay
builds each frame's output in one buffer written once. Wanted:
- A flat array of characters that changes (an `array` of `char` boxes
  each one: a bloblet's suffix, or `u32` code points), with slices to a
  string and a string copied in.
- A string builder (the prototype's `open-output-string`, 19 places):
  appends of characters and strings, then the string, or its UTF-8
  bytes for `write-out`.

## 110. Tables keyed by structure (the user's editor, 2026-10-18)

There is `eqtable`, keyed by identity, and `string-hash`. An editor keys
by strings (buffer names, file names, completion candidates) and by
structured values (the prototype's analysis: addresses of several
parts); the prototype makes 54 hashtables, equal- and string-keyed.
Wanted: a table keyed by equality, its hash and equality derived from
the key's type (`docs/research/polytypic.md`), or given.

## 111. Optional parameters and `case-lambda` (the user's editor, 2026-10-18)

FX-26 has `vsubr` (any number of arguments of one type) and `apply` for
it, but no optional parameters and no `case-lambda`. An Emacs-like API
leans on them: commands taking a prefix argument or not, `insert` and
`goto-char` with optional parts, helpers with defaults; the Larceny
prototype uses `case-lambda` in 15 places. Its type is an intersection
of `subr` types, §79's `overload`, but with each arm's own body, which
§79 says the compilers would need; optional parameters could be the
special case whose arms differ only in the defaults filled in. Not
blocking: code can do without (separate names, every argument written),
so after §105–110.

## 112. x86_64: what is left of the native back end (the user's, 2026-10-11)

The user's: "a native backend for x86_64 Linux, to eventually be in FX26
itself". Done (CLAUDES_CHOICES.md, the two x86_64 entries): the
hand-encoded cellular machine (`cellular::x64`), the words Rust compiles
into it, and the same compiled by FX-26 (`native-x64.fx` over
`x86_64.fx`), each byte for byte against its oracle; the bootstrap
reaches its fixpoint on all three. Left, in the order they would pay:

1. ~~**Register code**~~ (done: `cellular::x64::regcode`, CLAUDES_CHOICES.md
   "Register code on x86_64"; REG1–REG3 in registers, the rest in the
   state; `fast` on x86_64 is now `fx-regs-rsjit-cellcc`). Left of it:
   `ret` measured against `pop`/`jmp` for deep recursions, as arm64's
   `br` was.
2. ~~**The native convention**~~ (done: `direct/x64.rs`, CLAUDES_CHOICES.md
   "The native convention on x86_64"; the same frames, so the Rust side is
   shared). Left of it: whether `fast` should name it on x86_64, as on
   arm64: it is the fastest there on all of `fixpt bench`'s programs but
   `captures` (22 against register code's 18 ms, continuations), so `fast`
   stays register code for now; and the native convention's `ret` against
   arm64's `br` (CLAUDES_CHOICES.md, "Native profiling" 6), unmeasured.
   Re-ported onto main's frames when rebased (2026-10-17, CLAUDES_CHOICES.md
   "The x86_64 back end rebased onto main"). ~~Left of that: code a
   program makes (§97) is arm64's, so on x86_64 `native-code?` is false~~
   (done, kayak's request, 2026-10-18: `native-x86_64.conv`, the
   programs of `programs/made-code-x86_64/`, CLAUDES_CHOICES.md "Code a
   program makes, on x86_64").
3. ~~**Stencils**~~ (done: CLAUDES_CHOICES.md "Stencils on x86_64"; the
   routines in `preserve_none`, all eight arguments in registers;
   branches checked in LLVM's assembly; 1.06–1.55 of the hand-encoded
   machine, as on arm64).
4. ~~**In FX-26**~~, as for arm64 (§81): register code and the native
   convention. Register code is done (`native-x64-regs.fx`, CLAUDES_CHOICES.md
   "Register code compiled by FX-26 on x86_64"; every register word of the
   front end, about 4,000 of them, the same bytes as Rust's;
   `fx-regs-fxjit-cellcc`), and for arm64 too (`native-arm64-regs.fx`,
   CLAUDES_CHOICES.md "Register code compiled by FX-26 on arm64"; 5,678
   words, the same instructions as Rust's). So is the native convention
   (`native-direct-x64.fx` and the files beside it, CLAUDES_CHOICES.md
   "The native convention compiled by FX-26 on x86_64";
   `fx-regs-fxjit-nativecc`; every test program's procedures the same as
   Rust's). ~~arm64's `direct.rs` has no FX-26 twin~~ (done, §81:
   `native-direct-arm64.fx`, over `native-reps.fx`). Left of it: the
   driver (`compile`'s finding of procedures and binding of globals) is
   still Rust's, as `syn.rs`'s is for register code.
5. **Smaller:** a 32-bit jump that could be 8 (relaxation) would shrink
   compiled words by about a fifth; `,disassemble-asm` for x86_64 shows
   bytes with the disassembler's text, which knows only the forms the
   encoder makes.

## 115. Typed cellular code: what is left (the user's, 2026-10-22)

`docs/research/typed-cellular-code.md`: certificates for the Rust
compiler's words, and a verifier, as Hoare logic. The goal of this stage
(the user's): every word of every program the checker accepts verifies,
by type assertions, before propositions beyond types are built on it.
Met (2026-10-23): all 1,109 test program words verify
(`tests/typed_cells.rs`, which now requires it), none with a VC failing
or open, 13 relative to named assumptions (the built-in scheduler's
procedures at their forms' types, `library_type`); 437 mutants of
verified words are all refused.

Done (2026-10-22): data made (products, sums, modules, bloblets: the
certificate names the type, the values are checked against it); calls
and uses of polymorphic values (the checker's instantiations given);
`letrec`'s placeholders (owed free values); generative types' and
modules' conversions (checked, not trusted); nested `poly`s and a
`plambda`'s value generalized where made purely; a dependent procedure's
selects; standard operations as values; idioms (`array-ref` and kin);
narrowing by predicates' latent propositions (shape, length, nat), by a
value tested, by a sum's tag both ways, a `tagcase`'s dead end; control
(prompts, marks, continuations); `car` of what may not be a pair, a debt.
Modules, by the checker's layout decisions kept as data (`module_raw`,
`reshape_chosen`, `packs`); regions' scopes, places, `rlambda`s and
bindings opened as the checker binds them; effects masked at a word's
boundary; size facts learned at branches and asked of the checker's own
procedures (`nat_arith`, `size_nonneg`, Fourier–Motzkin).

Done (2026-10-23):
- Two `poly`s compared with one's binders renamed to the other's
  (`Checker::renamed`, shared with checking a `plambda` against its
  signature): a flat array's length under a size binder.
- A lambda's free variables recorded after its body is checked, so a
  name a `with` in it binds is not taken from outside (`include`).
- Flat data by the checker's own rule, of types alone
  (`Checker::blobref_rule`, which `synth_blobref` now uses too): a new
  blobref's flat as the certificate says (`%flat`), its bytes checked to
  fit by the cells after it; the layout operand the compiler gives
  checked against the rule's; a flat product's field, and a flat sum's
  variant by the tag a `tagcase` tested (`State::variants`); a bloblet's
  bytes and fields. A literal, or literals' arithmetic, at a fixed-width
  integer type, in range.
- `prompt` bodies, which the compiler makes thunks, certified by the
  body's type and effect; escape-only tags.
- `list` as a value (a `vsubr`: `%fx26-vlambda` over a word signed with
  the `vsubr` unfolded, `Certs::settle`), `apply`'s copy of its list
  (`%copy`), and `certify-length`, from the `nlist` narrowing found.

Then the next stage: `requires` and `ensures` in procedure types, latent
propositions their special case (the note's §8; begun, §116); and TC6: the
certificate kept in the word, the FX-26 compiler making the same, and
fragments verified on loading, under the loader's policy for open VCs,
trusting one an effect (`(trust A)`; the note's §7).

## 116. `requires` and `ensures`: what is left (the user's, 2026-10-23)

`docs/research/typed-cellular-code.md` §8 and §10: specifications in
procedure types, carried by both checkers (the FX-26 one's `check-specs.fx`
reads them, `check-logic.fx` is `logic.rs`'s prover step for step), proved
of the cells by the verifier. `tests/programs/specs`, which both checkers
agree on (`every_test_program`). Left:
- ~~Latent propositions as an `ensures` of a `bool` result, sugar
  (`(bool (then …) (else …))`), so that the verifier's narrowing by a
  predicate is the call rule, and the checker's too.~~ Done (2026-10-23,
  the user: "making the existing `(bool (then …) (else …))` result type
  shorthand for an ensures"): `Ty::Proving` (`ty-proving`) is gone; the
  shorthand reads as a `bool` result and an `ensures` (`specs::latent`),
  prints back as written, and both checkers narrow by an `ensures`'s
  `(implies r …)` conjuncts however written. A `lambda` still may not
  claim them (§54): checking one against its claim is the verifier's,
  and the checkers' narrowing would trust it unproved. Left: the checkers
  trusting a claim the verifier has proved (a certificate's word), or
  checking a simple one themselves (a body that is a test of its own).
- Terms of more than integers: `(length xs)` of lists and arrays, a
  sum's tag; `old` for what refs and arrays held (§8, point 3).
- ~~Open VCs written for a prover outside (SMT-LIB 2; the note's open
  question 3)~~, done for `fixpt verify` (§119); the loader's policy for
  them (§7) is not.
- Total correctness: termination, by the size-change check or a ranking
  function in the certificate.


## 117. The verifier over every test directory: what is left (the user's, 2026-10-23)

`every_test_programs_words_verified` now verifies every directory's
programs but `specs` (which has its own test): 5,864 words, 5,860
verified; 1,704 mutants, all refused. `every_directory_surveyed`
(ignored; `DIRS=`, `FILES=`) reports each directory, and the time each
phase takes: the whole corpus checks in about 1.7 s, compiles in 0.1 s
and verifies in 0.3 s, no program above 0.04 s to verify. The four words
left (`KNOWN_GAPS`) each want more of the certificate:
Since 2026-11-23 none is left (`KNOWN_GAPS` empty): every word of every
test program verifies.
- ~~A prompt's own `goto` and `comefrom` on its tag's region, which the
  checker drops where nothing but the tag's variable reaches the tag
  (`reaches_only`), the verifier keeps (`native/raw-args.fx`'s
  `given`).~~ Done (2026-11-23): the verifier checks the condition
  itself (`Verifier::prompt_delimits`), of a thunk that is a closure made
  in the word: nothing it can reach names the region but the tag, by
  type, of the values it is made over, the globals its word and those it
  makes closures of read (the tag's own global apart, if written once)
  and their literals. New test program `run/prompt-delimits.fx` and
  `a_prompt_delimits_only_where_nothing_else_reaches_its_region`: `own`'s
  prompt delimits, `other`'s, whose body reaches `v`, another tag in
  @p, must not, a latent effect without its `goto` refused (verified,
  delimiting always, at `other` and the program).
- ~~A variable of a `poly` type given where one is wanted~~ (done
  2026-11-23; `higher-kinds/poly-global-read.fx`'s `go`): `(the code
  base)`, checked against `code` by instantiating `base` at `code`'s
  binders (`value_insts`), is generalized over them, which the checker
  said only of a `plambda` or a `lambda`; so the verifier had `base`'s
  instance at binders free. Now the checker notes any other expression
  so generalized (`NodeFacts::gen_values`), the compiler marks it as a
  `plambda`'s body (`Cert::gens`), each generalization with how many
  operations come before its end, so that a cell's instantiations inside
  it come before and a `proj` of it after (`Verifier::generalize`), and
  the verifier holds its value to the value restriction as a
  `plambda`'s. And what the body did, its globals read, is kept as done
  where the value is made, where `generalize` had put back the effect
  from before it, a `plambda`'s too (found by
  `a_latent_effect_weakened_is_not_masked_away`: `base`'s read left out
  of `go`'s latent effect verified).
- ~~A module taken as a dependent module type and given where a member is
  left out~~: done (§307).
- ~~Effects the checker masks at an expression inside a word, the
  verifier masks only at the word's boundary.~~ Done (the same day): the
  certificate marks each masked expression's cells (`Cert::masks`), and
  the verifier masks them by what it finds them given and give
  (`Masking`), as `Checker::mask_keeps` does.
- A global redefined at another type (`redefine/`): the certificate gives
  each global cell one type, the last, so a word that stored or read it at
  the type before fails. Each `global!` and `global` could carry the type
  the global had there.
- What the verifier does not compute of a word's effect, so that a
  certificate claiming less of it is not refused
  (`a_latent_effect_weakened_is_not_masked_away`: of 18,879 latent effects
  made one atom smaller, an atom the rest does not still say, 1,659 still
  verify): `spin` (55), termination not being verified (§116); what the
  scheduler's procedures, trusted at their forms' types, do to its private
  regions (`@sched`, most of them); and about 25 others, each an atom the
  checker's latent effect has that the verifier never sees the cells do
  (reading an `rlambda`'s or a reap's region, `native/whole-captures.fx`'s
  `@g` and its tag's control, a mark key's `comefrom`, `(read @globals)`
  of `modules/linked.fx`), to look at one by one. A global's read, which
  the verifier did not note at first (494 of them), it now does, and the
  test asserts it.

## 118. Specifications tested by running: what is left (the user's, 2026-10-23)

`docs/research/specs-and-counterexamples.md`'s S1, done but for these:
- Inputs of more types: `define-datatype`'s sums and products, strings,
  pairs; a value drawn of a type given by the program (a harness's
  parameter of a procedure type has none).
- Specifications checked as they run outside `fixpt test` (the loader's
  `guard` and `contract`, `typed-cellular-code.md` §7), and of a
  specified `lambda` that is not a top-level definition's.
- A counterexample made smaller (shrinking), and the path it took.
- The instrumented body checks its `ensures` after the body's value is
  had, so a tail call in it is no longer one: a deep recursion tested may
  run out of stack where the program would not.

## 119. Open VCs given to an SMT solver: what is left (the user's, 2026-10-23)

`docs/research/specs-and-counterexamples.md`'s S2, done for `fixpt verify`
and `,verify` (`fixpt_fx26::smt`, `verifying::sort`): each open VC is
asked of z3; proved, it is discharged; refuted, the solver's values of the
word's parameters are run, its specifications checked, and it is said
*false* (a specification broke, with the input) or *not inductive* (the
run keeps it, and the proof took a global's call to give what, run, it
does not, which is named). Not yet:
- The verifier's own runs (the tests, a loader) do not ask the solver:
  only the report does. A word verified by it is not marked so in its
  certificate.
- Terms are constants of their own, so the solver knows nothing of
  `(car x)`, `eq`, sizes' functions or datatypes (S4): a model may be
  one no run gives, said "open: the SMT solver refutes it …".
- Only a word that is a top-level procedure of drawable parameters is
  replayed; a VC of a `lambda` inside one, or of a list parameter the
  solver gave no value, is run at its first drawn value or not at all.
  A word named as a global is taken to be its `lambda`.
- ~~The places are cells, not source positions~~: done the same day
  (`Cert::sources`, each expression's cells and span). A place in a
  loaded module is said only to be one, and the REPL's are the
  expression alone (its program is the entries replayed).
- One solver process per VC; z3's 2-second limit fixed.

## 120. Logic functions in specifications: what is left (the user's, 2026-10-23)

`docs/research/specs-and-counterexamples.md`'s S4, begun: a specification
may call a `pure` global of a `bool`, `int` or `nat` result (both
checkers, `specs::spec_call`, `check-specs.fx`'s `k-spec-call`); the
verifier gives a call of one in the cells the same term (`Term::Call`),
and z3 an uninterpreted function. Not yet:
- ~~**Definitions.**~~ Done the same day, for z3 (`smt_theory`): a body
  of `if`, `null?`, `pair?`, guarded `car` and `cdr`, `cons`, arithmetic,
  comparisons and logic functions' calls is a `define-fun-rec` over
  `Int`, `Bool` and finite lists of integers (`L`); in a word that writes
  nothing, the VC's finite lists are `L`'s, what `cons` made its pair, and
  a model's lists are replayed. `logic-insert.fx`'s `insert` is proved.
  ~~Lists of other elements.~~ Done 2026-10-24: `(List T)`, a datatype of
  a parameter, for lists of `int`s, `bool`s and lists so
  (`logic-bools.fx`, `logic-nested.fx`). Still not: lists of `nat`s (the
  solver's `Int` is any integer; an assertion that every element is
  one is wanted), `define-datatype`'s sums and products, a body of `let`,
  `tagcase` or anything else (left undefined, a function only), and the
  verifier's own prover unfolding none.
- **A logic function calling another** is translated, but the checkers
  refuse it: reading a global is no `pure` effect (`(read (globals
  len))`), even a global never assigned. Wanted: a read of a global no
  `set!` reaches counted pure, or logic functions' effects so.
- **Totality** of a logic function is not asked of the checkers; the
  solver is given a definition only where every `car` and `cdr` is of a
  list a test showed a pair, so it is total where it is used.
- **Argument types** are not checked as the specification is read (the
  checker written in FX-26 has no subtyping there yet), only by a run.
- A logic function's own word is its `letrec`'s (`s@159`), not the
  global's name: the verifier links a call in the cells by the global's
  name, which a redefinition at another type would mislead (§117).


## 121. Kayak's stage 0, to run faster (the user's, 2026-10-24; target met the same day: 610 s to 17 s; 9.5 s on kayak `bce2244`, 2026-11-13)

`docs/kayak-stage0-workload.md`: kayak's compiler compiling itself under
`fixpt run` (`fx-regs-rsjit-nativecc`) takes about 610 s, and kayak's
check waits for it; the target is 490 s or less.

**Measured again 2026-11-13**, main at `dc65d595`, on a clone of kayak at
`bce2244` (C396, which pins Fixpt `4e13016`; `d5840ee`, the pin before,
is refused by today's checker, kayak C290's `spin`): 9.5 s a run, alone,
its output kayak's `boot/src/kfx` byte for byte, and the same 9.5 s on
the Fixpt kayak pins. The compiler is larger than at the 5 s of §126
(29,894 lines joined). What is below is the history; nothing in it is
waited on. Only execution speed
counts (loading is about 1%).

**Profiled 2026-10-24** (`perf`, `--call-graph fp`, main at `4738986d`):
86% of the run is native code calling out (`common foreign call`,
`call_foreign`) to cellular closures, which `call_value` runs on Rust's
inner interpreter (`Machine::run_in`, `Machine::prim`), building a word
and a machine for each call (`make_cellular_word` 9%, malloc and free
8%). They are kayak's emitter's: `emitter` and `writing` are `(module
…)`s, and their members (`put-stmts`, a closure of 16 values, 332 calls
and 2.9 billion cells in 200 s; an inner lambda called 66 million times,
24 cells each) are not native, through `any?`, `put-sep` and `map`. The
13 cellular accessors are not seen. On `fx-regs-rsjit-cellcc` the same
run takes **37 s at kayak's pin, 39 s on main**, its output the same, so
kayak's check no longer waits for it once kayak passes that machine.

**Fixed the same day: 22 s on `fx-regs-rsjit-nativecc`** (from about
610 s; three at once, 23 s; every output the same). What was wrong:
- ~~**Why the emitter's members are not native.**~~ A definition's value
  is compiled natively whole, or not at all: `emitter`'s, a module, was
  declined for one accessor of a 9-field record with no register code
  (`ctx-effects`, the `tagcase` below), and `expressions`' for one
  closure of more than 32 values ("a closure too large", arm64's `ldur`
  limit, copied to x86_64, whose loads reach any distance). Both fixed.
  The reason was said nowhere: the note of the decline was overwritten by
  the pass that compiles the definition's procedures after, which lets a
  module be. Now kept when that pass compiles nothing.
- ~~**`call_value` on the Rust interpreter.**~~ A cellular closure made
  in a native program (`nclosure`) is compiled natively as it is made,
  where the compiler takes it, its code once per word (`direct::adapt`,
  `native_code_of`; weak references, which now die with code the code
  area frees): native code calls it with no call-out. 3 µs a call to 40
  ns, on a member of a module held cellular. Only on `rsjit` machines:
  the compiler written in FX-26 (`fxjit`) does not yet compile at `adapt`
  (its oracle compares the call-outs each compiler made). Not yet: a
  closure made while the native machine runs (cellular code native code
  called) is adapted still, its machine busy; and a call-out that is made
  still builds a word and copies every native frame (`call_foreign`).
- ~~**Strings called out for.**~~ Profiled again at 22 s: 13% of the run
  in `direct::callout` itself, and as much in the primitives it ran. Of
  200 million call-outs, 151 million were `string=?`, 27 million
  `string-ref`, 13 million `string-length` (kayak's checker and emitter
  compare names). Register code did all three in line; the native
  convention on x86_64 called out. Now in line in both its compilers
  (`pure_fast`, `string_eq`; `dq-pure-fast`, `dq-string-eq`). Not yet on
  arm64's native convention (`direct.rs`), which cannot be run here. The
  rest, about 9 million (`%fx26-string<?`, `string-append`,
  `char-whitespace?`, `char->integer`), each under 2%. Stage 0: 26.9 s
  to 17.4 s alone (three runs each, alternating, this machine busier than
  for the 22 s above), 17.5 s three at once; every output the same.
- **What is left, profiled at 17 s**: 43% of the run in three of kayak's
  own procedures, each a walk of the checker's whole list of facts for
  one (file, pos), for every name the emitter asks of (`first-fact`
  14%, `facts-at-place` 14%, `any?` over facts with a lambda 19%; and
  `find-bind` 4%). Kayak's to change (an index of its facts, by place),
  not ours; nothing of its compiler is declined now, and call-outs are
  1%. Ours in those loops: every value goes through a frame slot, stored
  and loaded again at once (`mov %rax,0x30(%rbp)` then `mov
  0x30(%rbp),%rdi`), and an `i64` field is unboxed with a call-out
  beside it. Values kept in registers across a procedure's straight-line
  code would help every program, at most by some tens of percent here;
  the samples fall mostly on the loads of the list's cells and the
  facts' fields.
- ~~**Frame slots kept in registers**~~ (the user's, 2026-10-24) in
  straight-line code, by both x86_64 native compilers: a slot read is a
  move, or nothing, while `RESULT` or REG1…REG3 still hold it (`held`,
  `do-held-step`). About 3% of stage 0's cycles (CLAUDES_CHOICES.md,
  "Frame slots held in registers"). What costs more, in kayak's loops
  (`first-fact`): an `i64=` of two fields, each unboxed with a call-out's
  code in line beside it, then a boolean made and tested (`cmov`, `cmp
  3`), about 15 instructions where a compare and a branch would do; and
  each operation's slow path in line, jumped over.
- **Memory traffic, measured** (the user's question, 2026-10-24): per
  stage 0 run, before and after the slots held, 40.1G and 38.25G loads,
  18.7G stores either way, and 11.05G and 10.7G loads served by store
  forwarding (Zen 2's `ls_stlf`). So a quarter of all loads still read a
  slot just stored: in `first-fact`, the `car` stored to a slot and read
  again two field chains later, each having used `rax`. Not REG4…REG8:
  the hot procedures read REG4 once, at entry. Why the loads removed
  bought little here: on this machine (a Threadripper 3990X, Zen 2) a
  store and then a load through the same `rbp` offset costs no more than
  a register move (memory renaming); through `rsp` one cycle more,
  through another register three. On a processor without it (Zen 3,
  most of Intel's) each would be a forward's few cycles, which this
  machine can't show. `ls_stlf` is not sampled precisely, and IBS wants
  `perf_event_paranoid` 0, so where they are is from the code, not a
  profile. Keeping slots in registers beyond `RESULT` and REG1…REG3
  wants scratch registers: all 16 are given out, 8 of them scratch.
- **Instruction selection, tried** (2026-10-24): a raw `i64` comparison
  only a branch reads, branched on the flags (`cmp`, `jne`) in place of
  `cmov`, `cmp 3`, `je`, with `RESULT` dead after rather than set first
  as the test for `op2`'s has it: 120.9G instructions to 117.5G, and no
  fewer cycles (pinned to a core, 69.9G before, 70.2G after). Kept, in
  both compilers, at the user's word (CLAUDES_CHOICES.md, "Raw
  comparisons branched on the flags"). Stage 0 waits on memory: 1.66G data reads per run miss L2
  (0.27G instruction fetches do), 78% of all misses in the walks of the
  facts (`any?`'s lambda 27%, `facts-at-place` 22%, `first-fact` 20%,
  `find-bind` 8%), each fact a pair, a record and a string's header.
  Kayak's index of its facts by place is the remedy; ours, if any, is
  where the collector puts a list's cells and what they hold.
- **`fast` on x86_64**: right again for this program. Whether one decline
  still sinks a module (or any definition) whole is the question left:
  a member the compiler declines could be adapted alone.
- **Names**: a module member's word is named `lambda/NAME@N`, not for its
  module; and `@N` in the native convention counts from the start of the
  definition's thunk, not of the file, so it finds nothing.

The leads before the profile, in order:
- ~~**A perf map**~~ Done 2026-10-24: `FIXPT_PERF_MAP` writes
  `/tmp/perf-PID.map` (`fixpt_native::symbols`; `docs/performance.md`,
  "Profiling with Linux's `perf`"), and a definition in the native
  convention names its procedure for its global, as kayak's are
  (`(define cv-where (subr …) (lambda …))`), not `lambda@11`. Next: the
  profile of the plain run, and every later step measured by one.
- ~~**`tagcase` loads only the fields its arm uses.**~~ Done 2026-10-24,
  in both register compilers (`ArmBind::Fields`, `r-members`): the 13
  words have register code, and are native.
- **A leaf out of registers made again with a frame**, its values in
  stack slots, not declined: `register_body_in` retries so only a leaf
  made of tail calls.
- **A reason for each decline.** Running out of registers in a leaf
  (`Gen::reg` returning none) records none, so the report says "?".
- **Measured**: the stage 0 run, three at once, by kayak's
  `scripts/fixpoint.sh`, its output still `boot/src/kfx/` byte for byte;
  first a shorter run (`tests/kfx/loaded-select.kfx` is the fixed cost
  only). Kayak's pin, `4caffc2`, is 39 commits behind main, none of them
  about speed.
- **Every procedure a frame, as a switch**, if a profile needs it: a
  leaf in the native convention has none, so perf's `--call-graph fp`
  misses its caller. Both native compilers (Rust's and `native-direct-
  x64.fx`), or their oracle off while it is on. Stacks are otherwise
  walked (`docs/performance.md`, "Profiling with Linux's `perf`").
- **A top-level expression's thunk** is still named for where its body
  starts (`lambda@11`), in the native convention: a run's last form,
  kayak's call of its compiler, would show so in a profile.

## 122. A list's cells near what they hold, where the collector copies them (2026-10-24)

Stage 0 waits on data cache misses (§121, "Instruction selection,
tried"): a walk of kayak's facts reads, for each, a pair, a fact record,
and a string's header, mostly on lines of their own. A collector that
copies a pair's `car` (and its fields) just after the pair, depth first
along `cdr`, would put a walk's reads on fewer lines, for any program
that walks a list. First measure: the lines a fact costs now (the
distance between a pair, its `car` and the `car`'s fields, from a dump
of the heap after a collection), and the misses per fact visited
(`l2_cache_req_stat.ls_rd_blk_c` over the walks' iterations).

## 123. ~~Kayak's facts indexed by place~~ (kayak's; done there, C143, 2026-10-24)

Done by kayak at `abecd81` (C143): a balanced tree of the facts by
position (`fidx`, `kfx/emit.kfx`). Stage 0 on it, Fixpt at `df3c90b7`:
29.5G cycles and 68.4G instructions (from about 57.5G and 117.5G), data
reads missing L2 0.36G times (from 1.66G); about 7.9 s. Left of the
same kind there: `find-bind` (`kfx/check-exprs.kfx`), the innermost
binding by a walk of every binding, 10.5% of stage 0's cycles; kayak's
to change, if anything.

What was here:

78% of stage 0's L2 misses are in `any?`'s lambda, `facts-at-place`,
`first-fact` and `find-bind` (§121): linear walks of every fact, at
every name the emitter asks about. An index by file and position (a
hash table, or the facts sorted) would remove the walks. Kayak's code
(`kfx/emit.kfx`), not ours: to propose to kayak, not to edit there
unasked.

## 124. Frame slots in more registers, native convention on x86_64 (2026-10-24)

The slot cache (CLAUDES_CHOICES.md, "Frame slots held in registers")
has only `RESULT` and REG1…REG3: all 16 registers are given out, 8 as
scratch (`X9`, `X11`–`X17`). A quarter of stage 0's loads read a slot
just stored (§121, "Memory traffic, measured"). Zen 2 renames those
through `rbp` at no latency, so this machine shows little; on one
without (Zen 3, most of Intel's) each is a store forward's few cycles.
Wants: the helpers that use every scratch register found and made to
use fewer, then free scratch registers holding slots across straight
line code. Measure on a processor without memory renaming, if one is
to hand.

## 125. Slow paths out of line, native convention on x86_64 (2026-10-24)

Each operation's slow path (an unboxing's call-out, about 20
instructions; `int_slows` already are out of line) sits in line, jumped
over by the fast path (`test`, `jne`, `sar`, `jmp`). Out of line, the
fast path falls through and the code is denser in the instruction
cache. Stage 0's instruction fetches miss L2 0.27G times a run against
1.66G data reads (§121), so expect little there; measure on a program
whose hot code is larger than the instruction cache.

## 126. Stage 0's fixed cost: Fixpt loading kayak's compiler (2026-10-24)

**2026-10-28**: an image's CRC-32 was taken a byte at a time, 42 ms of
the front end's 78 ms load at every start; eight bytes a step now
(`c29f1974`), the floor of a run 0.18 s to 0.14-0.15 s, Heist's start-up
from `.fasl`s 0.50 s to 0.45 s. Left of the front end's load: its words
read into a vector (13 ms), the heap built from them (16 ms), verified
(6 ms), then copied again into the session's heap (41 ms,
`load_native_front_end`): loaded into the session's heap at once, or
mapped, would leave one copy. Stage 0 itself (kayak `d5840ee`) is 5.15 s
now, the same output; its profile is flat, kayak's own procedures first
(`string-member?`, `mangled-length-from`), checking `kfx.fx` 9%.

With kayak's facts indexed (§123), loading is most of stage 0, where it
was about 1% at 610 s: `tests/kfx/loaded-select.kfx` in place of
`kfx/kfx.unit OUT_DIR` (`docs/kayak-stage0-workload.md`) takes 20.7G of
the whole run's 29.5G cycles, 70%. Of the fixed cost (`perf`, cycles,
`df3c90b7`): register words 30%, the FX-26 checker written in FX-26
(`check-subst.fx`, `check-syntax.fx` and the rest) checking kfx.fx, not
native; the heap 18% (`bloblet_main`, `collect_minor`); the native
convention's compiler 13% (`reps::demands`, `webs`, `reps_of`,
`procedure_x64`); malloc and free 11%; hashing 5%; call-outs 5%; the
Rust front end 4%; native code 2%. Leads: the checker's words native;
the compiler's analyses cheaper, or done only for what runs often; what
mallocs.

Measuring: the first run of a new binary checks and compiles the front
end to register code and keeps it (`front_end_cache`, `as_register_code`
in `session.rs`): 88.3G instructions against 68.4G after, run to run
alike to 0.1%. Take the runs after it.

- ~~**The compiler's analyses found once**~~ (2026-10-24): `slot_facts`,
  by a register word's cells, across compiles; and code installed a
  word at a time (CLAUDES_CHOICES.md, "Slot facts kept across
  compiles"). Fixed cost 20.6G cycles to 18.1G, stage 0 29.5G to 27.1G.
  Then `webs` once where `split_slots` splits nothing (its webs give
  `raw_slots` too), and one `demands` for `raw_refs` and `live_in`, which
  `reps_of` takes rather than finds again: 17.0G, and 26.0G.
- **Next, by self time** (frame pointers, after the above): the front
  end's register words 37% (its generic tables, `table.fx`, some 7%:
  `bucket-of`, `table-entry`, `table-ref`, `bucket-find`, each a call
  and a closure's); the heap 16%; malloc and free 10%; the compiler 9%
  (each procedure's own `webs` twice, in `split_slots` and `raw_slots`,
  and `demands` some six times: since done once and three times);
  call-outs 6%; hashing 5%; the Rust
  checker 5%. The front end as native code, not register code, is the
  largest lead; its tables in line, a smaller one.
- ~~**The front end native**~~ (the user's, 2026-10-24): checked in the
  native convention where Rust compiles native code
  (CLAUDES_CHOICES.md, "The front end in the native convention"), and
  `reps_of`'s successors found once: loading 17.9G cycles to 16.8G,
  stage 0 27.0G to 26.1G (pinned, a busier machine than the figures
  above). Compiling the front end natively is now in every run, about
  2.9G cycles.
- ~~**Its native code kept in the cache**~~ (the user's, 2026-10-24): the
  front end as its first run left it, what `%run-front-end` gave and all
  it reaches, its native code as ordinary bloblets named in a list and
  made code again on reading (`Heap::copy_graph_with`), the native
  adapter's code shared, and the call-outs' table kept with it, given
  back to a machine that has numbered none of its own
  (CLAUDES_CHOICES.md, "The front end's native code kept"). Later runs
  neither check, compile nor run the front end. On the arm64 Mac: a
  6-line program 0.55 s to 0.15 s (2.5G cycles to 0.69G); stage 0 2.76 s
  to 2.42 s (59.8G instructions to 50.5G). Not yet measured on x86_64.
  **Next**: the native compiler faster (some 580K cycles a procedure),
  which serves kayak's compile too.
- **The runtime's share, measured** (2026-10-24, kayak `abecd81`,
  pinned): stage 0 22.0G cycles. Collections are not it: 228 minor
  (426 ms) and 3 major (90 ms) of a 9.3 s run (`FIXPT_GC_SUMMARY`, now
  for `fixpt run` too), 244M words allocated, 13% surviving a minor; a
  nursery of 2M to 8M words changes nothing (about 1%). The rest of the
  heap's 18% is objects read from Rust. Native code calls out about 18M
  times a run: `char-whitespace?` 3.0M, `%symbol-hash` 2.7M,
  `%fx26-string<?` 2.3M, `%fx26-char-in?` 1.3M, `string-append` 1.25M,
  `string` 1.0M, unbox 0.8M, `char->integer` 0.8M, a closure of any size
  0.6M. The dispatch (`direct::callout`) is 5.5% of the run, about 65
  cycles a call before the primitive; `collection_due`'s `f64`
  thresholds some 13% of that. Made quiet (`never_collects`), the
  non-allocating ones (`char-whitespace?`, `%fx26-char-in?`, `set-car!`,
  `set-cdr!`) cost the same: tried and not kept. Leads: those five in
  line, in both compilers (`pure_fast`, `dq-pure-fast`: `char->integer`,
  `char-whitespace?` for ASCII, `%symbol-hash` a field, `string<?` and
  `char-in?` loops as `string=?`'s), some 10M call-outs; the dispatch
  cheaper (integer thresholds, no vector for a primitive's arguments);
  who mallocs, still unseen (glibc unwinds by neither frame pointers nor
  DWARF here).
- ~~**Those leads taken**~~ (the user's, 2026-10-24): the five in line
  (CLAUDES_CHOICES.md, "Characters, symbols and strings read in line"),
  stage 0 22.2G cycles to 21.1G; the dispatch's vector and floats gone,
  some 0.5%; and who mallocs, by a sampling allocator
  (`FIXPT_ALLOC_PROFILE`, `docs/performance.md`), whose first two finds
  are fixed: stage 0 20.6G, loading 11.9G. **Next**, by its report on
  loading (10.3M allocations): `Datum::clone` 0.65M (88 MB), `reps::webs`
  0.55M, the Rust checker's `cyclic::walk` 0.44M and `Exp::clone` 0.4M,
  `procedure_x64` 0.36M, `ty_kids` 0.34M, the reader's `read_atom`
  0.3M; strings between Rust and the heap (`string_points_into`,
  `String::from_iter`) some 0.8M more.
- ~~**Loading's allocations**~~ (the user's, 2026-10-24): 10.3M to 5.8M
  (CLAUDES_CHOICES.md, "Fewer of Rust's allocations loading"): loading
  11.97G cycles to 11.26G, stage 0 20.65G to 19.4G. **Left**, by the
  profile (`FIXPT_ALLOC_DEPTH`, each function where first met): the
  reader's `read_atom` (unescaped atoms now slices; the rest) and its
  lists' growth; each form read twice by the Rust reader, once to find
  its loads (`syn::supply_loaded_in`) and again for its syntax (a text
  test to skip the first cannot know the forms that load implicitly,
  `spawn`, `send`, `self` among them: tried, and wrong); `Lowerer::go`'s
  strings; `Datum::clone` in `top_defining` and `record` (a form kept
  twice; an `Rc` would share it); `Ty::clone` in `regions_walk` and
  `knot_in`; `param_sels`' set. Who mallocs is not
  seen (glibc has no frame pointers): a DWARF call graph would say.
- ~~**Loading, by `perf` again**~~ (the user's "keep going", 2026-10-24):
  the reader lowered only for an eager reader, and an instruction's
  index by binary search in the native compilers, not a linear search
  for each (CLAUDES_CHOICES.md, "Loading: the reader lowered only when
  wanted"); and the checker's whole copies of forms (`top_defining`'s
  two now one `Rc`). Loading 11.25G cycles to 10.18G, stage 0 19.16G to
  18.21G. **Left**, by self time: the front end's native code some 39%;
  the heap's collections some 12% (5 majors, 136 ms, copying the live
  data again as it grows, a major copying 5.0M words to free 1.4M; 133
  minors, 229 ms, each scanning the code area and regions whole, 1.5M
  words, some 0.4 ms); the native compiler 7.5% (`demands` a fixpoint
  of every instruction, op names matched as strings, each pass);
  hashing some 4.5%, SipHash, over many maps.
- ~~**The heap's growth, every space counted**~~ (the user's, 2026-10-24):
  a major collection's budget twice the peak live, across the old space,
  the code area, the reaps and the cellular machines' code, which no
  longer forces majors of its own (CLAUDES_CHOICES.md, "The major
  collections' budget"): loading 10.30G cycles to 10.04G, stage 0 18.32G
  to 18.0G. **Left**: the minors, 135 loading (240 ms), each scanning
  the code area and regions whole (1.5M words): stores into them
  remembered, or code made since the last minor alone scanned.
- ~~**The code area scanned by its cards**~~ (the user's, 2026-10-25):
  the Rust barrier marks the code area's cards as the machines' already
  did, and a minor traces only the fields on its dirty cards, finding
  the objects there by a sorted list of their starts: loading's minors
  237 ms to 174 ms, its cycles 9.82G to 9.57G. **Left**: the regions,
  still scanned whole (none live when loading); machine code fills what
  it allocates there without marking cards.
- ~~**Self tail calls lost one form at a time**~~ (the user's "go for
  it", 2026-10-25, from a profile of stage 0's native code, 55% of it): a
  definition `fixpt run` or the REPL compiles on its own, in a thunk
  (`native_define`), had register code with no fast version, so its tail
  calls of itself went through the global, a frame torn down and made
  again each time round: `find-bind` alone was 16% of stage 0, some 40%
  of it that call. The lambda named for the definition is now its own
  (`compile-defining!`), whose global the driver writes once after, as a
  definition compiled whole is: a loop behind `global-guard`. Stage 0
  17.62G cycles to 16.70G (pinned, two runs each), loading unchanged
  (9.6G), output the
  same. **Left** in `find-bind`'s loop, its fast version: the list and
  name stored to frame slots and read again each time round (not a
  leaf: `string=?`'s slow path calls out); a frame map word stored before
  each `string=?`, which only the slow path reads; `string=?`'s loop a
  character at a time.
- **Measured now against kayak `d5840ee`** (C176, kayak's index of its
  checker's bindings, after the Fixpt team's proposal; the user's word,
  2026-10-25): stage 0 24.65G cycles at its parent to 19.4G, L2 misses
  0.62G to 0.12G; `find-bind` gone from the profile. Loading is 12.4G of
  it, 64%. And the kernel's share, which `cycles:u` had not shown: 1.4G
  in loading, page faults.
- ~~**The heap in huge pages**~~ (2026-10-25; `docs/performance.md`, "The
  heap in huge pages"): stage 0 21.2G cycles (user and kernel) to 20.0G.
  **Left**: the kept front end's image read and copied (`image::load`,
  16% of the faults left); the cellular code space's copying collection.

## 131. `type-at`: a primitive or a syscall (Heist's request, 2026-10-26)

`type-at` landed as a primitive (`DONE.md` §131). Its type fits a
syscall's (strings, an `int`, `io` effects), but only a runtime's own code
may declare one (§127). The editor is not a runtime, and `--syscalls` on
it would admit any syscall. A third way: a module built in, which may
declare, whose `define-optional-syscall type-at "fx26:type-at/1"` a
program imports. The editor would need no `--syscalls`, and a runtime
without a checker (kayak's, until it has one) answers `syscall-available?`
with `#f` instead of lacking a primitive. For the user to decide.

## 133. A module file's item using an included value compiles apart (found 2026-10-27)

Found while fixing Heist's problem D (`DONE.md` §135): in a module *file*
with `(include m)`, an item whose value uses one of `m`'s values, `(define
z (subr … ) mk)` or `(define z (lambda () (mk)))`, is compiled to different
words by the compiler written in FX-26 than by the Rust one (`tests/
rust_compiler.rs`: "99 fields and 98"), though it runs alike. The same
module as an expression, `(module (include m) …)`, compiles the same, and
so does a file item that only names an included type. Each item's value is
`(with %include …)` there (`with_includes`, `in-includes`), so likely the
FX-26 side keys its facts for that `with` differently in a file (its
identity, `(start end k)`, or the `%include` item's place after the item
that says the file). Repro: a file `(include (load-module "c.fx"))
(define z (subr (alloc @heap) () (ref int @heap)) mk)`, `c.fx` defining
`mk`; loaded by a program in `programs/modules`.

**Done (2026-12-12; the user's, "address all actual bug in FX26 wrt fx26
language"):** not the facts' keys, which agree. A module read from a file
has, as its first item, the item that says so (`loaded-mark`, its kind
the file's base), so the compiler written in FX-26 found no `%include` as
the first item (`c-included-names`) and took none of the included names:
each item's `(with %include …)` compiled as any `with`, loading the
value it names into a slot of its own, where the Rust compiler binds the
names once, after `%include`. Both ran alike. Now that item is read past
(`compile.fx`); `compile-plan.fx` uses the same. Test:
`modules/included-item-main.fx`, its module `module-files/included-item.fx` (14; `rust_compiler.rs`'s
`every_test_program_compiles_the_same`, which compared 123 fields and 122
before).

## 134. `load-typeof` and `load-input-typeof`: a file's value's type (2026-10-27)

Beside `load-moduleof` and `load-input-moduleof` (`DONE.md` §136), which
give the signature of an *instance*, applying a file of parameters' maker
and promising a module: the type of the file's *value*, given only the
arguments written, nothing applied for them, any type. Wanted for a maker
itself as a parameter, `(poly ((ed region) (world effect)) (subr (alloc
ed) () (moduleof …)))`, so that a functor can make instances of its own
(a scheduler per editor window, say); for a file whose value is one
procedure; and for a file of data whose type is not named elsewhere. No
client needs one yet (the user, 2026-10-27: noted for when one does). The
same walk as `type_made` and `check-read-made.fx`'s, without the
application of a procedure of no parameters and the check for a module.

## 138. Checking a program of module makers is slow (Heist's, 2026-10-28)

Heist's editor as makers (`load-input` files, each a `lambda` around a
`module`, each typed by `load-input-moduleof` of every file before it)
checks in 13 s, where the same files as globals check in under one: each
file's parameters' types hold every file before it, so the types grow as
the square of the files (`fixpt check` prints 3.2 MB of them), and its
start-up is 6.0 s against 2.9 s. Wanted: a parameter's type
`load-input-moduleof` gives kept by reference to the file's module type,
not expanded where each later file names it; or the walk over it made
once per file.

**Measured again 2026-10-28** (`f8bba29d`..`c29f1974`, the snapshot of
Heist's 14 makers): `fixpt check` 3.2 s (the Rust checker 1.23 s, the
FX-26 one 1.90 s), 13 s before; it prints 11 MB, `m-process`'s line 4 MB: no type from another file is
named by it (no `(select m-buffer …)` in `m-process`'s), so each is
written out where each later file has it. Both printers naming a type
the same as a global module's description by its `select` would make
the lines short; the Rust checker's interning (§141, item 3) the
checking.

**Printing done 2026-10-28** (the user's: "printing expensive types by
their select when possible"): both printers name a type of the structure
of a description of a module bound in scope by its `select`, after the
names they had (the printed type's own, then `define-type`'s), the
earliest bound module first (`module_selects`, `k-selects-gather!`); not
a description's own body in a `moduleof`, which of the module printed
would name it by itself, nor the global whose line is printed. Heist's
14 makers: 11 MB printed to 149 KB, `m-process`'s line 4 MB to 15 KB;
`fixpt check` 3.21 s to 1.74 s. (`fixpt check` reads no `.fasl`s; a
first run after a build, which compiles the front end again for its
cache, about 3 s, had looked like their cost.) **Left**: the checking
itself, 1.7 s where the same files as globals check in under one.


Seen again (2026-11-12): `fixpt eval` of a program that loads
`fx26:parser-top.fx` (`load-module`) ran over ten minutes in a release
build, all in the Rust checker (`same_ty` 24%, `Ty::clone` 15%,
`abbreviation` 10%, the rest the allocator), and was stopped.
## 139. A module's static part as a kind (the user's, 2026-10-28)

A `moduleof` type is, by Harper, Mitchell and Moggi's phase distinction
(POPL 1990), a record of kinds (its abstract types and descriptions) and a
record of values typed over it. FX keeps modules first-class and makes
types depend on one only through a name's `select` (Sheldon and Gifford's
static dependent types), since a module chosen at run time has no static
part to lift. Where a module is used second-class, as a `module-parameters`
binder is (a name, fixed at load), its static part could be a kind binder
instead: a functor a `plambda` over a signature's kinds, types naming its
components directly, not `select`ing through a value. Worth weighing for
what it would cost checking: Heist's start-up is mostly the checker's work
on calls of included names (DONE §147).

## 140. FX-26 heap images: `dump-heap` with an entry procedure (the user's, 2026-10-28)

`fixpt dump-heap` and `fixpt build` are Scheme-only (`fixpt-cli/src/main.rs`,
"Scheme-only for now"). The image layer is not: the FX-26 front end's cache
is an image already (`save_front_end`, `save_native_front_end` in
`fixpt-fx26/src/session.rs`). Larceny's answers (`~/Dev/LangPlay/accomplice`):
- **An entry procedure, not a continuation.** `(dump-heap file proc)`
  (`src/Lib/Common/dump.sch`) roots the image at a closure that sets
  `command-line-arguments`, runs `add-init-procedure!`'s procedures, then
  calls `(proc argv)`; `reset-all-hashtables!` first. On load, every root
  but `G_STARTUP` and `G_CALLOUTS` is cleared (`src/Rts/Sys/gc.c:130`) and a
  fresh stack made: no frame survives, so the return addresses of
  "Return addresses as addresses, for images" are not needed for this.
- **Code a segment of its own** (`memmgr.c`, `dump_stopcopy_system`: the
  code space as `TEXT_SEGMENT`), its call-outs a root.
- **The generic dumper** (`lib/Experimental/scheme-dump-heap.sch`) walks
  from the two roots alone, by `sro` and `peek-bytes`, allocating nothing.
  Not for FX-26: `sro`'s vector of every object has no type, and reading
  memory by address under a moving collector is not FX-26's to do. Its
  idea, an image of what the entry reaches, is `Heap::copy_graph_from`,
  which `save_front_end` uses; and fixpt knows which words are code
  (`code_part`), where Larceny's guesses by address and pattern.

Wanted: a primitive `(dump-heap path main)`, `main` taking the arguments'
vector, done in Rust as `save_native_front_end` is with `main` its root;
`run-image` calling it on the machine named in the image; `fixpt dump-heap`
and `fixpt build` for FX-26 naming the entry global. To decide: a dump while
a region is open (refuse only if `main` reaches into one); init procedures
(reopening ports); which machines' code an image may carry.

**Or `.fasl` files first?** (the user's question, 2026-10-28). PLAN §3 says a
`.fasl` is an image whose root is a thunk, which holds for Scheme. An FX-26
unit's is more: its interface (the checker's types, generative types keyed
across files), its globals linked by name, not copied, and a stamp to know
it stale (`docs/research/separate-compilation.md`, §2.2–2.7, stages 3–4).
An image saves a finished program's checking and compiling at every start
(Heist's editor: about 4 s, DONE §147); a `.fasl` saves it for each file
unchanged, while the program still changes, and is the larger design.

## 141. `.fasl` files: what is left (the user's, 2026-10-28)

Module files have them (DONE §156; `docs/research/fasl.md`,
"Implemented"). Left:
- ~~**Top-level files**~~ (DONE §157). Left: a definition that uses a
  load's hidden global (as the processes library's forms do) kept too;
  the facts a declaration does not give either checker (a known lambda's,
  the compiler's for making a call in line), whose absence only slows;
  and `compile-file` of kayak's compiler, 10 s, faster.
- **Native code in the `.fasl`** (decision 2's default): a relocation
  table from both native compilers for the call-outs (numbered by each
  machine as it compiles) and the calls between code bloblets, so that
  loading compiles nothing.
- **A cutoff by interface**: a file whose loads changed only in their
  bodies kept fresh, which needs what its code folded and inlined of them
  recorded (the guards count writes, so would pass).
- **`fixpt check` reading them**, and the evaluator and the lowering
  (which keep no compiled code) at least checking from them.
- **Size**: the 800-definition module's `.fasl` is 840 KB, most of it
  words and their register twins; a twin could be made again at load.

What is left of a `.fasl`'s load cost (the user's, 2026-10-28): Heist's
start-up through `eldoc.fx` is 1.52 s from `.fasl`s, 4.50 s from source,
most of it the checker written in FX-26 checking the program's calls of
the makers (`docs/research/fasl.md`). In order:
1. ~~**Recursive types printed canonically in both checkers**~~ (done,
   2026-10-28: minimized by partition refinement where printed). A type's
   cycle minimized when it is printed and numbered from its root, so that
   what is printed does not depend on how the type was written or built
   (the user's: a type is a semantic object, printed as one). What makes
   item 2 safe for the tests comparing the two checkers' prints; outputs
   showing a type unrolled (`recursive/unfold.fx`'s `s2`) change.
2. ~~**Recursive types interned by minimization**~~ (done, 2026-10-28,
   for what a substitution makes, and module types too: Heist's start-up
   through `eldoc.fx` 1.51 s to 1.25 s from `.fasl`s, 4.53 s to 3.95 s
   from source; a recursive type read from source is not yet) in the checker written in
   FX-26: when a `mu` or recursive binding's cycle closes, the cycle
   minimized (partition refinement), given a canonical form, and looked up
   in a table of cyclic types, so that equal recursive types are one node.
   Now each `mu` read is a node of its own (a link, not internable), and
   comparing two equal ones is coinductive (`k-strail-in?`).
3. **Interning in the Rust checker**, which has none: next (the user's,
   2026-10-28: it had been put off too long). Its costs have shown twice,
   in the substitution a `.fasl`'s families made the Rust checker do, which
   a memo of applications only works around. As the FX-26 checker's: by
   parts (`k-ty-new`), a substitution's cycles by their minimal form, the
   same exceptions (`->*` marks, standard bindings, recursive bindings),
   so that both print alike.
4. ~~**The factoring's test of closedness scoped**~~ (done, 2026-10-28,
   the user's design): a subterm that names what is bound outside it (a
   maker's parameter's `select`, a module's description, a `poly`'s
   variable) is a family, `(dlambda ((%fasl-p1 type) …) T)`, applied to
   them, each parameter's kind by its place; effects too, by
   `define-effect` or a family. Applications memoized by the function and
   what it is given, in both checkers (`fun_apps`, `k-applied`), and the
   Rust parser no longer prints a family's body at each application. The
   interface text of `frame.fx` 38 KB to 13 KB, `base.fx` 39 KB to 25 KB,
   `process.fx` 15 KB to 5.5 KB; Heist's start-up 0.52 s to 0.50 s.
   Without the memos the families cost more than the text saved.
5. **Factoring for plain module files' and programs' `.fasl`s**, not only
   makers'; a program's abbreviations top-level `%fasl:` types, which both
   printers must then skip. A program's `.fasl` now names types by the
   earlier files' abbreviations too, each kept one level deep (s7st's
   `expand.fasl` 111 MB to 0.9 MB, its fourteen 4.1 MB, its start-up
   1.07 s against 3.92 s from
   source), so what is left to factor is what no abbreviation names.
6. **Substituting a call's arguments into a dependent maker's type**
   (`k-subst-memo`, about 10%): what is left after 2 and 4; whether the
   memo can last across calls of the same maker. Partly done (2026-10-28):
   a module type's parts are substituted in one substitution, one memo
   and one interning walk (`k-subst-all`), not one each, so a recursive
   type they share is copied once (Heist's start-up through `eldoc.fx`
   1.25 s to 0.77 s from `.fasl`s, 3.95 s to 3.65 s from source; s7st
   unchanged).
7. **The interning tables** (`k-ty-new`, `bucket-find`, `rehash-*`, some
   15-20%): their hashing and growth, and whether the budget and reset
   churn them.
8. **Collections** (about 10%): what these checks allocate.
9. **Reading the images** (about 3%): a mapping of the file, not a read
   and a copy, as for the front end's cache.
11. ~~**Native code kept in a `.fasl`**~~ (done, 2026-10-28), as
   `docs/research/fasl.md` decided (item 2), where the first version kept
   cellular words only and compiled them natively at every load. Native
   code's call-outs are fields now, a tagged immediate (`Value::callout`),
   which every image carries encoded and a loader's machine numbers
   (`fixpt_heap::CalloutMap`); its globals were fields already. Heist's
   editor through `eldoc.fx` 0.59 s to 0.52 s. A `.fasl` of words alone
   kept as an option (`compile-file --cellular`, the user's): 3.2 MB to
   native's 6.0 MB, 0.58 s.
12. ~~**Guards test a definition's stamp, not a count of writes**~~ (done,
   2026-10-28, the user's choice): a global's cell holds its definition's
   stamp (`Fx26Session::definition_stamps`), the same in every session for
   the same definition, so that code a `.fasl` keeps finds its guards hold
   where they did, and fail where a definition changed at the same type
   (which a count, 1 in both sessions, did not tell; the `.fasl`s of
   programs had counted every earlier global on by 2^40 so that none
   held). s7st's `vec5e5` from native `.fasl`s 93 ms to 77 ms. Not done:
   a REPL's `,compile-file` after a `set!` keeps a guard of the count
   after it, which another session could meet. (`map2e5` from either kind
   of `.fasl`, 250 ms against 229 ms from source over 3 runs, is when the
   major collections fall, not the code: a load from `.fasl`s makes far
   less garbage, 140 M words against 305 M, so its budget runs out inside
   the timed runs; over 20 runs 220 ms against 215-227 ms.)
10. ~~**The module files built in given `.fasl`s**~~ (done, 2026-10-28):
   in the cache directory, written by the first run that loads one
   (`fasl::path_for_load`, `Fx26Session::cache_built_ins`). Heist's
   editor loads `fx26:eager-reader.fx` and `fx26:table.fx`, checked from
   source each start before: 0.77 s to 0.59 s.

## 160. Images mapped, not read (the user's, 2026-10-28)

Where an image's load goes now (an empty FX-26 program 145 ms to 54 ms,
DONE §158, §159 and the first step below): the front end's cache and a
`.fasl` mapped (`fixpt_heap::Mapped`), not read; the heap's words written
straight from the image's bytes; and the native front end spliced into
the session's heap (`Heap::splice_image`: its words past the old space's
top, each code part's past that part's, every reference moved by one walk
by objects, its interned symbols the session's), not loaded into a heap of
its own and copied as a graph. `FIXPT_IMAGE_COPY=1` copies as before.
Then item 1 below, done (2026-10-28): the first heap a process makes is at
a fixed address (`FIXED_BASE`, 16 TiB; `MAP_FIXED_NOREPLACE`, a hint on
macOS), and every image (format 9) is made for it, whatever heap it is made
of: its references addresses there, with the words a load there must still
write (`image::Parts::fixups`: each call-out, which a machine numbers in
the order it meets them, and each reference to an interned symbol, which
may be the session's). The front end's splice is in place when the
session's heap is there with nothing in its old space and its code parts
holding at most what the image's start with (the shared stub, made first
in both): the words copied and only the fixups written (42,516 of 2.6 M),
the image's adapter the session's. Elsewhere, and under
`FIXPT_IMAGE_RELOCATE=1`, the walk. An empty program 55 ms to 50.5 ms.
Left, in order:
1. ~~**The heap at a fixed address**~~ (above). Not enough for item 4:
   the image's words are in semispace 0, from-space at the next major
   collection, which copies them all and rewrites every code field that
   refers to them (cells, constants, closures). Through the code area's
   shared mapping that is harmless; through item 4's two private mappings
   of the file, the collector's writes would reach only the heap's view,
   and the code would run on with the old addresses (the user's
   misgiving, 2026-10-28). So §161's static area, cells and all, comes
   before item 4, not after.
2. **A section table and page-aligned sections** (`dump`, `embed_into`):
   code, immutable data, mutable static data (§161), at first all but
   code mutable.
3. **No writes in place first** (measured 2026-10-28: the front end's
   fixups write 2,918 of its 5,164 pages, which a mapping would copy):
   - ~~**Call-outs**~~ (done, 2026-10-28, the user's: 15,342 writes, on
     1,623 pages, all code): a call-out's field is the call-out itself,
     encoded, the same in every machine (`callout_field`), which the
     call-out routine decodes; the machine's table holds its own ten, and
     a compile's sites only while it goes on. So nothing is renumbered at
     a load, and the table no longer grows by every call-out site ever
     compiled (63,412 entries after the front end, for 369 call-outs;
     `CalloutMap` gone). Stage 0: 0.2% more instructions, the same cycles.
   - **References to the session's symbols** (5,279 of 27,174 symbol
     references, on 1,962 pages): turned the other way, the session's own
     made the image's. The session's 758 symbols are in the nursery when
     the front end is read: each made to forward to the image's of its
     name (its global slot given to that one), and the nursery collected,
     which the forwarding moves every reference to; the symbol table's
     entries the image's.
4. **The sections mapped**, after §161 (above). The static area's two
   halves done (2026-10-29): spliced in place, from the cache's file
   (`Heap::splice_image_from`, `Words::map_from`), privately, the mutable
   half writable (a page a collection writes is the process's own), the
   immutable half read-only once the splice is done, `dump_static` padding
   it to a page's end. `FIXPT_IMAGE_NO_MAP=1` copies as before. An empty
   program 48.0 ms to 47.6 ms, release: the copy was little of it, and the
   pages are read anyway as the crossing map and the symbol index are made.
   The splice's 13 ms now: the code copied, 12.6 MB, 9 ms; the symbol
   index, 3 ms; the crossing map, 0.6 ms. The code's done too
   (2026-10-29, Linux): each of the code area's two views mapped from the
   file, privately, read+execute where it runs and read-only where the
   heap reads it (`ExecView::map_from`), each code part padded to a page's
   end; a collection writes a field only if what it refers to moved, so
   nothing writes the image's code (none of what it refers to moves), and
   the views agree. An empty program 48.4 ms to 36.2 ms, release; page
   faults 5,045 to 2,282, kernel instructions 48.6 M to 16.7 M. Kayak's
   stage 0 the same (cycles; 0.15% more instructions, the collector's
   compare). macOS copies the code still: an executable mapping of a file
   may want it signed there; to try on the Mac, and the static area's
   mapping with it, which nothing has run there yet. The symbol index
   made lazily too (2026-10-29): an image spliced into a heap of no
   symbols has its symbols' names neither read nor hashed at the load,
   but kept by their hashes (`image_symbols`, the symbol's own field) and
   looked up when first asked for (`intern`, `interned`), compared in
   place (`string_is`); and the immutable half given no crossing map,
   which only a dirty card's scan reads. An empty program 36.0 ms to
   33.5 ms, release; 8% fewer instructions. And no fixup visited where
   nothing of the heap's stands for the image's (each is then where it was
   made for): 32.5 ms. The splice is 3 ms now, of 13 when this item began.
   Left: the code parts' starts, walked at the load (0.6 ms, every code
   page's headers), which the image could carry, or a sweep and a minor
   collection find lazily in the part's fixed start; but jitdebug's
   registration of each cached code object (`note_cached_code`, 7 ms of
   the start, the user's to decide) touches those pages anyway.
   The interned symbols and their names laid out first in the immutable
   half (`image_split_static`, the user's, 2026-10-29): the front end's
   6,011 were on 1,604 of its 1,924 pages, and are on about 153. Measured,
   51 page faults fewer and about 0.2 ms, not the 1,400 hoped: Linux maps
   a file's pages around a fault (up to 16), so the scattered ones cost
   some hundred faults, not one each. Not done yet (the user's: not yet):
   the image carrying its sorted table of symbols by hash, so that the
   splice reads none of the symbols at the load.
5. **`.fasl`s** as segments of the same kind (§141 item 9), and
   `fixpt build`'s executables. A module's (and a `load-input` file's)
   done (2026-10-29): spliced into the session's heap
   (`Heap::splice_image`), not read into a heap of its own and copied in
   as a graph; `FIXPT_IMAGE_COPY=1` copies as before. Its links known
   before the splice: the globals it names are in its header now
   (`global NAME`, the image's placeholder `(0 . i)` the `i`th), not
   strings in its image, which the splice could not read first (format
   `fixpt-fasl 2`). Not mapped: a session's heap holds something by
   then, so the image is copied and walked, not put where it was made
   for. Heist's combo (19 `.fasl`s, 6.7 MB of images, which took 8.8 ms
   to read and 7.6 ms to copy), release: 121.5 ms to 107 ms. It found a
   bug of the splice's: what stands for an image's object was found by
   its address alone, and a symbol of no suffix is pointed at one past its
   fields, where the next object is; a pair just after a symbol this heap
   had was taken for it (`a_pair_just_after_a_symbol_stays_a_pair`). The
   front end's cache, its symbols laid out first, never met it. Left: a
   program's `.fasl` (`program_fasl`, `run_program_def`), read whole and
   copied a group of definitions at a time, each linked to the globals
   made before it as it runs; and making `.fasl`s mappable, which wants
   them made for where they will go.
   A program's `.fasl` measured (2026-10-29), Kayak's compiler (`kfx.fx`,
   888 definitions, 19 MB), release, on a one-file unit: 3.27 s from
   source, 0.58 s from the `.fasl`, of which its definitions 350 ms:
   stamps 107 (printing each type, `show_ty`), the FX-26 checker 134 (60
   reading the definition's text, 75 checking), the Rust checker 29,
   `fasl_defined` 19 (a linear search a definition), linking and copying
   55, and reading the image 18 before. Done: the stamp digests the type
   by structure (`Checker::ty_digest`), 582 to 496 ms; a definition
   checked as `(define name T %fasl-value)`, `T` once, 496 to 461 ms.
   `fasl_defined` (2026-10-30): no search (the definition just recorded
   is the last), but its form copied for each name of a group; copied
   once, 19 ms to 9, the copy its run from source makes too (to share
   the program's forms, `run_forms` would hold them in `Rc`s). The splice
   (2026-10-30): the image spliced once, before the program runs, linked
   already (`splice_program`): each global named that is here, that one;
   each the file defines, made ahead by the compiler written in FX-26
   (`compile-adopt-globals!`), and taken by the next global made for its
   name (`c-push-global`), whichever definition makes it, so that a
   definition run from its source fills it too. A global made after for
   one of those names (defined again at another type) is said
   (`compile-adopt-broken?`, asked after a form from the source ran), and
   the definitions from there run from their source. A definition in
   the native convention the native compiler declines keeps the global it
   made for its cellular code now, not a second (`native_define`): one
   global a definition. 460 ms to 370 ms, release; 759 majors, one
   before each group, give the same. Left: the checks themselves, which
   a `.fasl` of types already resolved, or bindings taken without
   checking (its build, source and uses' types verified already), would
   leave: the user's to decide.
`FIXPT_IMAGE_VERIFY=1` (to add) to check an image this executable wrote
as `--heap` files are (§159).

## 161. A static area for mapped images (the user's, 2026-10-28)

Steps 1 and 2 done (2026-10-29): the heap has a static area (`STATIC_BASE`,
past the nursery, before the code area: a closure whose code field is at
or past the code area's native part is taken for native code), whose
objects the copier leaves where they are; a major collection scans it whole
as roots, a minor one its dirty cards (the crossing map knows it; the Rust
barrier covers it, native code marks every store's card already); `verify`
and images know it (a `STATIC_MUTABLE` section). The front end's cache is
dumped with its old space as the image's static area (`dump_static`), and
spliced into the session's: a major collection no longer copies it (stage
0: majors copy 16.3 M words, not 17.8 M; slower for now, 125 ms against
113, since all of it is scanned). Next, in order:
3. ~~The front end's image read into the heap before the runtime and the
   prelude intern anything~~ (done, 2026-10-29, the user's): their
   symbols are the image's, and the splice in place writes nothing of the
   image (27,174 fixups, none written; each symbol's slot the same). An
   empty program 50.6 ms to 49.1 ms.
4. ~~What has no mutable fields in a half of its own, never scanned~~
   (done, 2026-10-29, the user's): by kind (`Kind::settable`, from the
   type: whether a field may come to refer to what moves), or by an
   object's frozen fields. Immutable: strings and what has no fields,
   symbols, sums, products, register code, cellular and native closures.
   The front end: 7.9 MB of its 8.5 MB in the immutable half. Its code is
   never swept (`Part::fixed`): that half, unscanned, may be all that
   refers to it. The write barrier is now by generation (the user's,
   Larceny's `gen_no`): a byte for each 2^27-word chunk (`GEN`; 0 the
   nursery, 1 the old space, 127 what never moves, a flag for the
   immutable half), the place's tested first; an immutable place refusing
   what may move, in every build. Stage 0: majors 125 ms to 119 ms,
   instructions 0.4% more, cycles the same.
5. ~~The remembered set for the mutable part, seeded by the image (below),
   in place of scanning it whole~~ (2026-11-12): what the barrier's
   "something of the old space into what never moves" case is for
   (`older_to_younger`). Done with the code area made a generation of its
   own (§252, "Then"). Left: native code's barrier by the table too
   (`gen_table_address`, biased as the card table's), which marks every
   store's card in the first table meanwhile, sorted at the next minor.
6. Global cells in the static area.

What the collector does with what §160 maps, the user's design:
- **Before §160 item 4** (2026-10-28): code mapped privately from a file
  must refer only to what never moves, or the collector's rewrites of its
  fields never reach the view it runs from.
- **Global cells** too: a code field (`Field::Cell`) points at a global's
  cell, which today is an ordinary bloblet (`push_global`, the runtime's
  `%fx26` globals), moved at promotion and at every major collection, its
  referrers rewritten each time. Static (an image's) or in a space of
  their own that never moves (a session's), a code field linked to one is
  written once, when a `.fasl` is linked: then fine on code pages if both
  views get it before the code runs, at the cost of copying those pages,
  or on pages of their own (a constant vector, a link table) to keep the
  code's clean.
- **Static objects never move**, nor are copied: a forwarding pointer
  cannot be written over a read-only header, and the static objects that
  refer to one could not be made to refer to its copy. The copier's test
  for an address in the static region, as for the code area.
- **What is static refers only to what is static**, but through mutable
  static objects (a global's cell), which may refer to anything. So a
  code bloblet of an image refers only to what never moves, and is never
  written: code's fields are written only as it is made and when what they
  refer to moves (`direct.rs`'s `Field`), and the code area's marks are
  kept apart (`mark_code`). The dumper checks this, and refuses an image
  that breaks it.
- **The immutable sections are not traced**, and a mutable object of them
  is the dumper's mistake, to fix there: such an object can never be
  copied out to be written.
- **The mutable static section is a root**: its dirty cards for a minor
  collection (the write barrier to cover its range); for a major one, a
  remembered set of its objects that refer to what moves, kept by the
  barrier (the user's). Static objects are immortal, garbage and all, and
  a weak reference to one is never cleared; a new image is what reclaims.
- **The remembered set at a load** (2026-10-29): it is the collector's,
  in memory, never in an image. What an image carries is a list to seed
  it with (in its metadata, as the fixups are): the places of its mutable
  static objects that refer to what moves, found as it is made, so that a
  load adds them without touching their pages, as a scan of the mutable
  static section would. The dumper keeps them few where it can, by putting
  what they refer to in a static space too.
- **Later** (the user's): the remembered set pruned of static objects
  that are no longer reached, by a trace through the static area now and
  then (side marks), since what nothing reaches is reached never again;
  so that static garbage does not keep the heap's alive.
- **Copies between heaps share static objects** (`copy_graph_with`,
  `copy_within`), as they share the code area's.
- **Which objects are immutable**: by the dumper, conservatively, mutable
  where it cannot tell; FX-26's types and effects know more than the
  objects' kinds (a `(stringof const)`, a closure whose captured variables
  no `set!` names), and a closure compiled to native code at its first
  call writes itself.

## 163. A deadline passed over is sometimes waited for, native (found 2026-10-28)

`processes.rs`'s `a_deadline_passed_over_is_not_waited_for` fails now and
then (1 run in 4 at 5b0d032a, alone; more under load): native, the
program sleeps out the 30 s deadline a `pselect` passed over before it
deadlocks, about 25 s, where lowered it does not. A waker left on the
deadline's event some of the time.

**Not reproduced at 03338d37 (2026-12-12; the user's, "address all actual
bug in FX26"; their advice, `rr` for what is not deterministic):** 227
runs of the test, none slept: 12 alone; 15 recorded under `rr record
--chaos`; 96 in rounds of 24 at once, under load; 80 over 40 schedule
seeds (`FIXPT_SCHED_SEED`) at time slices 3 and 7 (`FIXPT_SLICE`), so
that preemption falls at many places in a `pselect`'s `give-all` and
`undo-all`. (At a slice of 1 the test's session does not load its
prelude, "evaluation step limit exceeded": a setting no program uses.)
Changed since the report, and either may be what removed it:
fd18a6ec (2026-11-13, the scheduler fires what is due each time round,
§270) and b7396c3a (2026-12-02, a reset forgets every waker and stop that
names a task it ends). Not called fixed: no failing run was had to show
which. The test stays in the suite, failing in 10 s if it comes back;
then record it with `rr` before anything else.

## 164. A call-out's encoding in the instruction, not a field (the user's, 2026-10-28)

Since a call-out's field holds the call-out itself, encoded, the same in
every machine (`callout_field`), nothing rewrites it, so the field is an
indirection with no purpose left: the encoding could be the instruction's
immediate (x64 `mov rsi, imm64`, 10 bytes against the load and shift's
11; arm64 a `movz`/`movk` sequence), one load fewer at each call-out, no
field per site (some 15,000 in the front end), no compile's table of
sites or `callout_fields`. Both compilers in each instruction set at once,
their oracles comparing. With it, perhaps an encoding the call-out routine
tells apart in one comparison for its common cases (the decoding is 0.2%
of stage 0's instructions).

## 165. Images and `.fasl`s split into what moves and what never does (the user's, 2026-10-29)

Soon, not yet: both formats (heap images and `.fasl` files) revised so that
what is mutable and may move (heap objects, a global's cell until §161
gives cells a place of their own) is apart from what is immutable and
never moves (code, its fields once linked, immutable static data), each
part page-aligned in the file: so that they can be mapped deliberately to
pages of their own (§160 items 2 and 4, §161's sections), and perhaps
address-space tricks played with them later (the user is less sure of
those). One revision for both formats, not one each.

Step 1 done (2026-10-29), image format 11: a table of sections, each of a
kind (metadata, or a space's words) and a space (the old space, the code
area's two parts; static and mutable static named, not yet made), with
what it is (moves, written, runs), its alignment, its offset and length,
where in the heap's memory it goes and how much its space spans there,
so that a heap of more spaces (static areas, regions, more generations;
the user's: plan for a heap in many parts) is more sections. Every place
in it (a fixup, a free block) is a place in the heap's memory, whatever
section. Heap images (`dump_mappable`: the front end's cache, a session's
image) have their word sections on 16 KiB pages, and start on one in
their file (the cache's key, then the next page; `embed_into` pads the
executable); `.fasl`s are packed (`dump_packed`), since one is placed
where it was never made for, relocated and linked, so a mapping would be
copied on write throughout, and a small file reads as cheaply as it maps
(the user's: map heap images only). The front end's: 21.5 MB, 27 KB of
padding. `fixpt image info` lists the sections. Left:
- a `.fasl` read section by section into the heap it is loaded in, its
  code into the code area and its words into the heap, without a heap of
  its own and a copy of its graph;
- the static spaces' sections written and read, once §161 gives the
  runtime heap those spaces (the format names them already);
- the padding written as holes, not zeros, where the file system has them.

## 166. nextest runs `fixpt prewarm` before the tests (the user's, 2026-10-29)

After a build, every process the suite starts finds the debug `fixpt`'s
front-end caches cold, and those that start together each make them (23 s
each alone, in a debug build): three runs of the suite in a row failed the
`preempt` tests, whose programs have a minute each, at 558 CPU-minutes,
where the same code passed at 212 with the caches warm. `fixpt prewarm`
makes both caches; a setup script in `.config/nextest.toml` should run it
(the debug `fixpt`'s, after the build) before any test starts. Left beyond
that: the test binaries' own caches, which `prewarm` cannot reach (each
binary is an executable of its own), and a lock so that one process makes
a missing cache while the others wait for it.

## 167. The suite's cycle time (the user's, 2026-10-29)

The suite took 10 minutes and 239 CPU-minutes. Most sessions a test made
directly (`Fx26Session::with_backend`, not `common::session`) loaded the
front end lowered, on the bytecode VM, in a debug build: one `icells` test,
a three-line program run three ways, took 97 s alone. (The user: not
optimized test builds, which slow the build.)

1. Done: a session's front end is register code by default
   (`front_end_compiled`), on the hand register machine, read back from the
   test binary's cache (`fixpt-native` a dependency of `fixpt-fx26` now, not
   only a test's). The `icells` test: 8 s. Lowered where a test says so
   (`the_front_end_compiled_checks_alike`).
2. Done: the cache keyed by the sources and the build, not by the
   executable (`FIXPT_BUILD_HASH`, from `fixpt-fx26`'s `build.rs`: the
   sources of the eight crates that make or run the front end's image,
   `Cargo.lock`, the profile, target and features), so that every test
   binary and the CLI share one, which `fixpt prewarm` makes for all of
   them. Each test binary made its own the first time it ran before, about
   25 s, several of its tests at once.

The suite after both: 9 min 2 s (10 min 16 s), 172 CPU-minutes (239), the
tests' times summed 8,816 s (13,100), 36 tests over a minute (80); 865 of
865. Left: the long tail, which the wall time now waits on (`preempt`'s
each-machine tests, 290 s and 195 s; `process_programs_do_as_they_say_every_way`,
250 s; `register_code_runs_as_lowered_while_collecting`, 230 s;
`every_program_on_every_machine`, 205 s), each of which might be split by
machine so that nextest runs the parts at once.

3. Done (2026-10-29): the long tests split, so that nextest runs their
   parts at once: `preempt`'s by machine (a module for each); the
   compiler's every program by machine; the process programs by way, the
   native way, `attempt`'s and the monitors' by shards of their programs
   (`common::sharded!`, `common::shard`, 8, dealt round-robin); register
   code collecting at every allocation by directory, `run` and `modules`
   by shards, `run/tail-marks.fx` 3,000 rounds there, not 300,000
   (`SHORTER_WHILE_COLLECTING`: what collecting so checks a short run
   checks too; the constant space the long run is for the other tests
   check). The five tests of the native compilers share one compile of the
   bootstrap program for each kind (`common::bootstrap_compiled`: an image
   in the build's temporary directory, keyed by the sources, made by one
   test while the others wait on its lock): 98 s cold, 11 s warm, where
   each was 95 s. The suite: 3 min 0 s (7 min 18 s), 117 CPU-minutes, 958
   of 958. Longest now: `bootstrap::the_compiler_compiles_the_front_end`
   (103 s, the compile it tests), `direct`'s `control_on_native_frames`
   (97 s) and `deep_recursion_through_the_stack_cache` (85 s), the
   `fasl` and `every_program_on_*` tests (70 to 80 s);
   `modules/convention-read.fx` collecting at every allocation 63 s, all
   but 1 s its run.
4. Done (2026-11-11): `fixpt prewarm` makes it, both kinds, beside the
   front end's native half (`fixpt_fx26::bootstrap_cache`, its image in the
   cache directory, the front end's, not the build's temporary one), so
   that no test waits on it; before, it was the suite's critical path,
   130 to 170 s for each of its tests in a debug build, since a change to
   the sources (the usual case) made it cold. Was:
   the bootstrap program's shared compile (`common::bootstrap_compiled`)
   is made by the first test that wants it after each change to the
   sources, and the five tests of the native compilers wait on it: 107 to
   110 s each then, 6 to 11 s warm. Made before the tests start (`fixpt
   prewarm`, or the setup script of §166), it would leave the long tail.

## 168. The front end native on every machine that runs native code (the user's, 2026-10-29)

A cellular-convention machine's process took some 4 s to start in a debug
build, for a program that runs in a fraction of one: the cellular front
end's cache is of the front end before its run, so each process copied
it as a graph, ran the front end's top level again, and the hand register
machine assembled its register words to machine code again (in its own
code space, outside the heap, where no image reaches). The `preempt` and
`attempt` tests run each of their programs as a process on each machine:
72 of them in one test. Now the CLI's front end is native wherever native
code runs (`NATIVE_CONVENTION_AVAILABLE`), whatever the program's
convention: its cache, as its first run left it, preloaded (§161). The
program's own code is compiled natively only in the native convention
(`native_compiler`, which, set for a cellular-convention program,
crashed `fx-regs-rsjit-cellcc`: worth knowing why, some day). Not where
the compiler written in FX-26 makes each procedure's code
(`fx-regs-fxjit-nativecc`, still 4 s), nor preloaded where the program is
lowered (`rs-scheme-vm`, 0.1 s, which may never load the front end).
`FIXPT_FRONT_END_CELLULAR=1` for the cellular front end, as before.
Trivial programs, debug: 4.0–4.6 s to 0.65–1.15 s on the cellular machines.
Left: library sessions (`Fx26Session::with_backend`, the tests') still
take the cellular front end (§167). Done (2026-11-11, §252): native by
default wherever the native convention runs and its cache can be read
(`session::native_front_end_default`); made only by a session whose
`adapt` compiles (`makes_native_front_end`, the CLI's). The debug suite
453 s to 310 s.

## 169. The caches' life a day, not a month (the user's, 2026-10-29)

Done: caches unused for a day are removed (`CACHE_LIFE`), and the
front-end caches past the eight most recently used (`CACHE_MOST`), by
whatever writes a front-end cache (`sweep_cache`): a process of the CLI, a
test's session, `fixpt prewarm`, so when a build is new. A month had kept
229 front-end caches, 4.4 GB, each test binary's of each build; 173 MB
after.

## 170. `scripts/image-check`, the checks of images for each step (the user's, 2026-10-29)

For each step to images mapped (§160 item 4 on), in place of the suite,
which waits for the series' end (then `git bisect run
scripts/image-check` if it fails): the heap crate's tests, the caches'
tests, and each program of `tests/programs/run` evaluated on
`fx-regs-rsjit-nativecc` and `fx-cells-rsjit-cellcc` with the front end's
image in place, moved and copied, and checked lowered (`rs-scheme-vm
check`, the image read after the runtime's symbols), each against the
cellular front end's run. 1.5 minutes warm. Writing it found:
- `FIXPT_IMAGE_RELOCATE=1` moved nothing: the front end's image is its
  static area's, which a fresh heap's empty static area takes where it was
  made for, so the walk mapped every reference to itself. It puts each part
  a card further now.
- `fixpt run` of a program whose `.fasl` is cached runs no front end; the
  script turns `.fasl`s off.
- A bug since §161's step 4, met since §168 (`rs-scheme-vm check`
  panicked): a splice was in place, its fixups alone written, where the
  immutable half went aside into the mutable half (the heap's own symbols
  made already, its old space empty), so the words moved kept the image's
  references. In place now only where every part lands where it was made
  for (`static_area::an_immutable_half_moved_aside_is_walked`).
Checked to fail on a walk that skips fields, and on references misdirected
in the immutable half; not on a few non-reference words flipped there,
which no program reads (raw bytes, mostly).

## 171. The embedded FX-26 sources minified at build time (the user's, 2026-10-29)

A procedural macro (an `include_str!` that minifies) for the FX-26 sources
built into the executable (`FRONT_END_MODULES`, `STANDARD_MODULES`,
`FRONT_END_FILES`, `BOOTSTRAP`, `convention.fx`'s 559 lines, ...): less to
read, check and keep in the binary at each use.
- Drop comments first.
- Then look for other things to drop: top-level expressions that are pure
  and define nothing (their values unused), and whatever else the reader
  and checker do work for that the result does not need.
- Keep what errors are placed by: an error in the front end is said at its
  file and line (`bootstrap::an_error_in_the_front_end_is_placed_in_its_files`),
  so a comment replaced by as many newlines, or a map of lines kept.
- Not for a `load-input` file's one expression, which is the value.
- Measure first: for `modules/convention-read.fx`, checking (the module
  with it) was 0.1 s of the 63 s it takes collecting at every allocation,
  60.3 s the run; where reading and checking the embedded sources is the
  cost is the front end's own build and `fasl`-less loads.

## 173. `(nstring N)`, and a lint for a one-character string where a character would do (the user's, 2026-10-29)

1. `(nstring N)`: a string whose length is known, as `(nlist T size)` is
   a list's (`docs/fx26.md`, "Sizes"; the user wrote it `(nlistof T R
   N)`): a natural or `finite`, a subtype of `string` that forgets its
   size, `(string-length s)` of one its size, `substring` with sizes known
   giving one, and `string-ref` of a `(nstring 1)` at 0 needing no check.
   To settle: how it sits beside the strings at a region (`stringof`,
   `regions/stringof-escapes.fx`, `regions/write-a-string.fx`), as
   `nlist` is only of frozen lists.
2. Explore, briefly, a lint for the anti-pattern §172 fixed: a string of
   one character made only to be compared or tested (`(substring t i (+ i
   1))` given to `string=?` against a one-character literal), where
   `string-ref` and `char=?` would allocate nothing. With 1., the lint
   would see `(nstring 1)` where it is made and where it is consumed.
   Perhaps a fool's errand: it is worth it only where the making and the
   consuming are near each other, within a module, as in `convention.fx`
   (a module-local helper, `cv-ch`, and its callers), and how often that
   is so in practice is not known; a survey of the FX-26 sources (the
   front end, Kayak, Heist's) for `substring` of length one and
   `string=?` with a one-character literal would say, before building it.

## 175. `jit_lines::gdb_shows_the_frames_values` is sometimes early (found 2026-10-29)

Run beside other tests, it once found the program in Rust code (a hash
table's lookup, at the start) rather than in its native `spin`, and so
"no line for `spin`"; alone it passed six times of six, with the change
then made and without it. It attaches gdb after a fixed wait: waiting for
the program to say it is spinning (a line it prints first), or retrying
the attach until the native frame is there, would end it.

## 176. Allocation as a cost the tools say, before it is slow (the user's, 2026-10-29)

Many of the costs found lately were bad allocation patterns, each found
only by measuring after the fact:
- FX-26: `convention.fx` making a one-character string at each test of a
  character (§172); `why` reading the clauses afresh at each call.
- Rust: jitdebug comparing each piece with every other (n squared), and,
  fixed, holding all 5,186 pieces at once and copying the rest of a list
  off at each chunk (a thousand page faults); the splice making every
  image symbol's name a `String` to hash it (§160 item 4); the collector
  writing every field it scanned, moved or not.
The root causes differ, but each is an allocation, or a write, out of
proportion to the work. Wanted: feedback on that before it shows as time.

(The user asked if "cyclomatic complexity" is the term. It counts paths
through the control flow; what is meant here is a cost or resource-bound
analysis, with allocation as the resource.)

1. **FX-26: allocation as a parametric effect**, as Gifford's group
   modelled time: Dornic, Jouvelot and Gifford, "Polymorphic time systems
   for estimating program complexity" (LOPLAS 1992), time as an effect
   with polymorphic time variables; Reistad and Gifford, "Static dependent
   costs for estimating execution time" (LFP 1994), costs that depend on
   the sizes of the arguments. FX-26 has the pieces: `(alloc r)` effects
   per region already, and sizes (`nlist`'s, `(nat size)`, `confirm-length`;
   `docs/research/sizes.md`). An effect that carries a count, in calls or
   words (`(alloc r n)`, `n` a size expression such as `(length xs)` or
   `(* 3 (length t))`), would say of `cv-read-items` that it allocates in
   proportion to its text times the characters' tests, and of a
   character test that it allocates at all. To find: what a size
   expression over a recursion is (a sum, a bound), where it must be
   given and where it can be inferred, and whether a coarse form (O(1),
   O(n), more) is what helps, shown by `fixpt check` or the REPL.
2. **FX-26, without types: a lint** for the shapes seen (a fresh
   allocation consumed at once and dropped, inside a loop; `substring`
   of one character compared; §173's `nstring`).
3. **Rust: proactive feedback** in the tests rather than profiles after:
   the allocator already counts (`fixpt_memmgmt::alloc_profile`,
   `FIXPT_ALLOC_PROFILE=N` samples stacks); a test of the start of an
   empty program could bound its allocations and page faults (as counts,
   which are steady, not times, which are not), so that a change that
   multiplies them fails where it is made; and the same for the per-step
   checks (`scripts/image-check`).

## 177. An empty program's start, by phase: to discuss with the user (2026-10-29)

The user's: to talk over, as a whole, after Heist's requests (§178). An
empty program (`fixpt --fx26-machine fx-regs-rsjit-nativecc eval FILE`
of `0`), release, 29 ms; marks put at each phase's end (temporary, not
kept), two runs within 0.5 ms of each other:

| phase | ms | what might take it away |
| --- | ---: | --- |
| exec, the process's start and exit | ~1.5 | nothing |
| the front end's image spliced | 2.7 | mapped already (§160); what is left walks it |
| jitdebug, the cached code's names | 4.0 | option B: the debugger's objects in the cache, the execute view at a fixed address |
| the Scheme prelude, evaluated | 3.0 | done in part (2026-10-29): a session not lowering reads only its control (`PRELUDE_CONTROL`, `prelude-control.scm` and the `c[ad]r` family), which FX-26's runtime calls; the rest (`prelude-data.scm`) once it lowers a form (`whole_prelude`): 19.2 to 17.4 ms, instructions 99M to 86M. What is left could be an image of it, as the front end's |
| the FX-26 runtime | 0.5 | |
| the rest of the CLI's `start()` | 3.5 | split (2026-10-29): the Rust checker made twice, cellular and then native, 1.8 ms each; now made once, of the convention asked (`with_backend_preloaded_in`): 28.7 to 27.4 ms |
| the front end's entries defined | 0.7 | |
| the front end told the program's conventions (`check-conv-native!` and the like) | 1.5 | split (2026-10-29): the first call into the front end made the hand register machine (1.06 ms) to run one `call` of a native closure; `%run-front-end` calls a native closure as native code now: 28.0 to 26.7 ms |
| the standard environment read by the FX-26 reader (`standard26`, `read_standard`) | 7.6 | done (2026-10-29): its syntax read once, when the native front end's cache is made, kept in it as a fourth element (`save_native_front_end`), taken as `standard26` when the cache is loaded: 26.6 to 18.9 ms, instructions 171M to 99M |
| the standard environment checked, with the form | 2.1 | the checker's state after it, kept: harder |
| `0` parsed, compiled and run | 0.3 | |
| the session dropped | 0.5 | |

Page faults are no longer the lever (§160 item 4: Linux maps a file's
pages around a fault, so the image costs some hundred, laid out as it
is). What is left is work, most of it the same at every start.

## 178. What each maker given a module pays to load (Heist's request, 2026-10-29)

`heist/docs/requests/fixpt-module-type-per-dependent.md`. A maker given
another, `(a (load-moduleof "a.fx" z))`, paid two costs at each load,
again for every dependent:
1. Done (2026-10-29): `parse::takes_modules_at` read a file whole to see
   its first form (Heist's `fixpt-load-time.md`, item 1): it reads the
   first form now. Heist's `bench/module-dependents.sh`, release: `src-80`
   (a maker of 80 procedures) 6.47 ms a dependent to 3.00, the other cases
   the same; Heist measured its combo 282 ms to 163 ms
   (`parse::takes_modules_tests`).
2. Open: the checker written in FX-26 (`check-more`) checks `a`'s module
   type again for each dependent, on its `(%loaded …)` definition and at
   each use: some 26 µs a distinct `poly` signature in it, a dependent
   (`lib-80`, 3.0 ms a dependent). Identical signatures are shared
   already, not one module's type across its dependents. Heist suggests
   the type `(load-moduleof "a.fx" z)` stands for made and checked once a
   file key and arguments; Heist hides such libraries meanwhile.
   Measured (2026-10-29; counters on branch `measure-item2`,
   `FIXPT_REGION_STATS=1`), 20 dependents against none:
   - Of the added time, about half is the front end's FX-26 code (`perf`
     with `FIXPT_PERF_MAP` and `FIXPT_IMAGE_NO_MAP`, §179).
   - `k-type-made-by` (`check-read-made.fx`), making the type of a
     `(load-moduleof …)`, runs twice a dependent, and each run makes
     `a`'s module type afresh: `lib-80`, 402 types a call, 90% of all
     the types the dependents add (16,080 of 17,800); `mono-80` 93%;
     `same-80`, its signatures interned alike, 6 a call.
   - The region walks (`k-regions-in`, for masking) miss the memo 3 times
     a dependent in every case alike; what each costs is the fresh copy
     it walks (`lib-80`: 1,135 nodes a dependent; `same-80`, 27). The walk
     consults the memo only at its top, not for a type's parts, and adds
     regions to a list by a linear search (quadratic in a type's regions).
   So Heist's suggestion addresses the cause: the type a
   `(load-moduleof "a.fx" args)` stands for made once a file key and
   arguments, its type id reused, which the regions' memo then finds.
   To settle first: whether a made type may be shared at all (what
   `k-made-walk` makes fresh, binders or variables a use must not share),
   and what the key is (the file, and the arguments as types or names).
   Found (2026-10-29): nothing in `k-made-walk` must be fresh; it
   substitutes the descriptions given for `poly` binders and the modules
   named for parameters (`k-made-params`, `k-subst`). The copies are
   substitution's: `k-subst-memo` (and the Rust checker's `subst_memo`)
   copies every compound node it meets, a slot and a node each, keeping
   only variables not in the map, selects and parameters not remapped, and
   closed named data (`k-closed-named`, for names shown). `a`'s signatures
   mention nothing given, and are copied whole. A prototype (branch
   `subst-share`) keeping a node whose substituted parts are its own
   shared 3,520 nodes and still copied 7,102: every list type is a cycle
   (`ty-pair`), which comparison after the copy cannot see unchanged, and
   the procedures, `poly`s and module around them change with it. No
   faster. The user's suggestion is the way: each type's free
   substitutables (variables by binder, and whether it holds a parameter,
   a select or an application), kept by type id, and a substitution
   returning a type at once whose free ones its map and parameter map do
   not touch, cycle or not, unwalked. To settle: the summary kept only of
   a type with no unbound unification variable (a bound one is a link,
   so a summary may only shrink: "may change" is safe, "nothing free" of
   an unbound variable is not); both checkers alike, though sharing
   changes nothing either shows; and the region walk's linear-search set
   (quadratic) while there.
   Done (2026-10-29), in both checkers: a substitution gives back a type
   none of whose free substitutables its maps touch, unwalked
   (`k-subst-leaves?`, `Checker::subst_leaves`; the summaries `k-fv-walk`,
   `Checker::fv_walk`, kept by type id only when nothing in them is
   flagged: a select, a parameter's, an application or an unbound link,
   which are made links in place to what they resolve to; forgotten with
   the arena, at `k-reset` and `scratch`); the FX-26 region walk finds a
   part's regions in the memo, and its set in a table. Types a dependent
   makes, `lib-80`: 890 to 6. Heist's benchmark, a dependent: `lib-80`
   3.03 ms to 1.91, `src-80` 3.00 to 1.96, `mono-80` 1.62 to 1.23
   (`hidden-80`, the floor, 0.89). Kayak's stage 0 the same, 0.9% fewer
   instructions. A type now shown by the name in scope it is, where the
   copy was not (`bloblet/width-variable.fx`: "a one is expected here",
   by the rule of `docs/fx26.md`'s abbreviations). Left: about 1 ms a
   dependent over the floor, in the front end's anonymous procedures;
   to attribute (§179 for names, and a map from a profile's source
   numbers to files).

## 179. `perf` names the front end's code again, mapped from the cache (the user's, 2026-10-29)

Since the front end's code is mapped from the cache's file (§160 item 4,
`ce9454f5`), `perf report` charges its samples to the file
(`front-end-….img`) and names none of them: perf reads `/tmp/perf-PID.map`
only for anonymous executable memory, and for a file-backed mapping looks
for symbols in the file, which is no ELF. The map has the names
(`FIXPT_PERF_MAP`, 5,197 of them); perf does not ask it. Found profiling
Heist's §178; `FIXPT_IMAGE_NO_MAP=1` gives the names back, the code
copied. Ways, to choose:
1. Done (2026-10-29): under `FIXPT_PERF_MAP` the front end's code is
   copied rather than mapped (`Heap::splice_image_from`'s `map_code`), its
   static area mapped still: `perf report` names it again (`[JIT]`,
   `native lambda/…`). A profile then measures a start whose code is
   copied, some 9 ms of a release build's; 2 or 3 would keep it mapped.
2. perf's jitdump (`/tmp/jit-PID.dump`, `perf inject --jit`), each code
   load with its address, name and bytes, made an ELF object a function:
   to try whether it takes addresses within a file's mapping.
3. The cache's code made findable by perf as a file of symbols: an ELF
   object of the names at those addresses, where perf looks for that
   mapping's file.

## 180. A place's limit, set (the user's, 2026-10-30; to think about)
Arenas and reaps no longer fall back to the heap (`9372bbce`): a large
object is the region's, and an area used up is an error, as a full heap
is. The limit is the area's today, for all arenas together (and all reaps
together): `ARENA_WORDS` and `REAP_WORDS`, 2^31 words each, fixed in the
address layout. The user wants a way to set it, and is not sure of the
interface; not imperatively on a place `p`, they think, but maybe that is
right for now. What to settle:
- **Whose limit**: the session's, for every place (as `FIXPT_NURSERY`
  sets the nursery: a flag, or an environment variable); or each
  place's, given where it is bound (`(letrena (r (words n)) body …)`);
  or set on a place after (`(place-limit! r n)`), which an effect would
  have to say (`(write r)`?).
- **What going past it is**: fatal, as the heap's full is now; or a
  condition the program can handle, which every allocation into a place
  would then have in its effect (or a `spin`-like atom of its own).
- **What it counts**: words in use (a reap's after a collection), or
  words taken from the area, chunks and runs whole.
- Nested places: does an inner one's use count against the outer's?
- **The heap's too**: its semispaces have the same kind of limit, fixed
  in the layout (`MAX_SEMI_WORDS`, 2^31 words, "the heap is full"), and
  no way to set it either; so do the nursery, the static area and the
  code area (2^27). A setting may be the heap's and the places' together;
  the heap's counts what is live after a collection (a copying one, so
  up to twice that in memory), a place's what it took.

## 181. Code in a place (the user's, 2026-10-30; not yet)
Code made while a place's body runs, given back with it: not yet. What it
would take (the conversation of 2026-10-30): the code area's
native/stubbed test is one comparison with the native half's start, so
each place's code would need sub-parts of both kinds laid out to keep it
(or a different test at every call); each sub-part mapped twice, as the
code area is (the collector's view and the read+execute one), and
flushed; and freed code unregistered from what refers to it untyped (the
code area's `starts`, gdb's and perf's JIT registrations, inlining
notes).

## 182. Typed hygienic macros (the user's, 2026-10-30)
Design: `docs/research/typed-macros.md` (Herman's syntax types as FX-26
`data` types over generative `expr` and `bvar`, his binding signatures as
annotations the value checker erases; Bawden's macro types for modules,
later). The user's answers (2026-11-06): Herman's foundations first, his
tree addresses (with comments in the readable names), recursion not
ellipsis, a template's globals as at the use, keyword labels in templates.
Prototype built (2026-11-06, `typed-macros.md`, "The prototype, as
built"; `macros.rs`, `tests/macros.rs`). Done since: templates naming the
program's globals through `#%toplevel` (item 5, 2026-11-07); a file's
macros brought by `import-with-syntax`, with `only` and `except`
(2026-11-07). Next, its "Not yet": errors in expansions mapped back for
the FX-26 checker's places (item 4); macro names a local binder may
shadow (a `with`'s, a macro used in its body by a name the module gives,
refused since 2026-11-07; `rename`/`prefix` for `import-with-syntax` the
way out, when wanted); a file's own use of its
macros, files of module parameters; `(expr T E)` and templates checked
once (item 7); the port to the front end written in FX-26 (begun
2026-11-07: `define-syntax`, expansion, `#%toplevel`, `import-with-syntax`,
the refusals of macros' names, errors said at each use that made them;
the port is done). Typed holes (item 7) built 2026-11-07, both front ends
(`typed-macros.md`, "Typed holes"): two tiers, the user's; a `lambda` syntax
type where a form wants one. Macros that make definitions, `(-> σ defn)`
(item 9), built 2026-11-07, both front ends, at the top level, untyped
(`typed-macros.md`, "Macros that make definitions"). Next, of what it
leaves: definitions of types and effects (binders of types, item 8); a
template's sight of what another such macro's use defines (an `export` in
its signature); typed parts, its template checked once; uses in a
module's items; names a template constructs (`make-point`), if wanted.
Binders of descriptions' second stage (2026-11-14): a macro making a
`define-generative` met its conversions' computed names, `up-t`; the
form revisited with the user, `docs/research/generative-types.md` §7
(decided: the conversions named where the type is defined, `#:seal mk
#:unseal get`, ordinary bindings, required at once, no warning period:
the user's). Built 2026-11-14, both front ends, a macro making it too
(§7.6 there); Heist and Kayak rewrite their definitions, `#:seal up-t
#:unseal down-t`. `moduleof` in templates, whose items' names are
labels and binders at once: decided and built 2026-11-14, both front ends,
the label written as a keyword apart from its binder, `(abs #:t u type)`
(`typed-macros.md`, "a `moduleof`'s label and binder written apart"). A
file's macro's descriptions with binders of their own or a use's parts:
built 2026-11-14, both front ends, each name the template writes free read
as the file has it, one at a time. Left of the second stage: a template's
`moduleof` of several names in one `abs`, or a constructor's parameters
(`(abs #:f f (=> (type) type))` says the same).
The typed tier's promise (2026-11-14, the user's): its expansions are
always checked (the compilers read what the checkers find in them), and
an error in a part a checked clause made is said to be a broken promise,
the checker's fault (`typed-macros.md`, "Typed holes"). Left of it: typed
parts in macros that make definitions (a module of the template's
definitions as the check's stand-in, to design); typed and untyped parts
in one macro. Built (2026-11-14, the user's "Go for it"): for every macro,
a use a template made where its definition aligned it with the used
macro's signature is not aligned again at expansion (Herman's
substitution; `typed-macros.md`, "Decided: a use a template made is not
aligned again", the argument and what it relies on), the macro's own
uses tried apart with its own signature so that no definition is refused
for one; both front ends; `FIXPT_MACRO_RECHECK=1` aligns them again, a
refusal then said a fault in the binding-shape check. §231's `count`
5000 deep: the Rust checker 31.5 s to 1.9, FX-26's 24.2 to 4.3; what is
left, the copies §275 (c) would share. Test: `fixpt-cli/tests/macro_trust.rs`,
every macro, procedural and imported macro program the same rechecked.

## 183. Keywords, `#:tag`, for tags and labels (the user's, 2026-10-30)
Keywords as values done (2026-10-30, `docs/fx26.md`, "Keywords"): `#:name`
self-quoting, type and shape `keyword`, interned, `symbol->keyword` and
`keyword->symbol`, kept by name through a `.fasl`. Tags and labels may be
written with them (2026-10-30): the same label as the name bare, both
taken; types print them as keywords (a number bare), and a
`define-datatype` variant may be `(#:circle int)`, its constructor still
`circle`. Left: a sum's run-time tag a keyword; the lint that offers the
rewrite; bare tags no longer taken. Not done either: `#:name` folded to a constant
by the compilers (it is a call of `symbol->keyword` each time), and
`keyword?` made in line by the native compilers, as `symbol?` is.
Reading code heavy with sums, the user took too long to see that `sorted`
was a variant's name, not a variable: FX-26 writes tags bare, as variable
references are written. Keywords: a reader token and a `datum` atom of
type `keyword`, interned and self-quoting; product and sum labels,
`tagcase` arms and macros' syntactic literals written with them;
`symbol->keyword` and `keyword->symbol`. Bare-symbol tags accepted
through a transition, with a lint offering the rewrite. Design in
`docs/research/typed-macros.md`, "Keywords: names that are not
variables"; open there: a sum's run-time tag a keyword or a symbol, and
flat products. Recorded there as a hypothetical extension, not decided:
a keyword as a sum's constructor, `(#:tag e …)` (arguments by arity, a
datatype's one-member variant carrying its member, flat products), and
after it singleton keyword types, so that a keyword applied constructs.

## 184. `define-datatype` with keyword tags (the user's, 2026-10-30)
**Decided** (2026-10-30): uniform variants (each a product of its
members), constructors first-class procedures named bare, returning the
datatype's type; tags in its type the same labels written as keywords or
bare. That is what `define-datatype` already made, so nothing changed in
it. Why not one-variant returns, though the sums' join made `if` and
`tagcase` take them: elsewhere a one-variant sum still refuses ordinary
code. `(list (circle 1) (rect 2 3))` (a polymorphic parameter, its
arguments not joined); `(new (circle 1))` then set to a `rect` (a
reference is invariant); a `tagcase` over a value bound to `(circle 1)`
with an arm for `rect` (an arm for a tag the type has not is an error, and
taking it as dead would hide a misspelt tag). Precision stays to be had
from `sum`. Arguments instantiating one polymorphic parameter now join
too, as branches do (2026-10-30): `(list (sum #:a 1) (sum #:b "x"))`.
The findings before:
Today `(define-datatype shape (circle int) (rect int int))` makes a
structural `define-type` of a sum whose variants are products labelled
from 1 (a one-member variant too: `(productof (1 int))`), and a
constructor procedure per tag, named by it, returning `shape`. Found so
far:
- **Keep it uniform** (the user's): every variant a product of its
  members, the unused `mu` harmless. Adding a member to a variant then
  never changes its payload from a value to a product, which would break
  every `tagcase` arm on it. The cost, a bloblet a one-member value, is
  today's.
- **Tags keywords, constructors first-class procedures named bare**: the
  type `(sumof (#:circle (productof (1 int))) …)`, `circle` a procedure.
  Every bare name is then a variable and every tag looks like one; `(map
  circle xs)` works; keyword constructors (`docs/research/typed-macros.md`)
  become a convenience for anonymous sums, not needed here.
- **Open: what a constructor returns.** `shape` (today's; easy to infer),
  or the one-variant sum `(sumof (#:circle …))` (precise, fits any sum with
  that variant). The second needs a join of sums at conditionals: without
  an expected type, `(if c (sum #:a 1) (sum #:b "x"))` is refused today
  ("the branches are a (sumof (a int)) and a (sumof (b string))"). Done
  (2026-10-30): the join of sums, at `if` and among `tagcase` arms, in both
  checkers, only where neither branch is the other's (so no type inferred
  before changed); the suite, all of it, the same. So the one-variant
  return type is open to choose.
- Constructor names are globals, so two datatypes' `none`s clash, as
  today; module scoping is the answer, not keywords.
- `match` (nested patterns, literals, guards) later, as a typed macro: its
  patterns are binders, Herman's binding signatures' case.

## 186. `stage`: `eval` for programs (the user's, 2026-10-28)

A program reading, checking and running code it is given, against a module
it chooses, at a result type and an effect written at the form, giving a
procedure of no parameters of that effect and result; refusals as values;
sessions for definitions that last. Designed in `docs/research/eval.md`,
which answers §105 with (b)'s meaning on (a)'s machinery, and replaces
`PLAN.md`'s item 5 (`any`): the caller names the effect bound. Decided with
the user: the name `stage`, as `expand` (may `spin`: macros), `certify`
(every analysis that accepts; checked against a module's type, giving a
transmissible certificate) and `install` (compiling and linking against a
module's value); checking assumed to end; a `stage` effect atom on
`install` alone, to try how viral it is;
checking interruptible and cancellable, so the checker written in FX-26 is
the one to run; macros by `syntax-rules` with syntax classes. Kayak's
boundary class is deferred until kayak builds it. (Filed as §158 on the
branch the note was written on, a number `main` had used since.)

**Step 1 done (2026-10-30, `DONE.md` §186)**: `(stage m E R code (p body)
(why else))` on the machines that compile with the compilers written in
FX-26; `code` a datum. Left, in order:
1. `certify` and `install` apart, and `(certificate M E R)`; `expand`
   (no macros yet: a datum given as a string, read).
2. Interruptible and cancellable checking: the front end's call made from
   the program's task, not inside a primitive.
3. Types `M`, `E` or `R` that name the program's own: generative types,
   `(select m t)`; the refusal of an effect beyond `E` said of the code,
   not of the wrapping `(subr E () R)`. Variables, and `letregion`'s
   regions, done: evidence (`DONE.md` §186, "Evidence"). Left of it:
   evidence of a description function, a size or a convention; evidence
   of "at least `e`", by making evidence an interval, if a program wants
   it (`docs/research/eval.md`, "Evidence as an interval?"); and, in
   the checker written in FX-26, a `letregion`'s region named at `stage`
   with no evidence refused as the program is checked (it is refused as
   it runs, now).
4. Sessions (`docs/research/eval.md`, "Sessions"): done on every
   machine, with the condition-raising style as a library (`DONE.md`
   §186).
5. On `rs-scheme-vm` and `fx-ast-eval` the checker written in Rust
   checks staged code (step 2, `DONE.md` §186); the one written in FX-26
   there too, when checking is interruptible (2.), and blobrefs in it on
   the evaluator.

## 188. Files over 900 lines: refactoring candidates (the user's, 2026-10-31)

Survey the files over 900 lines for seams to split along, before each
reaches its limit (`fixpt_tidy::fx_size`: 1000 lines for an `.fx`, or its
debt). Found pressing while adding evidence (§186): `compile.fx`, at 999,
had no room for a line in `c-free`. On 2026-10-31, the `.fx` files:

- `regcode-core.fx`, 1122
- `check-rules.fx`, 1014
- `check-read-helpers.fx`, 1000
- `compile.fx`, 999
- `check-types.fx`, 995
- `check-read-descs.fx`, 989
- `parser-exps.fx`, 985
- `parser.fx`, 984
- `check-program.fx`, 979
- `eval-prims.fx`, 960
- `check-synth.fx`, 960
- `check-print-parts.fx`, 947
- `native-direct-x64-prims.fx`, 943

and 36 `.rs` files, which have no limit, the largest
`fixpt-native/src/direct.rs`, at 6635 lines.

**Started (2026-10-31).** A survey by script (top-level definitions, which
the rest of each file names, which name the rest): a run of consecutive
definitions nothing else in its file names can move to a module after
it; one that names nothing else in its file, to a module before it. By
token, so each is confirmed by hand before it moves. Done:
`eval-prims.fx`'s bloblets and blobrefs, which nothing else there used,
into `eval-bloblets.fx` (`DONE.md` §188), 964 lines to 770. Next, the
runs that need nothing of their file and nothing of it them, to confirm:

- `parser.fx` 739-953 (215 lines: `loaded` .. `module-items-of`);
- `check-read-helpers.fx` 79-214 (136: `k-eff-is-var?` ..
  `k-parts-reversed`) and 941-1001 (61: `k-in-fixed-range?` ..
  `k-literal-op`);
- `check-read-descs.fx` 390-465 (76: `k-read-in-order?` ..
  `k-declared-later?`);
- `check-synth.fx` 714-774 (61: `k-with-used` .. `k-may-be-empty?`).

**Progress (2026-10-31).** Split out, each a module the file it left makes
of what it is given and gives on by `import` (no signature, its users
unchanged; `CLAUDES_CHOICES.md`, "Splitting front-end files"), or one the
conductor makes (`check-flat.fx`): `eval-bloblets.fx`, `parser-loads.fx`,
`check-flat.fx`, `compile-facts.fx`, `check-program-defs.fx`,
`check-types-arena.fx`, `check-sizes.fx`, `check-synth-parts.fx`,
`native-direct-x64-strings.fx`, `check-read-ahead.fx`. Over 900 lines
still: `regcode-core.fx` and `check-rules.fx` (one recursive group each),
`check-read-descs.fx` 921 (the rest one recursive group), and
`parser-exps.fx` 995, whose runs use the `pfail` of its own `parser.fx`
(its prompt's), so a part moved out must be given the failure, as
`parser-forms.fx` is. Left of the plan below, for files under the limit
now:

Then the larger runs that need a few names of their file, the module
moved to importing them: `check-read-helpers.fx` 294-892 (599 lines, 4
names), `check-synth.fx` 218-787 (570, 5), `check-print-parts.fx`
805-952 (148, 1), and `compile.fx` 45-638 (594, the first half, which
names nothing of the rest; 15 of its names used there). Each split costs
a signature: every name of the module moved that another uses, typed. Not
`regcode-core.fx` and `check-rules.fx`, one recursive group each by
choice (§41, §68).

**Repeated code (2026-10-31, the user's asking).** A second survey by
script: each top-level definition of the front end with its own name and
its parameters' renamed, the rest compared as text. 38 groups are the same
definition twice or more, under different names; the most:

- a part of a `k-parts` by its label, eight times, and its position,
  three: one each now, `k-part-find` and `k-part-position`
  (`check-types.fx`; `DONE.md` §188);
- the native layouts' tables of what never collects and of operands, each
  twice (`native-x64-regs-layout.fx`, `native-direct-x64-layout.fx`), as
  generated: one table, generated once;
- a dozen list walks of two or three lines (appending, `onto`, counting,
  rebinding, `nth`), the same but for the type of what is in the list:
  one each would want polymorphic lists the front end does not use now,
  or, better, generic programming (the user's: polytypic programming,
  scrap-your-boilerplate, macros), which would also take the walks of
  types that differ only in what each does at a node (substitution,
  free variables, polarity, printing).

Not counted, as written another way: the same walk with its parameters in
another order, or `cond` for `and`/`or` (`k-has-id?` in `check-types.fx`,
`k-id-in?` in `check-print-parts.fx`: one membership of an id, twice; and
`k-given-member?`, of a field of each).

## 189. Heap dumps for FX-26, for faster testing (the user's, 2026-10-31; built 2026-10-31; left: the Rust checker after a resume)

Add heap dumping to FX-26: a running program's heap written to a file
and loaded back, so that a test suite such as Heist's starts from the
state its setup leaves (its libraries loaded, its prelude run), not by
running that setup again for each test. For speeding up *testing*; first
measure what each Heist test spends before its own code runs (front end,
loading, the suite's setup), against the pinned snapshot only.

**Measured (2026-10-31)**, on a copy of Heist's files (not its tree), with
Fixpt as of this date: a test of s7st's takes 0.72 s warm (its `.fasl`s
made), of which a program that does nothing takes 0.02 s; of the rest,
in a profile, 64% Fixpt's Rust code and 18% libc, most of it checking
each of s7st's 13 `.fasl`s against the Rust checker again
(`fasl_type_text`, `stale_use`) and checking and compiling again every
form not a procedure, 14% the FX-26 front end (each file's type
definitions declared ahead, compiled again), and some 4% s7st's own code
(its `s7-init!` too). So what a dump should skip is Fixpt's warm start,
not s7st's setup.

**The plan (the user's, 2026-10-31).** Whole-heap dumps atop the front end
written in FX-26, whose checker's and compiler's state is in the heap
(not the Rust checker's, which is not): `(dump-heap! path start)`, the
heap written and `start` the procedure a resumed one calls, and the CLI's
`fixpt dump IMAGE FILE…` (the files run, then `(dump-heap! IMAGE main)`)
and `fixpt resume IMAGE -- ARGS`, its namespace still extensible. In
order: (1) whether the FX-26 checker can be a program's only checker; (2)
sessions on the FX-26 checker, when it is loaded; (3) the dumps.

**(1) done.** Both checkers agree on the whole of s7st (joined), the
editor, combo and ratfink. Checked and compiled by the front end written
in FX-26 alone (an experiment, the files joined into one program, `main`
called; not kept), s7st's tests (13), the editor's (9), combo's (31) and
kit's (4) give what the usual path gives; cfa (two directories), ratfink's
tests, the editor's ui and the conformance suites not tried. Cold, s7st so
takes 1.5 s, against 3.6 s on the usual path with no `.fasl`s. Left for a
run on it alone: a program of files in more than one directory, a
top-level `include` (what it gives only the Rust checker says to the FX-26
front end now), and `.fasl`s.

**(2) on the cellular and register machines (2026-10-31).** A session's
checker is its own front end's (`sessions26.rs`): the conductor's
`session-step` (checked first, kept and compiled, or tried), the FX-26
checker's `check-try` (a trial, undone: the trail unbound to its mark, its
lists put back) and `check-redefines`, and `compile-checked-deferred` for
a commit's `go`; and on `fx-ast-eval`, checking alone, the evaluator
given each step's texts, a commit's runs named by the checker
(`checked-run-names`) and their texts kept in the session's vector. Left:
a session's region of its own (evidence), which the FX-26 checker cannot
bind at a session's top level yet, so that such a session keeps the Rust
checker; and `rs-scheme-vm`, which has no FX-26 front end.

**(3) done (2026-10-31).** `fixpt dump IMAGE FILE…` (the files loaded by
the front end written in FX-26 alone, `main` not called), `fixpt resume
IMAGE [FILE…] [-- ARG…]` (the files checked and run after the forms the
FX-26 checker holds, then `main` as it then is) and `(dump-heap! path
start)`: the front end's pieces, the standard environment and the start
written as the front end's cache is, after a header (the build, the
machine and the sources' digests, their paths). On s7st (a copy of
Heist's files, release build): the dump 2.9 s, 105 MB; a resume 0.02 s,
against 0.72 s warm; its 13 tests 0.58 s against 46.9 s, the same
results. Left: what a dump is keyed by is the files given, not those
they load (`load-input`, `include`), whose change does not make it
stale; a dump on `fx-regs-fxjit-nativecc`, whose front end is cellular
(its native code is the program's, not kept); `,dump` in the REPL;
Heist's runners on dumps (Heist's to decide; its tree is not ours); and
the Rust checker's view after a resume, which knows nothing of the
program, so that what needs it (sessions on the Rust checker, `stage`
lowered) does not see the program's names.

Done (2026-11-13): a dump keyed by every file its load read, not only
those it was given: `fixpt_fx26::reads`, the one way the checker reads
from disk (`fixpt-tidy`'s `reads.rs`), logs each file read or tried, its
path and a digest of what was in it, while the CLI keeps a log (`fixpt
dump`, and `fixpt run` for `dump-heap!`); the `.fasl`s a session maps
go through it too (`reads::map`). A file changed, made or gone since
makes the dump stale (`dumps::a_dump_is_stale_when_a_file_its_load_read_
changes`). Then (the user's, the same day): a dump stands alone by
default, kept by no file, an application that outlives its sources (still
only by the build of fixpt that made it); the keying by files is asked for
(`fixpt dump --check-sources`), mainly by tests. `dump-heap!` stands
alone. And the REPL's `,dump IMAGE [START]` (START `main` if not given),
the session's heap dumped (`dumps::the_repl_dumps_its_session`).
What a program read as it ran (its own I/O, not a load) is what the
heap holds, by any key. Dumps on `fx-regs-fxjit-nativecc` work since
§262's caches (`dumps::a_dump_resumes_where_fx26_compiles_natively`).

## 190. ~~Q: why is `(define-datatype var (union symbol pat))` accepted?~~ (the user's, 2026-10-31; done 2026-11-05)

Answer: it was read as a datatype of one variant, named `union` (now
`oneof`), whose members were `symbol` and `pat`, and a constructor
`oneof` defined. Done (2026-11-05): a variant's tag may not be a type
form, in both parsers, the refusal saying to write `define-type`; test
`parser.rs`'s `a_variant_named_by_a_type_form_is_refused`, over every one
of `parse.rs`'s `TYPE_FORMS`. No variant here, in Heist or in kayak was
so named.

Find out why this checks as a datatype definition, and whether it
should: `define-type` would be the right form for it.

```
(define-datatype var (union symbol pat))
```

## 191. ~~Q: `tagcase` binds a named product's fields by position~~ (the user's, 2026-10-31; done 2026-11-05)

Done (2026-11-05), the user's choice (1), from 1: an arm takes apart by
position only a product labelled 1, 2, … in order, in both checkers
(`Checker::positional`, `k-takes-apart?`); and `(tupleof T …)` and `(tuple
e …)` for such products (`docs/fx26.md`, products). Tests:
`tests/programs/tuples/`.

Why is a product with named fields taken apart by position, the arm's
names unrelated to the fields'?

```
(tagcase (sum rect (product (w 1) (h 2))) (rect (x y) x))
```

Either (1) require a positional product for it, numeric fields
(`(product (0 …) (1 …))`), or (2) allow names but require them to be the
fields'; though (2) sits badly with the plan to make every label, of sums
and products alike, the keyword syntax (§183).

## 192. Q: `(the tree-loc '(1 2))` refused, `(the tree-loc (list 1 2))` accepted (the user's, 2026-10-31)

With `(define-type tree-loc (listof nat acyclic))`, why is `(the tree-loc
'(1 2))` refused (it is a `datum`, the checker says) when `(the tree-loc
(list 1 2))` is accepted?

## 193. `union` to tell sums apart by their tags (the user's, 2026-10-31)

Make the `(union …)` system treat sums with distinct tags as distinct
shapes, so that a union may hold two sum types whose tags differ.

## 194. ~~Pending type definitions and `union`~~ (the user's, 2026-10-31; found working 2026-11-05)

Found working (2026-11-05), with `oneof`: the example below checks in
both checkers, `c` defined after the `a` and `b` that name it.

The pending type definitions (which the user relies on to define
mutually recursive types one at a time at the REPL) do not work with
`union`: a union refuses a type not yet defined at once.

```
(define-type a (sumof (#:a c)))
(define-type b (sumof (#:b c)))
(define-type c (union a b))
=> <fx26:113>:1:23: `a` is not a type
```

## 195. Consider renaming `(union …)` (the user's, 2026-10-31)

Consider renaming the `(union …)` type form `(disjoint-union …)`, or just
`(disjoint …)`, so that `(union …)` is kept for a true union, one that
does not care whether its members overlap.

## 196. `(bool (then (shape …)))` of more than the core shapes (the user's, 2026-10-31)

See whether `(bool (then (shape …)))` can be extended to prove that a
value is of a type that is nearly arbitrary; now it is limited to a fixed
set of core shapes (probably those `typecase` tells apart).

## 197. ~~A truthy `and`~~ (the user's, 2026-10-31; closed 2026-11-05: by macro)

Add `(and e1 e2 …)` that gives false or the last expression's value.
Closed (the user's, 2026-11-05): not built in, since it is `(let ((t e1))
(if (false? t) #f e2))`; one of the prototype's first macros instead
(`docs/research/typed-macros.md`, "The prototype", with what it needs of
the checker's narrowing on `#f`).

## 198. ~~`(listof T)` short for `(listof T acyclic)`~~ (the user's, 2026-10-31; done 2026-11-05)

Done (2026-11-05), in both checkers; a type still prints with its region.
Tests: `tests/programs/listof/`.

Make `(listof T)` short for `(listof T acyclic)`, as that is almost always
what is wanted.

## 199. Frame pointers in the code generators (the user's, 2026-10-31)

Look into keeping frame pointers in the code each code generator emits
(the JITs', the native convention's, register code's), so that `perf`
and other profilers can walk the stack through generated code. Found
profiling Heist's start-up (§189): without them a profile gives no
callers for time in generated code, nor through it.

## 200. A faster encoding of types in `.fasl` files (the user's, 2026-10-31)

Investigate an encoding of a `.fasl`'s types that is cheaper to check a
program against as it loads. Now each type a `.fasl` names is text,
compared with the text the Rust checker prints of the type there now
(`Checker::fasl_type_text`, `stale_use`): that printing was the largest
part of a warm start of Heist's s7st (§189: 14% in `fasl_type_text`
alone, more in the hashing, allocation and formatting under it). Ideas:

- build in the checker's hashing of types and keep each type's hash in
  the `.fasl` beside (or instead of) its text, so that a type is compared
  by its hash first, printed only if the hashes differ, or never;
- a serialized binary form of a type, not text, read without parsing and
  compared structurally;

and measure whether either wins, on s7st's warm start against a copy of
Heist's files (not Heist's tree).

**The plan (the user's, 2026-10-31).** The re-checks guard against
staleness (the environment a `.fasl` was compiled against changed), not
a hostile file: its machine code is trusted already. In order, measuring
s7st's warm start (0.77 s, 13 `.fasl`s) after each:

1. `Checker::value_names` dedupes with `Vec::contains`, quadratic in the
   environment; and `fasl_type_text` walks every global, for each use, to
   name modules' abstract types (`(select m t)`): (uses × env²) a load.
   A set for the first; the second's table kept as globals are bound (an
   index of the module globals with abstract types), or made once a load.
2. Uses compared by a structural hash of each global's type (bound
   variables renamed, effects in order, abstract types named as the
   printer names them), memoised until the global is defined again: one
   walk a global a load, no text.
3. (Done as far as it pays, 2026-11-01, `heap-types.md`, step 5: the
   stamps kept and trusted, the types entered by rep, each definition
   still checked; `FIXPT_FASL_VERIFY` as below.) Trusting the stamps: where the build's and sources' stamps match, each
   definition's name and type entered in the environments, not checked
   again as `(define name T %fasl-value)` (`run_program_def`);
   `FIXPT_FASL_VERIFY=1` checks them as now. The types it must enter then
   in a binary form (the second idea above), not printed and read.

**1 done (2026-10-31).** `value_names` from `Bindings`' index of each
name's positions (`Bindings::names`), sorted; and the `select` table made
once for each comparison of a `.fasl`'s uses and of its abbreviations
(`Checker::with_fasl_selects`). s7st's warm start 0.77 s to 0.67 s,
`fasl_type_text` (13.8% alone) gone from the profile; what is left of the
load is printing types (`core::fmt`, `String`), std's SipHash and
allocation: 2 and 3.

**2 done (2026-10-31).** A `.fasl`'s `use` line keeps the type's digest
(`Checker::fasl_use_digest`: `ty_digest`, a module's abstract type taken
by the `select` naming it, as two files of one name name theirs alike)
before its text (`#fasl(fixpt-fasl 3)`); a load compares the digest of
each global's type once a file, and prints only where they differ. On
s7st every one of its 664 uses matched by digest; its warm start 0.67 s
to 0.56 s. What prints types now is each definition checked again (3).

**Toward 3 (2026-10-31).** Measured first, on s7st (0.56 s): of the
526 ms its 13 files take to load, 182 ms was each `.fasl`'s preamble,
nearly all of it its ~50 type abbreviations printed to compare (0.23 ms
each); 178 ms its 391 definitions (the FX-26 checker's check of each
declaration 90 ms, the definitions' stamps 41 ms, the Rust checker 38 ms);
152 ms its 373 forms run from source. So an `alias` line keeps its type's
digest too (`Checker::fasl_alias_is`), and the digests are kept by type
and `select`s across the files of a run (`Checker::fasl_digests`): every
one of its 636 matched, the preamble 0.3 ms a file but the first's 5 ms,
the warm start 0.40 s.

What is left of a definition is not its check but its type, read by both
checkers to enter it: the FX-26 check costs with the text's length (33 µs
of each call is the call; a 25 KB declaration takes 8.6 ms), and s7st's
types are 3 to 4 KB each, nearly all of it its transitive `(read (globals
…))`, hundreds of names (`s7-serve`'s 300 and more): what each checker
reads, sorts, digests and prints of every definition grows with how many
globals came before it. Trusting the stamps would save little of that.
Ways ahead, for the user to choose (2026-10-31): a set of globals named
once and shared (by the definition it is that of, say) rather than
written out in each type; the types kept in a form each checker loads
without reading text (the binary encoding above, or the FX-26 checker's
own entries as heap data); or `ty_digest` without printing each node's
effect and region (`show_effect` in `ty_label`), which the stamps' 41 ms
is.

**Absorption (2026-10-31, the user's).** An effect that reads (writes)
`@globals` and says `spin` drops its reads (writes) of single globals, in
both checkers' unions (`Effect::absorbed`, `k-absorbed`) and in the Rust
printer: s7st's types are what its source says (`s7-serve`'s 300 names
gone), its `.fasl`s 6.7 to 6.5 MB, its warm start 0.40 s to 0.37 s. Only
under `spin`: `->*` finds that a procedure reaches itself by the single
global it reads (`arrow_star_spins`); `define*`'s termination check sees a
call of itself whatever the effect. Then (the user's) the first
definition's exemption dropped, so that reading `@globals` says `spin`
wherever a global may reach itself, and absorption unconditional
(`CLAUDES_CHOICES.md`, "The first definition's exemption dropped").

A note (the user's question, 2026-11-01: decision diagrams): effects as
sets of atoms, which with precise effects are large and overlap (s7st's
300 globals, the same set in each type), are what ZDDs are for: shared
across a program's effects, equality by node, the subset test that
subeffecting is and union polynomial in the diagram's size, not the set's.
Absorption took s7st's away; a program that wants precise effects would
still pay for them. To measure when one shows the cost.

Walks of a whole environment found besides (2026-10-31), for later:
`uses_of`, `users_of` and `direct_users_of` walk the definitions (an
index by the names each defines and uses; `k-users-of`,
`k-direct-users` in the FX-26 checker too); `k-find-desc` walks
`k-dscope`, a list, at every type name the FX-26 checker looks up (a
table of stacks a name, as `Bindings` is). Indexes kept as names are
bound, not a namespace partitioned: a module global and a value shadow
each other by name.

## 201. Heist's request: `stage` on native machines (the user's, 2026-10-31; done 2026-11-01; left, low: staged code on `fx-regs-*-cellcc`)

Heist's team reports `docs/requests/fixpt-stage-native.md` (in Heist's
repository, `~/Dev/LangPlay/heist`; read it there, not changed). After
the knot through what a global holds was closed (2026-10-31).

**(1)–(4) done (2026-10-31)**, Heist's F8 taken upstream and made safe:

- (1) Staged code compiled as the program's procedures are, where those
  are native code (`Runtime::stage_native`, the CLI's: Rust's compiler,
  or, on `fx-regs-fxjit-nativecc`, FX-26's, driven on the runtime alone,
  `stage_native_fx`). Heist's 10⁷-step loop staged: 1423 to 55 ms on the
  default machine, 1445 to 54 ms on `fx-regs-fxjit-nativecc`, as the
  program's own (55, 63).
- (2) Tail calls between them: a staged loop of 10⁶ steps through the
  program's `apply1` runs on every machine (`tail-across.fx`; at HEAD a
  stack overflow on the native ones).
- (3) Compiling while native code runs, without aliasing: what a compile
  changes (its call-outs, the slot facts) is the compiler's
  (`direct::Compiler`, `with_compiler`), apart from the machine, whose
  own call-outs' table is made once and never moved; each FX-26 compile
  keeps its own call-outs (`FxCompile`), so that one made between its
  steps neither sees nor truncates them; the FX-26 driver's steps free
  functions (`fx_begin`, …), needing no machine.
- (4) A sealed module: its abstract types printed, within the module
  type, by their labels, as their binders say, in both printers
  (`k-var-shown`, `print_abs`), so that the type reads back; the Rust
  checker had the same flaw, unseen (`modules/nested.fx`'s type).

(5) in part (2026-11-01, `docs/research/heap-types.md`, step 3's first
part): a stage's type kept as a rep at its call site and imported, not
printed and read: `'1` against a module of 60 alternatives and 40
procedures 250 to 3.9 ms; s7st's `(define x 1)` 12.3 to 5.7 ms. And the
standard environment kept between stages (`check-staged`): 1.6 ms and
1.15 ms; a stage of `'1` against a small module 3 to 0.16 ms. Evidence by
rep too, the Rust checker's stage paths, and §206's generative types
(`heap-types.md`, step 3, done).

Left: staged code on the register-code machines of the cellular
convention (`fx-regs-*-cellcc`), which runs as cellular words (649 ms
against the program's 55: the program's words' register code is not the
staged words'), as it did before; and Heist's note on closures of many
free values, measured and noted (`docs/performance.md`: the step is at 8
here, where the procedure making one has no register code).

## 202. Types as heap data (the user's, 2026-11-01)

Types cross every boundary between type stores (a `stage`'s checker, run-
time evidence, a `.fasl`, a session) as printed text, read and checked
again where they arrive: identity by name (§201 item 4), time (§201 item
5, §200), size. The user's direction: types as heap data, an efficient
binary form for serialization, a readable one for debugging. The design,
for review before any code: `docs/research/heap-types.md` (reps: frozen
node tables, binders by position, abstract and generative types as keyed
constant objects; each checker's export and import; digests; the
migration in six steps; four open questions). Steps 1 to 4 done
(2026-11-01): reps, both checkers' export and import, `stage` and evidence
by rep, sessions' definitions by rep, a program's `.fasl`'s definitions by
rep and its stamps trusted (s7st's warm start 0.45 s to 0.42 s). Left: 6,
the text paths removed; and of s7st's start, the 359 forms run from source
each time (221 ms with its prelude's stage), which are not types.

## 203. Abstract types whose identity depends on what they declare (the user's, 2026-11-01)

An abstract type's identity as a function of its declared dependencies, as
a build system keys a step by its inputs: none (static), the arguments'
paths (applicative), a fresh nonce (generative), or what the program
names (this table), enforced as a sandbox enforces declared inputs, by the
free variables and the making effect of the sealed implementation. Today's
behaviour, generative per binding, is the default. The reasoning and what
the checker does now: `docs/research/heap-types.md`, "Abstract types, and
what their identity depends on". Left to design: the syntax, and how
applicative sharing is said. After §202's reps, whose keys this needs only
to be able to address.

A note (the user's question, 2026-11-01: decision diagrams): identity that
depends on *conditions*, not only on inputs, is a function from conditions
to representations, which a multi-terminal BDD is: its variables the
conditions, its leaves the representations' keys, canonical, so that two
sealings are one type exactly when their diagrams are one node; `(make #t)`
twice sharing `t`, `(make #t)` and `(make #f)` not, and a condition not
known statically leaving the diagram unreduced, generative, which is safe.
A way to state path-sensitive applicative sharing, near dependent types
(the checker must know the conditions). Ordered by keys, so the same in
every process; a DAG of nodes, so a rep. For this design to weigh.

The same question asked of constructors, not types (the user's,
2026-11-13): `docs/research/generative-types.md` §6.

## 204. `sexp-edit`: definitions inside a module file, and edits of many places (the user's, 2026-11-01)

The user asked why edits were made by scripts of text replacement, not by
`sexp-edit`, Lisp being made for tree edits; and that there be a paved
path. Two things kept them to text:

- **Where a definition is.** Most FX-26 files are one form, `(let* (…)
  (lambda (…) (module …)))`, so `sexp-edit edit FILE NAME` finds no
  definition in them (2026-11-01: `regcode-helpers.fx`'s
  `r-changed-args`); nor a binding of the conductor's `let*`
  (`stage-check`). Names should be found inside a module file's module,
  and a path should name a binding within a definition
  (`front-end-entries/stage-check`).
- **One change in many places.** A field added to a variant (`n-staged`:
  its type, three constructions, two `tagcase` patterns), a parameter
  added to a procedure and an argument to each call. Structural commands
  for those, over several files, applied all or none and re-read, as
  `edit` is.

A text edit that `check` would have refused (a list opened and not
closed) was made by a script that day.

## 205. A bloblet's values by their index, in the heap's API (the user's, 2026-11-01)

`make_frozen(kind, &[a, b])` takes a bloblet's values from 0;
`bloblet_slot(v, k)` counts fields from 1, field 1 the trailer, so value
`i` is field `i + 2`, and `bloblet_head(v).fields` counts the trailer. The
gap has been crossed wrongly at least twice (§201's `stage_native_fx`, a
product's fields read one off; `fixpt-reps`'s heap form, the trailer read
as the tag, 2026-11-01). The user: procedural abstractions that make it
plain. A first cut: `Heap::value(v, i)` and `set_value`, `values_len(v)`,
indexed as `make_frozen` takes them, and a product's and a sum's
(`sum_tag`, `sum_payload`, `product_field(v, label)`, labels from 1 as
FX-26 writes them); `bloblet_slot` kept for the runtime's own layouts,
and a tidy lint against arithmetic on its index outside `fixpt-heap`.
528 calls of `bloblet_slot` (15 of the form `k + 1`), most in
`fixpt-native`, `fixpt-engine`, `fixpt-runtime`: moved file by file.

**Done (2026-11-01).** `Heap::bloblet_value`, `set_bloblet_value`,
`bloblet_value_checked`, `bloblet_len`, `bloblet_values`; `is_product`,
`product_field`, `is_sum`, `sum_tag`, `sum_payload`; a fixed layout's run
of fields, `bloblet_fields_from` and `bloblet_count_from`; and on the
session's handles, `value`, `product_field`, `sum_tag`, `sum_payload`,
`Local::field` renamed `raw_field`. The lint (`fixpt_tidy::fields`): a
field accessor's index starts with a layout's constant, or the line says
`// fields:` and why (an instruction's operand, a program's field
number, a word's cells walked by a cursor). 208 findings at first: some
130 moved to values (every FX-26 sum and product read in Rust, global
cells by `GLOBAL_VALUE`, code bloblets' `CODE_SELF`, new), the rest
marked. Left: the FX-26 side, where the compilers make a product's field
`n` the machine's field `n + 1` (`%bloblet-ref`, `field`), a numbering
of the instruction set's, not of the heap's API.

## 206. Staging against a module whose type names a program's generative type (found 2026-11-01)

`(define-generative id int)`, a module whose procedures take and give an
`id`, and `(stage rt … '(get (make 41)) …)`: refused on both checkers'
paths, "`id` is not a type", since the stage is checked in the standard
environment alone, where the program's generative types are not; the rep
path declines a type with a constant and falls back to that text. To
stage against such a module, a rep must carry each generative type it
names, as the design says ("A type constant … with the representation too
for a generative type", `docs/research/heap-types.md`): its name, its
parameters and their variances, its representation (the checker sees
through it for shapes and a native convention's registers, so an opaque
one would not do); and the stage's checker must make it, once, under the
key the program's checker gave it, so that every stage against the module
takes it as the same type. A rep format change (`fixpt-reps`'s `Const`),
the export (`rp-ty`'s `ty-named`) and the import (`ri-gen-names`,
`rep-nodes`). The standard generative types (`vsubr`) need none of it:
both checkers enter them alike, under the same keys.

**Done (2026-11-01).** A rep's `named` node carries the definition,
`(gendef {params} binder… (variances v…) rep)`, shared and, for a
recursive type, cyclic; each checker's import makes a generative type it
has not got from it, once per import. On every machine (`generative.fx`).

## 207. A top-level definition's cost, and a `.fasl`'s definitions trusted (the user's, 2026-11-01)

What a `.fasl`'s definition costs at load now (`heap-types.md`, step 5) is
not its type but the path every top-level definition takes, parts of it
growing with what is defined already. In order:

1. **The shared path made cheaper**, for source runs too: indexes in place
   of walks of lists, in both checkers. `k-defs-without` walks every
   definition at each one (quadratic over a file; `defs.retain` in the
   Rust checker's `record` likewise); `k-find-desc` walks `k-dscope` at
   each type name looked up (a table of stacks a name, as `Bindings` is);
   the knot checks (`k-no-reaching-itself`, `k-kept-reading`) walk the
   globals. Measured on s7st's warm start: its 406 definitions from
   `.fasl`s (FX-26 checker 49 ms, Rust 24 ms at 2026-11-01) and its 359
   forms from source (221 ms).
2. **Then trusting measured properly**, in both checkers: a `.fasl`'s
   definition entered without its check, through a narrow entry each
   (binding, what is known of it, its record), not a second path that
   redoes a check's bookkeeping; `FIXPT_FASL_VERIFY` and a differential
   test (the checkers' state after a trusted load against a checked one,
   every global's type by rep, its known and fixed facts, its users) its
   safety. The first measure (2026-11-01) skipped only the Rust checker's
   check of the stand-in body, the cheapest part, and saved 10 ms of 0.40
   s: it does not say what trusting both checkers' whole check would save.

## 208. Benchmarks that say what the collector did while they ran (the user's, 2026-11-01)

A timing that does not say how many collections fell inside it can
mislead: step 6's last part (`heap-types.md`) timed a session's first step
1.5 ms slower on the evaluator, while the whole run was 10% faster and
allocated less; the cause looked like a minor collection that now landed
inside the timed span, found only by `FIXPT_GC_SUMMARY`, which counts a
whole run, not a span.

1. **The benchmark strategy**: each timing reads the collector's counts,
   major and minor (and words allocated, and time paused, where cheap),
   before and after what it times, and reports their difference beside the
   time; a comparison of two builds says when the counts differ, so that a
   difference of time is not taken for a difference of work.
2. **A paved path in Fixpt**: the counts given to FX-26 programs. The
   heap keeps them apart (`gc_count`, major, and `minor_count`), and the
   runtime has `%gc-count`, their sum, and `%gc-words-copied`, for Scheme
   and the tests; but FX-26's standard environment has neither (`clock`
   is all a benchmark has), and an eqtable needs none, its operations
   reading `Heap::collections` in Rust (`eqtable.rs`). So: the counts,
   major and minor apart, in the standard environment, and a library
   procedure that times a thunk and gives its time and those counts
   together, so that a benchmark written the easy way reports them out of
   the box; the benchmarks in use (the scratch `s201` ones, Heist's
   s7st timings) moved to it.

## 209. The FX-26 checker's base types after its interning table is begun again (found 2026-11-01)

`k-intern-reset` (`check-types.fx`, past `k-intern-budget` entries) lets
the interning table go, the base types with it, so a `ty-base` made after
it (a rep's import, `ri-ty-of`) is a new id, not `k-int`'s: a comparison
by id (`check-specs.fx`'s `(= r k-int)`) would then fail, as the Rust
checker's did before Heist's report (`fixpt-nat-int-from-fasl.md`). Not
seen to happen. Either the reset enters the base types again, or the
import finds them in `k-base` (which `check-reps.fx` does not see now).

**Done (2026-12-12; the user's, "address all actual bug in FX26"):**
larger than the base types. Tried with the budget made 200, so that the
table was let go many times in each check: the checkers disagreed on 240
test programs ("a t cannot be in a `oneof`: its shape at run time is not
known", and others), with the base types entered again after each reset
too. So the checker relies on one type being one id well beyond `(= r
k-int)`, though choice 149 (2026-10-28) took interning for only a cache.
And letting the table go saved only the table: its nodes stay in the
arena until the checker's reset. Now the table is begun again with the
arena alone (`k-reset`, ids from 0 again), never apart: no id outlives the
table that made it the one id of its type (`check-types.fx`'s
`k-ty-new`, `k-intern-reset`; the budget gone). The Rust checker has no
such budget. To fit, `check-types.fx`'s frozen-base helpers moved to
`check-types-arena.fx`. CLAUDE_CHOICES.md 139.

## 210. The cellular machine's code in its words' bloblets, as the native convention's is (the user's, 2026-11-01)

The intention all along (PLAN.md, Phase A′: "a code bloblet's suffix is
machine code, even for cellular code, where it is the inner
interpreter"), which history left half done: a cellular word is a code
bloblet in the heap's code area (`docs/research/code-stubs.md`), but its
suffix is a stub that enters `foreign`; what the cellular machine
compiles of it, and the interpretive loops themselves (`docol`, the
routines), are in the machine's own `CodeSpace` (`cellular.rs`'s
`NativeMachine`), reached through its table by slot, kept by weak
references and collected by copying into a space as large, of a fixed
256 MB. The interpretive loop is meant to be attached to the bloblet, as a
Forth word's code field is.

Found by its cost: `processes`' `an_attempts_failure_is_its_on_failures_value`
fills the space (2026-11-01, after the arm64 modules joined the front
end), a thread's machine keeping each live session's front end, some 74 MB
each, three kept sessions' and a fourth's past 256 MB; the code space has
no way to grow, and `install_bytes` takes a word's resume table with no
collection first. In the code area, a word's code would be its heap's,
marked and swept with it, the area sized as the heap is.

What it asks, to be worked out: what the dispatch by slot becomes (a
word's code reached from its bloblet, as a native call reaches a
procedure's); the resume tables (by `k`, now beside the code); the
machine's own code, once a heap's or shared; register code's adapters; and
what the code area's growth and the minors' scans of it (`TODO.md`'s
"Left: the minors") then cost.

**Done on x86_64 (2026-11-01)**: a compiled word's entry is its code, a
code bloblet in the heap's native part (`Heap::make_word_code`), run at
its reference plus `State::code_delta`, its resume table in its suffix as
offsets; register code calls a twin's entry, and an adapter jumps to it;
the machine keeps nothing of a word (no slots, no copying collection), its
code space its own code alone. `.fasl`s and the front end's caches let the
code go. `docs/research/code-stubs.md`, "A compiled word's code in the code
area too", with what it measured. **Done on arm64 (2026-11-01)**, the
same way: `generate`'s `NEXT`, `execute` and `enter_cur`, register code's
calls and `assemble_adapter`, in Rust and in `native.fx` and
`native-arm64-regs.fx`, the oracles agreeing; it compiles again. The
`far` that `assemble_word`, `assemble_register_word` and their FX-26
twins take is still there, unused. **Left**:
- **`docol` a code bloblet too**, so that every word's entry is code and
  `NEXT` need not test the tag (what compiled fib's calls pay, 0.77 to
  0.85 ns a cell); and, the user's further aim, one entry for native and
  cellular procedures alike.
- **Caches keeping compiled code**, measured: whether a cellular
  machine's start gains what mapping a larger image costs (142 MB to 59
  for the default machine's, 3 ms of its start).

## 211. Heist's R4: evaluating FX-26 inside the running editor (Heist's, 2026-11-01; 1 (dropping), 2–6 done; left: resuming what a budget cut off, macros)

Heist's `docs/fx26-for-yank.md`, "R4. Evaluating FX-26 inside the running
editor", for Yank's `M-:`, `C-x C-e` and init file: a persistent
environment, the host's modules imported with their types, every failure
as a value, `io` redirected, time slices, and macros. Heist's first slice
(`editor/eval.fx`) runs on `stage` and sessions (`docs/research/eval.md`);
what it found in Fixpt, to look at:

1. **Time slices** (their 5): a form that does not end hangs the editor.
   Run for N ms and give back what is left, to resume or drop; perhaps a
   process raced against a deadline, if an evaluation may run in one.
2. **`session-check`'s effect imported from a module is refused** ("`e` is
   bound as a Effect, and the description given is not one"): `eval.fx`
   writes the effect out.
3. **Staged code sees the module's values but not its types**, though it is
   checked "as `(with m code)` would be": `(desc t T)` in the module's type,
   and `t` is "not a type" to the code.
4. **A `poly` in an equi-recursive type**, instantiated, substitutes into
   the nested copy of itself too (a log holding commands of user code).
5. **A `poly` value must be pure, so reading a global of one is refused**;
   wrapped in a product it is not.
6. **A handler that resumes cannot be seen to delimit**: a global tag's
   region is named by user code's type; a tag made in a `letregion` has
   the resumed continuation free under a prompt whose type names the
   region. They work around it with a log passed as a capability.
7. And their 6, **macros** (`define-command` and the rest), which they try
   to do with procedures over tables first.

Done when R4's own test passes: `(define (f x) (host-insert! x))` then `(f
"hi")` in one environment, the host keeping `f` and calling it later, a
refusal and a fault each a value.

**2–5 done (2026-11-01)**, each with a test (`stage.rs`'s
`a_stages_effect_may_be_a_modules` and `a_sessions_steps_name_its_modules_types`;
`programs/higher-kinds/poly-in-itself.fx` and `poly-global-read.fx`):
- 2: `stage`'s and `session-check`'s effect is read as `(maxeff E)`, an
  effect, in both parsers: a `with`'s name, a module parameter's, and a
  `select`, each the module's effect. **Left**: a `proj` of any other
  `poly` whose effect binder is given such a name still reads it as a
  type (`parse_d` cannot know the kind); `(maxeff e)` there is the way.
- 3: a session's seed names its module's types, effects and abstract
  types as an `import` would (`stage::module_descs`, from the rep), and
  links them at once (`link_aliases`): linked first by a step's trial, an
  abstract type's alias held a node the trial's end took back (a panic).
  **Left**: a step that itself writes `(define-type x (select
  stage-module t))` of an abstract `t` may meet the same, unlinked.
- 4: a `poly`'s own binders shadow a substitution's (both checkers): in an
  equi-recursive type the `poly` met again within itself binds the same
  variables. The knot that was found where none is goes with it.
- 5: an effect of only global reads is generalizable (both checkers, and
  the typed-cells verifier): a `plambda` is erased, its body run once, and
  a global's read is the same whatever the binders. So a global of a
  `poly` type is given where one is wanted, and `(plambda ((r region))
  (proj base r))` is a `poly`. **Left**: the verifier does not verify a
  variable of a `poly` type generalized (a local's, before, as a global's
  now): `KNOWN_GAPS`. And a procedure whose result type is a `poly`,
  `(subr … () code)`, returning one is refused ("a (subr …) is expected
  here, and this is a code"): not looked at.

## 212. Review the `poly` changes of §211 (the user's, 2026-11-01)

For the user to go over with care: what `d144eeb5` changed about `poly`
types, and whether each fix is right, not only whether the suite passes.

1. **Substitution and a `poly`'s own binders** (§211, 4): `subst_memo`
   (`check.rs`) and `k-subst-memo` (`check-subst.fx`) now drop from the
   map the variables a `poly` binds, leaving the `poly` as it is if none
   are left. The claim: only a `poly` met again within an equi-recursive
   type binds variables already in the map, every other binder being
   fresh. Is that so everywhere a map is made (renaming, `proj`,
   `plambda` against a `poly`, a module's abstract types)? And is the
   knot refusal that went away (`poly-in-itself.fx`) truly spurious: a
   command in a list in `r`, each `poly` in its own region?
2. **Global reads generalizable** (§211, 5): `generalizable` (`check.rs`),
   `k-generalizable?` and `k-only-alloc?` (`check-expect.fx`), and the
   typed-cells verifier (`typed_cells.rs`'s `generalize`) let an effect of
   only `(read (globals …))` or `(read @globals)` through where a value is
   generalized, `plambda` bodies included. The argument: a `plambda` is
   erased and its body run once, and a global read depends on no binder.
   Does it hold for a global redefined, at another type or in a session,
   after the `poly` value was made; for `(read @globals)`; and for a
   global whose own type is not a `poly`?
3. **The first attempt, abandoned**: a `poly` variable compared by
   subtyping, not generalized, lost instantiation
   (`distinct_region_binders`, a `.fasl` test). Whether subtyping between
   `poly`s should take instantiation into account is a question of its own.
4. **What was left**: the verifier's gap for a `poly` variable
   generalized (`KNOWN_GAPS`, `poly-global-read.fx` `go`; a local's
   before; done 2026-11-23, §117); a renaming of the value's binders that broke a verified word;
   and a procedure returning a `poly`, `(subr … () code)`, refused with "a
   (subr …) is expected here, and this is a code".

**1 done (2026-11-01), drop only**: `(attempt-within ms e on-failure
on-timeout)` (`docs/fx26.md`, "`attempt-within`"): `attempt`, `e`
cancelled once its budget is seen spent, at a wait or a time slice's end.
**Left**: giving back what is left to resume (a preempted task is parked
already, so a handle to it could be); and the step limit, which is still
the form's.

**6 (2026-11-01): no change needed, found by Heist's own probe**
(`docs/requests/bench/eval/handler-local-tag.fx` in Heist's repository):
a handler that resumes works today, in a region of the turn's own.
The prompts around a resumed continuation do not delimit (it is free, its
type names the region), but the `letregion` that made the region and the
tag masks the control on it, so the turn does nothing another could see.
The probe was refused only because its `handled` declared `turn-eff`
without `(goto r)` and `(comefrom r)`; with them it gives its requests on
every machine but the evaluator (below). Test: `programs/run/deep-handler.fx`
(`fixpt-cli/tests/handlers.rs`, every machine, in an `attempt`). Found on
the way:
- ~~**The evaluator lacks standard procedures**~~ (done 2026-11-01):
  some seventy the checkers accept were "unbound variable" there. Now
  each is the evaluator's (`eval-prims.fx`'s `ev-more-prims!`: characters
  and strings, lists and arrays, data as read, vectors as `o-vec`, tables
  by identity as association lists by `eq?`), or, the compilers' own (of
  machine code and words: `tword-*`, `wcell-*`, `make-word`, `rep-*`,
  `disassemble` …), refused as theirs. Tests: `evaluator_standard.rs`,
  every standard name, and each found missing against the machines'
  answers. **Left**: `icell-get` and `icell-put!` as values (their forms
  run).
- ~~**An effect family applied as a description**~~ (done 2026-11-01;
  first noted, wrongly, as "in a `maxeff`", which works): `(proj run (rw
  @h))`, `rw` a `dlambda` to an effect, was read as a type and refused,
  "gives a description of kind effect, not a type". Both parsers now read
  `(f d …)` as an effect where `f` names a description function to one
  (`names_effect_fun`, `k-names-effect-fun?`). Tests:
  `higher-kinds/effect-family-given*.fx`.
- ~~**A better message would have saved Heist the trip**~~ (done
  2026-11-01): where control is beyond what a procedure's type expects,
  the refusal says when a `prompt` masks it and that a `letregion` making
  the region does (`check::UNDELIMITED`, both checkers). And "it may not
  end" is said only where the effect beyond what is expected is `spin`,
  not wherever the types say `spin` (Heist's refusal said it of control).
  **Left**: naming the prompt, and the free variable, that kept it from
  delimiting.

## 213. Explicit colons where something is declared a bound (the user's, 2026-11-06)
Not now. A possible broader revision of FX-26's syntax: an explicit `:`
wherever one thing is declared a bound or constraint on another, so a
declaration is told apart by how it is written, not by its position. It
came up over `define-syntax`, whose signature is known as one only by
being the form's second item (`typed-macros.md`, "The prototype, as
built"); a parameter's `(x : T)` is the one place FX-26 writes it now.

## 214. Identity by position, spans for provenance (the user's, 2026-11-06)
Decided: `docs/research/loads-and-places.md`, "Decided: identity by
position". Identity done in both front ends (2026-11-06, "Done: identity
by position"): `k` the walk's number, containment by structure; and
provenance, a span's expansion record, traced in `fixpt`'s messages.
`(many σ)` done (2026-11-06, `typed-macros.md`). Left: the printed
expansion's source map (waits for the expander in the front end written
in FX-26). An expression's identity becomes `(form n last)`, its number
in a walk of its form and its subtree's last, in both front ends and the
`Kth` bridge; the Rust checker's span-as-identity uses go; spans become
provenance with an expansion record. Then the printed expansion's source
map, then macros' `(many σ)` (`typed-macros.md`). Later, apart: caching
macro expansion steps.

## 215. A session's state by types, checked against facts (the user's, 2026-11-07; tabled)
Decided as the cheaper of two session states ("both, validated",
`docs/research/loads-and-places.md`, "Stage 2, decided"): each
definition's name and type, each type's definition, macro, load and
convention, by a type digest written in both languages; checked in
`validate` against the facts, as `path` is (where two occurrences share
its key and not the trees' one, their facts must agree). Tabled by the
user, 2026-11-07, after stage 2: the state by trees, the reference, is
done and is what every mode keys by.

## 216. The REPL's `,verify` loses what makes no form (found 2026-11-07)
The REPL keeps the program `,verify` verifies as the text of each form
that ran (`fx26.rs`, `program`), and a `define-syntax` runs as none (or as
its templates' hidden checks, whose text is the template's): so a session
that defines a macro and uses it verifies as `unbound variable` of the
macro. Found while making macros that make definitions, whose use is
several forms of one text (each added once since). Keep the text of each
entry's forms as written, those of an entry that failed up to the
failure.

**Done (2026-12-12; the user's, "address all actual bug in FX26"):** so:
the program `,verify` verifies takes each entry's text as written, up to
the first form the checker refused, in place of each expanded form's
text (`fx26.rs`'s REPL loop): a `define-syntax`, which makes no form, is
in it with the forms that use it, and a use of a macro that makes several
definitions from one text is taken once. Test: `dialects.rs`'s
`verify_at_the_repl_keeps_a_macro` ("unbound variable `twice`" before).


## 217. Lang items: the standard library's special names, tagged (the user's, 2026-11-08)
`listof`, `pairof`, `int` and the other built-in type constructors are a
fixed list the parser reads by name in head position (`TYPE_FORMS`), while
the same names alone are looked up in scope: `(listof listof)` under a
binder named `listof` is the built-in list of the binder. Proposed: a real
`#%fx` module with source, its special items tagged (Rust's lang items), so
that the names are ordinary bindings and the checkers, compilers and
runtime find each special thing by its tag. Design, sorting of today's
built-ins, open questions and stages: `docs/research/lang-items.md`. To be
discussed before building. Binders of descriptions treats `TYPE_FORMS` as
syntax meanwhile, and the reserved-words fix does not reserve them.

## 218. Nothing may bind `#%fx`, `#%toplevel` or a qualified name; both checkers let it (found 2026-11-08)
`docs/fx26.md` says of `#%fx` and `#%toplevel` that nothing binds or
defines them, but both checkers accept `(lambda ((#%toplevel int)) 1)`,
`(define #%fx 3)` and `(define-type #%fx int)`. The binding is inert, as
`(with #%fx n)` and `(with #%toplevel n)` go by the spelling, and a
binding of `#%toplevel:x` likewise is never what `#%toplevel:x` reads; but
the rule the docs state is not the one checked. Refuse every `#%` name as
a binder or a definition's name, value or description, in both checkers.

**Done (2026-12-12; the user's, "address all actual bug in FX26"):** both
front ends refuse a `#%` name where it would be bound or defined, saying
"`#%fx` may not be bound or defined: a `#%` name is the language's": each
expression's binders as it is parsed (a `lambda`'s parameters, a `let`'s
and `letrec`'s, a `tagcase`'s, a module's items: `parse.rs`'s
`parse_exp_syn` over `parse_exp_syn_made`, FX-26's `parse-exp` over
`parse-exp-made` with `parser-forms.fx`'s `exp-bindable!`); each top-level
definition's name, a value's, a type's, an effect's, a generative type's
or a convention's (`top.rs`'s `top_names_bindable`, in `top_syn` and
`declare_ahead_syn`; FX-26's `parse-made` with `tops-bindable!`); and a
`plambda`'s or `letregion`'s binders (`parse.rs`'s binders,
`check-read.fx`'s `k-bindable`). `(with #%fx n)` as before. Test:
`checker.rs`'s `nothing_binds_a_hash_percent_name`.

## 219. `define-datatype` as a macro, the macro system's spike goal (the user's, 2026-11-08)
A user macro whose uses expand to what the built-in `define-datatype`
does. It needs repetition that splices into one form (ellipsis in
patterns and templates, primitive, not sugar for recursion: the variants
make one `sumof`, the fields one parameter list, with fresh names per
repetition) and a name that is both a label and a value's binder (a
syntax type `tag`, or keyword constructors instead). Design, acceptance
tests and the user's two choices: `docs/research/datatype-macro.md`.
Decided (the user, 2026-11-08): ellipsis primitive; keyword constructors,
none as values. Built the same day: ellipsis, keyword constructors,
macros that make descriptions, and `define-data` (the spike passes,
`macros/define-data*.fx`). Left: the family form, and the changeover of
`define-datatype`'s programs to keyword construction.

## 220. The verifier and a dependent `lambda` called where it is written (found 2026-11-08)

`((lambda ((o ordered) (a (select o t)) (b (select o t))) (if ((with o
less) a b) b a)) int-order 3 5)` checks (both checkers agree, it runs to
5), and `fixpt verify` leaves the call unverified: `(nat 5) is not
within t`, `o..t is not within int`. The same procedure bound by a
`define` of its dependent type, `(subr pure ((o : ordered) (select o t)
(select o t)) (select o t))`, then called, verifies
(`modules/functor-max.fx`); so does the direct call whose body has no
`with`. Not yet looked into; a guess: the verifier's reading of a call of
a lambda in place does not take the module argument for `o` in the
parameters' `(select o t)` once the body opens `o`. Found while testing a template's `(with m
name)` (`macros/with-value.fx`, which binds by `define` instead).

**Done (2026-12-12; the user's, "address all actual bug in FX26"):** two
gaps, neither the checkers' (they gave the lambda its dependent type,
`(select $1 t)`, and refused a wrong argument). (1) Both compilers made a
lambda applied where it is written a `let` of its parameters, no closure
and no call: its body is of the first parameter's types as opened
(`o..t`), which only a call instantiates from its arguments, so in the
`let` the verifier had `3` where an `o..t` was wanted, with or without a
`with` in the body. Now a dependent lambda (a parameter's written type
selects from an earlier parameter, or a path from one) is called, not made
a `let` (`cellular.rs`'s `dependent_lambda`, `compile-facts.fx`'s
`c-dependent-params?`, by one rule, so both compilers make the same
words). (2) A call of a dependent procedure given a global's module of an
abstract type, reshaped to the parameter's type, did not verify however
the procedure was bound (`(f c seven)`: "c..t is not within t"): the
reshaped module, made of the global's fields, had a fresh abstract type.
Now each of its abstract types is the global's of that name, where each of
its members is the global's member of the same name, as a reshape picks
them (`typed_cells.rs`'s `unpack`; and a binding's own module, or a path's
from one, its path's variables). Tests: `modules/functor-max-in-place.fx`
(5), `modules/dependent-global-arg.fx` (7), both verified;
`modules/dependent-later.fx` still verified, now through the call.

## 221. Signatures inferred: what is not yet (the user's, 2026-11-08)

`syntax-rules` with its signature left out (`docs/research/typed-macros.md`,
"Inferred signatures"). Not inferred, so written:

- A part in a list by ellipsis whose elements are each in the scope of
  those before: a pattern's binders through a template's `let*` of them by
  ellipsis, `((_ ((x e) ...) body) (let* ((x e) ...) body))`. The walk finds
  the repetitions before (`Level::Earlier`); the signature would be a
  ribcage's list, `(mu c (union (export () (cage)) …))`, made for the
  pattern's ellipsis.
- Typed holes; a signature in part, `_` where it is inferred.
- What `((_ f) f)` makes, and a tag placed only at an application's head,
  `(t e)`: a template alone does not say. Taken: an expression, an
  application.
- Showing the signature inferred without a refusal: the REPL, `fixpt
  check`.
- Clauses whose shapes overlap, as `syntax-rules` tries them in order:
  built 2026-11-14 as a signature of a member per clause, `(clauses σ₁
  …)`, and taken out the same day (`typed-macros.md`, "Rejected: a
  signature per clause": a use's binding structure is its syntax's and its
  signature's, never its clause's). Inferred instead where shape tells the
  clauses apart, a `oneof` of their whole shapes (`union` now written
  `oneof`); overlapping clauses that place parts differently, refused. The
  literal that overlaps a datum (`else` in Heist's `string-cases`): by
  trailmarks, built (`typed-macros.md`, "Trailmarks").

## 222. A `syntax-rules`' literals matched by meaning (found 2026-11-08)

A literal is matched by its name (`macros.rs`'s `matches`, the `Mode::Use`
fit of `(literal name)`): a reserved word is safe, since nothing binds it,
but another, `for-sum`'s `in` (`macros/infer-literal.fx`), matches a use's
local variable `in`, and misses an alias of `in` another macro's template
passed on. Clinger and Rees's `match` and Hanson's `identifier=?` compare
meanings: the use's environment's against the macro's
(`docs/research/typed-macros.md`, "Syntactic closures: what an expansion
means"). Both front ends.

**Done (2026-12-12; the user's, "address all actual bug in FX26"):** by
eaf634ee (2026-11-14), which made a `syntax-rules`' literal a trailmark, a
binding, `(define-syntax in (trailmark))`, matched by its binding in both
front ends; this entry was not marked then. Both of its cases now run so:
a local variable `in` is not the trailmark (`macros/trailmark-shadowed.fx`,
refused, "no clause of it matches"), and an alias of `in` another macro's
template passes on is (`macros/trailmark-passed-on.fx`, `(2 4 6)`).

## 223. A repeated binder's atom is one repetition's or every one's, unsaid (found 2026-11-08)

A soundness hole in the ellipsis checking (both front ends). A pattern
binder under an ellipsis is one atom, `v`, in the environments compared
(`Aligner::placed`): a signature naming it inside its element means that
repetition's `v`; a template's `(lambda ((v int) ...) …)` binds every
repetition's. So this is accepted, though each `step` is placed in the
scope of every `v` and its signature says its own alone:

```scheme
(define-syntax my-do
  (((export (bvar expr (import expr (rho (A var)))) (rho (A var))) ...)
   (import (expr expr) (rho (A rib)))
   (import expr (rho (A rib))))
  (syntax-rules
    ((_ ((v init step) ...) (test res) body)
     (letrec ((loop (subr spin (int int) int)
                    (lambda ((v int) ...) (if test res (begin body (loop step ...))))))
       (loop init ...)))))
(my-do ((i 0 (+ i 1)) (acc 0 (+ acc i))) ((= i 5) acc) #u)
```

By the signature, the `i` in `acc`'s step is not the macro's; the
expansion binds it.

**Fixed** (2026-11-08, both front ends): the atom says how many lists by
ellipsis gathered it (`Atom::Var`'s third field, `atm-var`'s), 0 its own
repetition's, 1 every repetition's, as a list's export gathers its
elements'; environments compare it, a reference's lookup by name does
not. Inference says each binder through as many lists as gathered it.
Tests: `macros/ellipsis-every-scope.fx` (refused), `ellipsis-own-scope.fx`,
`ellipsis-letrec-scope.fx`, `infer-do.fx` (refused).

**Left**: `do` is now refused, honestly: Herman's addresses cannot say a
part in an element sees every element's binders while the element's other
part sees none (nor can contract notation C: `typed-macros.md`, "Three
notations"); saying it needs named scopes (Ott's; Pombrio et al.'s
conclusion), a design of its own.

## 224. A wait on a private region masks to nothing: neither `spin` nor a wait shows (found 2026-11-09; fixed 2026-11-09)

A soundness gap in what `spin` promises (both front ends, and the cells'
verifier). `mask_keeps` (`check.rs`) drops `(await r)` and `(receive r)`
where nothing outside sees `r`, so a procedure that makes a private I-cell,
spawns a process to fill it, and awaits it may have the effect `pure`. Yet
it waits on the other process, and never ends if that never fills the
cell. A type without `spin` is trusted to end, and a masked `pure` is
claimed to the expander as `pure`. Shown (2026-11-09), in both checkers:
`(define stuck (subr pure (int) int) (lambda (n) (let ((c (the (icell int
@q) (make-icell)))) (icell-get c))))` is accepted, and `(begin (stuck 1)
7)` fails with a deadlock on every machine tried (native, the Scheme VM,
the cellular machine in Rust). So a `pure` procedure does not end. The
call is kept, not dropped, so nothing is miscompiled yet; but the type
is wrong. The fix, the user's (2026-11-09): masking leaves `spin`
behind where it drops a waiting atom, since a wait on something private
is, from outside, unbounded internal work. `spawn` dropping a process's
place leaves nothing, as the spawner does not wait. See
`docs/research/effect-markers.md`. Later, perhaps: a proof that a wait is
fulfilled (a substructural account of who fills an I-cell, say) would
let masking drop it with no `spin`; not now (the user's, 2026-11-09).
Fixed: masking, freezing and substitution leave `spin` where they drop a
wait, in both checkers (`Effect::waits_dropped`, `k-waits-dropped`); the
cells' verifier too, which now counts the globals its closures' words
name as seen, as the checker does (`globals_named`): without that it
dropped `par.fx`'s awaits on a global's I-cell and found a `spin` the
checker had not. `key-or-message.fx` says `spin` now. A declared type
that leaves the `spin` out is refused saying why: "it may not end: it
waits, (await @q), on what nothing outside it sees" (`waits_spun`,
`k-waits-spun`). Left: an await dropped by substitution (`icell-get` at
`const`) says no why; and no wait is known fulfilled, even one whose cell
the same expression fills first, which a proof of fulfilment would let
masking drop with no `spin`.

**Done (2026-11-09):** as said above; marked so on 2026-12-12.

## 225. The `io` capabilities that sometimes wait, split (kayak's request, 2026-11-09; done 2026-11-09)

For effect markers (`docs/research/effect-markers.md`), each capability
must either always wait or never wait. Three do not: `(io clock)` is
`clock` and `sleep-until`; `(io stdin)` is the reads and `stdin-ready?`;
`(io process)` is `process-exit` and `process-write`, which wait, and
`process-output`, `process-status` and `process-news`, which do not. Split
each (spellings open: `(io sleep)`, `(io process-wait)`, the stdin
query's), in both checkers, the `io` table of `fx26.md`, and the
annotations it breaks, kayak's included. The file operations refuse what
is not a regular file (or a directory, for `list-dir`), so that
`fs-read` and `fs-write` never wait on another party.

Done (2026-11-09), compatibly rather than split (the user's): each kind
stays the whole, and gains a part that never waits, within it
(`IoKind::wider`, `k-io-wider`): `(io clock-read)`, `(io stdin-poll)`,
`(io process-control)` (start, close-input, signal, output, status,
news). No annotation breaks, Heist's (14 files) and kayak's included.
`read-file` opens without waiting and refuses what is not a regular
file; `write-file` renames a file written beside, and `list-dir` of a
FIFO fails at once, so neither could wait. `programs/io/io-parts.fx`,
`io-part-sleeps.fx`.

## 226. Effect markers, and bounds on effect variables (kayak's request, 2026-11-09; `within` done 2026-11-09)

Markers, derived from an effect's atoms by a fixed table: `nonblocking`
(no waiting atom: `(receive r)`, `(await r)`, `(io clock)`, `(io stdin)`,
`(io process)`, `(io stdout)`, `(io stderr)`), `terminating` (no
`spin`), `deterministic` (no `nondet`), and `wait-free` (`nonblocking`
and `terminating`). Bounds on a `poly`'s effect variable: `(e effect
(within E))` and markers, `(e effect (within E) wait-free)`, checked at
each instantiation, assumed in the body, closed under `maxeff`, and
carried by `(effectbound e)` and `given`. Both front ends. Needs §225
for the markers; `within` does not. `docs/research/effect-markers.md`.

Done (2026-11-09): `within` bounds, in both checkers (`docs/fx26.md`,
"Bounded effect variables"; `programs/higher-kinds/effect-within*.fx`):
parsed, printed, kept by reps and `.fasl`s; each instantiation checked;
`e` within its bound wherever effects are compared; `poly`s compared by
`F<:`'s rule. Left: markers, waiting on whether they are cofinite effects
(the note's option); a binder only a bound mentions, found from it; the
bound in `effectbound` evidence and `given`.

## 227. `effect-case`: effect evidence tested, and its variable narrowed (kayak's request, 2026-11-09)

`(effect-case er ((wait-free) …) ((within E) …) (else …))`, `er` an
`(effectrep e)`: tests the effect the evidence describes at run time,
and in a branch that passes, `e` has that bound or those markers, as a
bounded binder's has (§226). In place of kayak's `rep` supertype and
`effect-within` syscall. Both front ends. `docs/research/effect-markers.md`.

## 228. Procedural macros, a prototype: explicit renaming and syntactic closures (the user's, 2026-11-09)

Built in both front ends, to compare writing macros three ways:
`er-macro-transformer`, `sc-macro-transformer`, `rsc-macro-transformer`
beside `syntax-rules` (`docs/research/typed-macros.md`, "Procedural macros,
prototyped"; tests `tests/programs/procedural/`). A transformer is FX-26
code over `datum`s, checked and run by a session of its own
(`macros/procedural.rs`; from FX-26, `%macros:expand-procedural`); hygiene
by aliases, `%~N:x`. Left: `capture-syntactic-environment`; `compare` and
`identifier=?` by meaning, not name (§222); a transformer that sees the
program's own definitions (phases); contracts, checked at each expansion
(the note's proposal); a transformer run each use is checked again each
use, which a definition's compiled transformer kept would not need.


Contracts (2026-11-14, the user's: "take the syntax-rules shapes on
macros and apply them to procedural macros", checked as expansion
commuting with α-renaming): built, both front ends. A contract is the
signature, as `syntax-rules` writes it; the use aligned with it; each
expansion run again with the use's binders fresh through their scopes,
held to placement and commutation, by default (`FIXPT_MACRO_CONTRACTS=0`
not). `typed-macros.md`, "Decided: procedural macros checked by their
contracts". Next there: contracts for macros that make definitions or
descriptions; then the transformer in the front end's heap, phases kept
apart by namespace, and `for-syntax` imports (decided with the user, in
that order; the user's, 2026-11-14: the heap first, since it settles what
a transformer sees).

A transformer compiled once (2026-11-14, the heap's first step): each use
used to run, in the transformers' session, `((the T code) (quote form)
…)`, the transformer's whole text checked and compiled again. Now
`procedural::define` defines it there where its macro is defined (in place
of the check that compiled it and threw it away; the user's question), a
global of its style's type, `%transformer:k`, keyed by its style and text
(both front ends define each macro: the second finds the first), and
`procedural::apply` calls it on each use's form; the expander written in FX-26 asks for the same by its
`%macros:expand-procedural`, requests (`%define STYLE`, the text; `%apply
STYLE MADE LENGTH`, the text, the form) in place of programs, so both front ends run the one
compiled transformer. `procedural/returns-its-input.fx` (1000 runs before
its limit) 0.95 s to 0.53. What is left of each run is the call's own
program, read, checked and compiled, and the answer printed and read back:
what the transformer in the front end's heap would save.
## 229. ~~A quoted list's length is how deep every phase recurses~~ (found and done 2026-11-09)

Both parsers rewrote `'(a b c …)` as `(cons a (cons b (cons c … nil)))`, so
a list of n elements was calls nested n deep in every phase. A list of
some thousands overflowed a release build's stack. The user's decision: a
constant node of its own. A quoted list, dotted list or vector, and each
part of a quasiquote no unquote reaches, is now one leaf, `(%datum x)`
(`Exp::Quote`, `e-quote`). It is typed the standard `(listof datum
acyclic)` for a proper list and the standard `datum` otherwise, whatever
the program binds those names to, and each compiler makes it once,
interned. `%quote` is gone. The heap's `intern_datum` and the walks the
FX-26 code makes over a constant loop down a list's spine. A bignum or
ratio in a quoted list or vector is refused, as a bytevector was. Test:
`datum/quote-constant.fx`, a list of 3000.

The evaluator written in FX-26 interned into a list it searched, so a
long quote cost it quadratic time (80 s for 50 000). It now interns into
a table hashed by a datum's interned parts, as the heap does (0.4 s).

Left: the datum boundary for procedural transformers (§228) can hand these
constants over as they are.

Left from the stack work: the checker written in FX-26, whose depth is each
machine's. (The frame debts are taken out, 2026-11-15: at opt-level 1 in a
debug build they held nothing the stack budgets do not.)

## 230. Debugging a procedural macro: what channels to give (the user's, 2026-11-09)

Decided (the user, 2026-11-14): both an expander trace and notes. A
switch outside the transformer (an environment variable, a REPL command
naming macros) makes the expander say each call's input and output datum
with its place; and a transformer may return notes of its own beside its
output, which the expander shows when asked. Not built. Was: to discuss.
A transformer is a pure subroutine from datum to
datum (§228): no I/O, no global state it may write, and its input a
datum, so there is no 3-D syntax either. Every way a Schemer would see a
transformer's intermediate steps, or just print while debugging one, is
refused by the types and effects. That is coherent, which is good, but it
is frustrating to use. The options are open: something outside the
transformer that the expander does (a trace of each call's input and
output datum, say, behind a flag), an effect that only a debugging build
grants, a transformer returning its notes beside its output, or something
else. No shape is chosen yet.

## 231. ~~Catching obvious macro mistakes, a transformer that never ends~~ (the user's, 2026-11-09; built 2026-11-14)

Decided (the user, 2026-11-14): a cycle check, with fuel behind it. Each
expansion chain keeps the (macro, form) pairs it has expanded; a use that
comes back to one is refused, naming the macro, its definition and the
chain; and a depth limit, its message naming the macro and the last
uses, catches what changes each time. No static analysis yet.

Built, both front ends (`Macros::enter`; `macros-procedural.fx`'s
`use-entered?`). The chain is the uses an expansion is inside, at its
place or within what a use made; a use the same, part by part, as one of
them of the same macro is refused at once, "this use of `m` is one it
was expanded from, unchanged[, through `pong`]: its expansion would never
end", the notes below it the expansions it is in, which name the
definition's templates (expansion is deterministic, a transformer pure,
so the same use expands the same way again). A form is counted, its
parts, only where a use of its macro is around it, and compared part by
part only with one as large, so a use that changes each time costs a
count. Behind it, as before, 10000 uses for one form (now said: "…
10000 uses expanded in one form, the last of `t`, inside `t`, …"), and a
depth of 1000, each use in the expansion of the one before ("its uses are
1000 deep, …"). A use quoted in the output, `(quote ,form)`, is not
expanded, so not one that comes back. Tests: `macros/loop-*.fx`,
`procedural/returns-its-input.fx`, `quotes-its-input.fx`. Not yet: a
form with a vector, a real, a ratio or a bytevector in it is never the
same as another, atoms compared as a pattern matches them (such a use is
caught by the depth instead).

Looked for only when a limit is reached (the user's, 2026-11-14, on
why a long list recursed over costs n² parts counted; built the same
day): `Macros::enter` (`use-entered?`) keeps the chain and its counts and
nothing more, and where the fuel is spent or the depth reached,
`limit_error` (`limit-failed`) looks along the chain for its outermost use
that is, part by part, one of the same macro it is inside: the use the
check at each use refused, refused so, with the same message at the same
place; else the limit's. Sound for the reason the check at each use was:
expansion deterministic, a transformer pure (the user's), so a use that
came back unchanged is still in the chain when the limit is reached, and
the first such is the first the eager check met. Each entry's parts
counted once there. What it costs: a loop runs to the limit first
(`procedural/returns-its-input.fx` 0.95 s, from 0.11, its transformer run
1000 times); what it saves: every expansion's count of its uses' parts.
Brent's method and fingerprints (below) no longer needed for it.

Both limits set by the environment (the user's, 2026-11-14: "I cannot
predict how downstream consumers might use macros"): `FIXPT_MACRO_DEPTH`
and `FIXPT_MACRO_USES`, each a whole number from 1 to 1000000000, set
empty as unsaid, read for both front ends by one function
(`fixpt_runtime::syscall::macro_limit`; FX-26's `%macros:limit`) as each
form's expansion begins; another value refused at the form, "`FIXPT_MACRO_DEPTH`
is `abc`: a limit of macro expansion is a whole number from 1 to
1000000000". Tests: `fixpt-cli/tests/macro_limits.rs`. `%macros:limit`
is the expander's own way in, so that a switch could set a limit later;
a program reads the environment with `get-environment-variable`, of the
effect `(io env-read)` (the user's, 2026-11-14; nothing sets a variable,
which in Rust is unsafe while another thread may read them; tests:
`fixpt-cli/tests/environment.rs`).

Deeper than 1000 was slow (measured 2026-11-14, `(count 0 x …)`, one use
per element, each dropping one: `fixpt check`, release): FX-26's checker
0.75, 7.4, 56 s at 500, 1000, 2000 deep, nearly cubic; 5000 deep past
300 s; 20000 deep the nursery full ("the nursery is full: 2 words more",
a panic). Found (`FIXPT_GC_TRACE`, and `perf` with `FIXPT_PERF_MAP`): each
minor collection copied nearly all of its nursery, 5.4 G words in all at
2000 deep, of `append` in `addr+`, from `fill-shape`: a use aligned with
its signature (mode 2) gave each node its path from the root, a list
part's as long as where it is, made by appending, so O(n²) for a use of
n parts. A use's paths are never read (`first-match` matches its syntax,
and the nodes are reset before the next), so now none, in both front ends
(the Rust aligner's a `Vec<bool>` cloned per part, the same, cheaper).
After: FX-26 0.24, 0.93, 4.0, 26 s at 500, 1000, 2000, 5000 deep; Rust
0.36, 1.4, 5.6, 35 s; both quadratic, what a use checked whole against
its signature costs (`fits_rest`, `fits-within?`, and `mark_of`'s
hashing); the collector 0.5 s of it at 2000, from 31 s. Not yet: the
crash at 20000 deep, a panic where the heap should fail the run saying
so; a program's walk (mode 3) in Rust still clones each part's path (FX-26
keeps it innermost step first, one pair a step).

If deeper chains matter (the user's, 2026-11-14, weighed): the chain
holds no copies, each entry a use the expander is still inside, so its
storage is the recursion's; what costs is looking at each new use's form,
in its size, which makes a form that grows each time quadratic. Two ways,
not taken yet: Brent's cycle finding along the path of uses (each use
compared with one checkpoint ancestor, moved as the depth since it
doubles; a loop starting after μ uses, of period λ, caught within about
2(μ+λ), so later, and "through …" from the period found), which saves the
scan of same-macro ancestors but not the look at the form; and a
fingerprint, each part's hash and size made once as syntax is read or
transcribed, so a use's costs nothing, after which the depth could be
10000 again (both front ends' syntax builders).
Was: to discuss. An `sc-macro-transformer` can easily return its
input `expr` as it is. The expander then expands the same form again,
forever. Ruling out "the output contains the input" is too strong:
`` `(quote ,expr) `` puts `expr` in the output legitimately, since it is
quoted there and not expanded again. Whether `expr` appears is not the
question; the question is whether it appears again *in a position that
gets expanded*, unchanged, under the same macro. Ideas to weigh: noticing,
at expansion time, a use whose expansion is the use itself (or comes back
to it) and saying so where the macro is used and defined; a depth or fuel
limit with a message that names the macro; or something static over the
transformer's body. Either way, the message should name the mistake, not
just an exhausted stack.

## 232. Binding shapes: a module's names known before its types (the user's, 2026-11-10)

Design: `docs/research/binding-shapes.md`, from Heist's request that module
files use macros (`heist/docs/requests/fixpt-macros-from-heist.md`, item
1). `with` and `include` bind by a module's type, known only after
expansion, so the expander cannot see every binder, and a file's own
macros were refused. A module's *shape*, its names by namespace, is read
from the syntax (or written, `(modnames …)`, named by `define-syntax`),
and the checker confirms each module's type has exactly its shape's names.
Answered: refusing `with` of a module of no known shape; macros not in
shapes yet (the 2026-11-08 leaning stands); `import-with-syntax` stays;
leaving names out of a `modnames` seals; a shape named by `define-syntax`
(2026-11-10).

Stages: (1) every form's binding structure, and a walk held to the
checkers': **built 2026-11-10** (`scope-forms`, `Mode::Program`,
`tests/scopes.rs`), Rust alone. (2) The walk in the FX-26 expander too;
shapes for module values, `with`'s type names by shape, the checker's
check, `modnames`. **Begun 2026-11-10**: in Rust, every module's shape read
and written into the forms that open it (`#:shape`), held to its type by
the checker (`macros/shapes.rs`); the walk made linear and of no stack.
A module of no known shape refused (none in the suite's programs that
check, nor in Heist's). What a form opening a module carries is the names
references in its scope found it gives, `#:relied` (subsumption); what
they took to be outside, the checkers find themselves (2026-11-10, with
`include` and `with` read innermost first, type names as values); the
walk's shapes are environments of environments, functions' parameters
included; about 4.5 s of a 56 s cold check of the front end's sources.
To investigate (the user's, 2026-11-10): shapes written up front
(`modnames`, `moduleof`) and confirmed lazily, as asked. They would save
computing a module's shape (some 12% of the 4.5 s), not the walk of each
file, which its own records (and step 3's renaming) need; more where a
file is loaded for its shape alone, through a type, and not parsed. **The
FX-26 front end, 2026-11-10**: the same records written (all 110 test
programs with one), read and held by its checker alike; a global's shape
from the FX-26 checker's types (the user's choice); the walk made linear;
`with`'s fallback for a name defined nowhere retired in both front ends.
`(modnames …)`, 2026-11-10: named by `define-syntax` (the user's), sealing
as `moduleof` does; not yet a module inside to fewer names (neither seals
one: a reshape inside a value). **Step 2 done.** (3) Renaming hygiene with `with` and `include` as
visible binders; a file's own macros (Heist's (a)); `import-with-syntax`
in module files and of files with parameters ((b), (c)). (4) Later:
top-level `include` without the driver; macros in shapes, if revisited.

Also from Heist (2026-11-10), not yet done: quotes checked against their
expected type (the user's yes); `,@` of a `datum`; `datum-proper-list?`
narrowing; a standard `map`; `when`/`unless`; the message fixes (macro
refusals called read errors, `product`'s labels, `(define sum …)`);
`syntax-rules` ellipsis tails, literals telling clauses apart, a
recursion's signature suggested, tagcase clauses in signatures; `nestof`
and a negatively bounded type variable (to discuss).

## 233. ~~The arm64 assembler pieces' test: its fix to merge~~ (the user's, 2026-11-10; merged 2026-11-11)

`fixpt-fx26::native_direct_arm64 the_assemblers_pieces_as_the_rust_compiler_makes_them`
fails in a debug build, on any host: it asks for `continuation_code(n)`
with `n` 10 and 37, past the machine's own call-outs (`OWN_CALLOUTS`),
whose field the continuation procedure's code has none of, so
`Asm::finish`'s assertion fires ("a call-out's field not given"); in a
release build both sides compared two placeholders. The fix is on the
branch `fix-callout-fields-in-asm-pieces-test` (`a4563ec5`, from
`bc0a119f`), test-only: the continuation code for `0, 7, 9` alone, as
x86_64's twin of the test has it. Merged on the user's word, 2026-11-11
(`47623b7e`).

## 234. The expander's environments abstract, and indexed (2026-11-11)

`macros-env-types.fx`, `macros-env-list.fx`, `macros-env-indexed.fx`: the
environments the FX-26 walk resolves names in, behind their operations
(`env-within`, `env-lookup`, `env-any-shape?`, `env-levels`), one
implementation chosen by the `load-module` in `macros-nodes.fx`. The
indexed one makes each import's ribs one level, a tree by name, where the
list walks a rib for each of a module's items: a module of `n` items cost
`n` for each name looked for in it. Not yet: a test holding the indexed one
to the list one on every test program (the user's: keep both).

## 235. A sealed module's names in a module file, and an abstract type of a module a file makes (2026-11-11)

- In a module file, `(import m x)` of `(define m (the (moduleof (val x int))
  (load-module "f.fx")))` is refused (`` `x` uses `x`, before it is made ``):
  the file's `import`s are expanded after its shapes are written
  (`Checker::read_module_file_at`, `expand_datatype`), so the `with` each
  makes has no record; one written by hand works, and so does an `import`
  of an unsealed module. At the top level, expansion comes first. To expand
  a module file's imports before it is shaped, in both front ends.
- A type `define-generative` makes, in a module a file makes (a functor's
  application, `(proj (load-module …) rs …)`), cannot be named in that
  file's own type (`` mentions `m..t`, which is not known outside the module
  ``); a datatype can. `macros-env-*.fx` keep `env` a datatype for it.

## 236. Calls counted in native register code (2026-11-11)

`FIXPT_PROFILE_CALLS` set: the x86_64 machine's register words count each
call by its site and the word entered (`fixpt_native::profile`); with
`perf`, which names our words but cannot walk their stacks, who calls whom
and how often. About 2.2 times slower when on; nothing assembled when off.
Not yet: arm64's register words, native-convention procedures, stack code;
a report from the CLI.

## 237. ~~REPL start checks and lowers the eager reader every time~~ (the Mac team's, 2026-11-11; done the same day, and since §262 the reader runs compiled)

REPL start went from 0.10 s to 0.37 s since 10-28, on every machine, with no
input: each start checks and lowers the eager reader from source
(`load_own_reader`, `load_reader_alone`, `load_lowered`), and since 11-07
`reader.fx` reaches the macro modules through `parser-top-module`, for the
drivers' and `tests/scopes.rs`'s entries (`program-walked`,
`program-shaped`, `expansions-made`, …), so every start checks that graph.
Their proposal: cache the lowered reader (`Compiled.code`) at run time,
keyed by `FIXPT_BUILD_HASH`, as the front end's register code is; `fixpt
prewarm` makes it. Or move those entries out of `reader.fx`. Check: `fixpt
--machine rs-scheme-vm repl`, empty input, user time, best of 3, before and
after; `dialects fx26_machines_by_name`, `help
fx26_apropos_searches_every_namespace`, `native_reach
a_definition_calling_itself_in_tail_position_loops`, alone.

Done (2026-11-11), the second way: the first does nothing, since the
parser itself loads the expander, its walk and its shaper (`parser-top.fx`),
which it needs; the entries only name what it loads (without them, REPL
start was 0.79 s user as with them, x86_64 Linux, release). Now
`load_lowered` keeps the lowering it made, once its licence is checked, in
the user's cache directory (`front-end-reader-KEY.code`), its key a hash of
the text, the prefix and the build, and reads it back there, neither
checking nor lowering again; `fixpt prewarm` makes it; `FIXPT_NO_CACHE`
turns it off. REPL start 0.80 s to 0.15 s user (0.10 s at 10-28): what is
left is loading the lowered Scheme, and the process's own start.

## 238. Caching across the board (the user's, 2026-11-11)

"We need to be doing more aggressive caching across the board. We're
wasting a lot of time re-doing work." Candidates: the eager reader (§237);
a file's shaping, its shape and its records by path, keyed by its text,
how it is loaded, its loads' shapes and the build (the FX parse forgets
every file's shapes at each parse, `shapes-at!`, and the suite shapes the
front end's files in every process that compiles it).


## 239. The FX-26 shaping pass at a program's scale (the Mac team's, 2026-11-11; 3.59 s to 2.20 s; deferred: doing less of it, or caching it)

Step 2 (97400f83) made the FX-26 parse shape every top-level form and
every file it loads, through the aligner and walk written for templates of
a few dozen nodes; the front end is about 1.08 million. Its parse went
from 0.59 s to 3.59 s. Fixed so far, each where a question cost the size
of the program: node positions, `under?` and parents found once
(`macros-tree.fx`); what each module was asked and gives, by node; the
environments indexed (§234); `repeated?` an array; the nodes a field's
array each, where each field set made a node's tuple again; `sealed-written`
and `with-written` giving a form itself where nothing in it changes; heads
compared as symbols, not names copied to strings. Now 2.20 s: 0.45 s not
shaping, 0.88 s aligning, 0.19 s walking, about 0.65 s the shaper (0.26 s
of it asking modules for names). Each linear: what is left is about a
microsecond and a half a node. Not yet: doing less of it (aligning only
what a record or a shape asked for depends on), or caching it (§238).

## 240. The FX-26 parse of a program of many top-level forms is quadratic (found 2026-11-11)

3200 one-line `define`s at the top level parse in 2.6 s, 1600 in 0.65 s,
800 in 0.2 s, before step 2 as after, shaping off or on: something in each
top-level form's parse costs as many as the forms before it. Not yet
found.

## 241. A `map` that shares what it does not change (the user's, 2026-11-11)

The FX-26 expander rebuilds lists by recursions written out for each type
(`sealed-each`, `unshaped-items`, `written-items` in `macros-shapes.fx`,
`renamed-items` in `macros-walk.fx`), each copying the whole form however
little it changes; `sealed-written` and `with-written` now give a form
itself where nothing changed, each by hand. One helper instead, a
`plambda` over the element type and the function's effect: on the way
back, a cell whose new car and cdr are `eq?` to its old ones is the old
cell, so that an unchanged tail is shared and an unchanged list is
itself, and the `syn` around it need not be made again (nor its
`syn-datums`). Sound as `eq?` is on immutable data: `#t` means the same,
`#f` only costs a copy. Then those recursions as calls of it.

## 242. Text embedded in the binary, held as static (the user's, 2026-11-11)

Source text is transient by default, which is right; but some is static:
the front end's files, `include_str!`'d (`FRONT_END_FILES`). Neither
compiler keeps that: `fixpt_fx26::front_end()` joins the files into a new
`String` for each caller, and `syn.rs` copies the text into the nursery
(`Heap::make_string`), where FX-26 code sees it as any string; only
symbols have a static path (`Heap::intern_static`, which still copies the
name). Wanted: such text carried as static, a `Cow<'static, str>` or the
like, on both sides. In the heap, a string allocated once into the static
area's immutable half (§161), never moved, copied or scanned, of the same
layout, so that every string primitive and native fast path reads it as
it is; the static area has no allocation API but images'
(`image_static`, `dump_static`) yet. A string that borrows the binary's
own bytes would instead be a new kind that every primitive and both
native back ends would have to take. Not a parse-time lever (a profile of
the FX-26 parse, 2026-11-11, finds no time in the text itself); the work
derived from static text each run is (its readings' hashes, its read, its
shapes), for caching by build (§238).

## 243. `jit_lines gdb_shows_the_frames_values` is flaky (found 2026-11-11)

It failed once in a full suite (`no line for \`spin\``) and once in three
runs alone, then passed ten times alone. A race in the test: `values.fx`
says `ready` and then has its last form, `(keep 3 …)`, parsed, checked
and compiled before it enters `spin`; gdb attaches as soon as it reads
`ready`, and sometimes finds thread 2 still compiling (interning names,
`WordHasher::write`). Whether it fails more often since the FX-26
parse's changes of 2026-11-11 is not known (a comparison with a43f87cb
was begun and stopped). A fix: say `ready` only from inside the loop's
caller, or let gdb attach again until `spin` is on the stack.


Seen again 2026-11-12, in a debug suite run (1188 of 1189 passed): gdb's
interrupt landed in Rust (a hash table's lookup), before `spin` ran; the
test alone passed three times of three.

Seen again 2026-11-19, in a release suite (1319 of 1320): `no line for
\`keep\``, gdb stopped in `fixpt_native::direct::callout` called from `spin`
and could not unwind past it ("previous frame inner to this frame
(corrupt stack?)"); a callout's frame, not the race above. Alone, five
of five passed.

Seen again 2026-11-30, in a release suite (1373 of 1374): the race above,
gdb's interrupt in `Space::find_hashed` (`Heap::interned`, from
`sched::state_if_any`); and gdb's call of `fixpt_debug_show` there then
panicked, `heap.rs:165`, an index of `usize::MAX` (a word read before
index 0, the heap caught mid-change), aborting the process. A debugger's
helper called at any instruction wants to refuse a heap it cannot read,
not panic in it. Alone, five of five passed.

## 244. Sets keyed by small ints: what the checker's walks need, and bit vectors in the runtime (the user's, 2026-11-11)

The FX-26 checker's type-graph walks (`k-param-sels-from`,
`k-selects-from`, `k-esels-from`, `k-check-apps-from`, `k-knot-in`, …)
each kept the type ids they had seen in a fresh hash table (`table.fx`,
from 8 buckets, rehashed as it doubles): 22% of stage 2's cells on small
workloads (2026-11-11). They now take a stack of epoch-marked arrays
(`check-holds.fx`, `k-new-seen`): a walk's start is a counter's step, a
walk inside another takes the next level. To explore what fits each use
best:
- a set structure keyed by the ids themselves, a tree (a trie of the
  id's bits) or an adaptive one, a list or small array while it is small
  and a hash table, or the marks, only past some size;
- bit vectors, which FX-26 has not: an array of `bool` is a word a bit,
  and a bytevector's bits are written out in FX. Operations in the Rust
  runtime (make, test-and-set, clear, count, union) would give a dense
  set at a bit an element, and its bulk operations at native speed; for
  the walks, for the expander's per-node marks (`repeated-marks`,
  `macros-tree.fx`'s), and wherever a set of small ints is a list now.
Measure first how many types each walk touches against how many there
are: that decides between per-walk structures and shared marks.

And `table.fx` itself (the user's, 2026-11-11): it doubles and rehashes
every entry, chained buckets of conses. Other designs may grow more
gradually or probe more cheaply: cuckoo hashing, Robin Hood hashing
(open addressing, a probe's length evened out), linear hashing or
incremental rehashing (a bucket split at a time), or a list of tables,
each larger, the old ones never rehashed (a lookup tries each, newest
first). To compare on the checker's and compiler's real tables
(`check-env.fx`'s, `compile.fx`'s), by cells on the cellular machine and
by time as register code.

`table.fx` as it is, to consider (2026-11-11; its clients use only
`make-table`, `table-ref`, `table-set!`, `table-has?`, `table-count`, so
its representation may change freely):
- `bucket-of`'s `modulo` a mask: the buckets are always a power of two;
- `table-ref`, `table-entry`, `bucket-of` one body, half the calls a
  lookup makes; `table-set!` testing for growth itself, calling
  `table-grow` only when due;
- `eq?` tried before the equality closure, at each entry;
- the first entry of each bucket inline (the user's): the bucket array
  holding the first `(key . value)` pair itself, or `nil`, and a second
  array the rest of the chain, a list; a lookup reads one pair, the list
  only after a collision; one cons an entry, not two; a doubling moves the
  pairs, allocating only for what collides again. Keys and values
  themselves inline need what a generic table cannot give `make-array`,
  a fill of the key's and value's types: a default given to `make-table`,
  arrays made at the first insert, or a runtime primitive for an array of
  any type made without one (beside the bit vectors above).
- each slot's hash kept beside it (the user's): an `int` array, which has
  a fill, 0 kept for empty by a hash made never 0 (0 taken to 1, say).
  It marks a slot free where a key of any type cannot; a lookup compares
  hashes before calling the equality closure; a doubling calls no hash
  closure, each entry's hash being kept; and it makes open addressing
  possible for a generic table, the hash array saying which slots are
  free. `table.fx` keeps no hash now: each doubling hashes every entry
  again.
First, measure which tables are left hot after the seen tables went (10%
of stage 2's cells on a `parser-top.fx` load), and whether their cost is
lookups or growth: the call counters on register code (`FIXPT_PROFILE_CALLS`).

## 245. Inlining a module's procedures, generic ones, in cellular code too (2026-11-11)

The compilers inline only small global procedures (`compile-inline.fx`,
`compile-plan.fx`'s `c-inline-limit`, and the Rust compiler's twin), and
only in register code: not a module's members, not a `plambda`, and
nothing in cellular code. So `table.fx`'s lookup is seven calls. Written
as macros private to the file (`define-syntax`, a module file's own,
since hygiene's step 3 stage 3), the user's choice over a language
feature, it made three: on a `parser-top.fx` load, calls into `table.fx`
21.9 M to 10.0 M, `symbol=?` 3.75 M to 1.25 M, stage 2 9.5 s to 8.8 s.
Parked on the local branch `table-macros` (`05840827`), its release suite
failing 5 (§248, §249). Those fixed (2026-11-11), the branch rebased
and its template reading the table's fields itself (§247), its release
suite passes; but measured again, six rounds alternating with main, three
runs each, stage 2's `parser-top.fx` load took 9.25 s (σ 0.21) against
main's 9.14 s (σ 0.16) over the last two of each: no gain, the calls
saved not paying for what the expansions cost as compiled (§251). Kept
on the branch until the compilers make more of it. To consider when more code wants it: an
annotation saying a procedure is inlined at its calls (both checkers
accept it, both compilers inline it, at either kind of code; arguments
evaluated once, a type of its own), or the automatic inliner extended to
small module members and to cellular code.

## 246. The machine code of the fast paths `table.fx` relies on (the user's, 2026-11-11)

`table.fx`'s lookup (§244, §245) is written on the belief that `eq?`,
`bitwise-and`, `-`, `array-length`, `array-ref`, `car` and `null?` are
each a few instructions in register code and one cell each in cellular
code, where `modulo` and a call were not. Not yet checked. To look at
the code each machine makes of `table-ref` (x86_64 and arm64 register
code, native-convention code, the hand-encoded machine's cells): which
of these are inline and which are call-outs, and that `eq?` on two
values is one compare, with no type test or boxing; then the same for
`bitwise-and`, shifts, and the comparisons the hash arithmetic uses
(`fixpt dump-heap`, `FIXPT_JIT_DEBUG`, the disassembler).

## 247. ~~Templates writing the forms only programs' walks know~~ (2026-11-11; the forms that bind nothing, done the same day)

A template is aligned with the kernel's form signatures alone
(`kernel-forms`); `scope-forms` (`macros-kernel.fx`), which binding
shapes' step 1 made for the walk of programs after expansion, is
consulted only in that mode (`macros.rs`'s `Mode::Program` arm,
`macros-align.fx`'s `program-form`), so a template writing `bloblet-ref`
is refused, "not yet in a template". To let a template use a
`scope-forms` signature written in the kernel's notation alone (no
`item`, no `(shape A)`): every `bloblet-*` and `blobref-*` form, which
binds nothing, in both expanders, with a test that a template writing
one aligns and expands alike in both.

Done for those that bind nothing (the user's framing: forms like `if`,
unlike `lambda` and `let`): a template may use a `scope-forms` signature
with no `import` or `export` in it (`macros.rs`'s `binds_nothing`,
`macros-types.fx`'s `binds-nothing?`), so `bloblet-*` and `blobref-*`;
`typecase`, `case` and the other binding ones are refused in a template
as before (`programs/macros/template-bloblet-ref.fx`,
`unknown-form-in-template.fx`). Then `table.fx`'s `entry-of` (on
the branch `table-macros`, §245) reads the table's fields itself, as its
comment says: `(bloblet-ref t 2)` the buckets, `(bloblet-ref t 0)` the
hash, `(bloblet-ref t 1)` the equality.

## 248. ~~A module file's own hidden macros, loaded on the native-convention machines~~ (found 2026-11-11; fixed the same day)

`table.fx` with hidden `define-syntax`es of its own (the branch
`table-macros`, §245): `(define t (load-module "fx26:table.fx"))` fails
"not an expression in the FX-26 kernel" on `fx-regs-rsjit-nativecc` (the
default), `fx-regs-fxjit-nativecc` and `fx-cells-rsinterp-nativecc`, and
runs on `rs-scheme-vm`, `fx-ast-eval`, `fx-cells-rsinterp`,
`fx-regs-rsjit-cellcc`; `fixpt check` passes, both checkers agreeing, and
the module's type shows none of the hidden macros. Not the `.fasl` path
(as first filed): it fails with an empty cache, and those machines make
no `.fasl`. The message is the FX-26 parser's (`parser-exps.fx`), though
its own expansion (`parser-top.fx`'s `file-own-expanded`) and its
stripping of macros, hidden ones too (`parser.fx`'s `without-syntax`),
look right: the native-convention machines give the parser the file's
forms by some way around them, not yet found
(`fasl::a_built_in_module_is_kept_in_the_cache`, run on the default
machine, is how it showed).

Fixed: on those machines a built-in module of no parameters is defined
natively as a `module` of its text (`session.rs`'s `built_in_load`, so
that its procedures are in the program's convention), which no own
expansion read: now of its items as a module file is read
(`Checker::built_in_items`, `without_own_macros`) where it has macros of
its own, its text as written where not. And an error in that text is
said in its file, `in `fx26:table.fx`, L:C` (`BuiltInLoad::said_in`).

Two more it showed: the error is placed `p.fx:3:1`, in the two-line
program that loads the file, where it is in `table.fx` (a loaded file's
place said as the loader's); and the tests that paste `table.fx`'s text
into a program (`tests/table.rs`, `parser::the_parsers_agree_on_real_programs`)
meet `(hide (define-syntax …))` at the top level, which is refused: load
it as a module there, or let the top level hide a macro. (The first of
the two, fixed as above.) The second, the user's choice: `(hide F…)` at
a program's top level makes F… as though written there, a program
exporting nothing to hide them from (`top.rs`'s `expand_forms`,
`parser-top.fx`'s `top-made`); one form still, of one reading, as a
macro's use that makes several definitions is, since a form's reading is
of the text as written (`ids::form_reading`, and every driver that reads
it). Test: `programs/macros/top-level-hide.fx`. And the two tests that
had never met a program using macros: the readers' (`tests/syn.rs`) now
compares the readings unexpanded; the parsers' (`tests/parser.rs`) gives
the FX-26 expander's keys their template's place (`syn::source_place`),
and a loaded file's spans their characters in its own text
(`Chars::with_loaded`).

## 249. ~~Macro-made code's places differ between the two front ends~~ (found 2026-11-11; built the same day)

Not a disagreement of the compilers, as first filed: the Rust compiler
recorded a template's place, the FX-26 compiler the expander's key. Now
both record a provenance's id, made by the runtime from its chain
(template, use, out), as `docs/research/macro-provenance.md` says, with
the user's decisions: a debugger's line the use, `fx-frame` saying the
template too; only keys placed in code made ids; an entry living as long
as code holds it. `bootstrap::fixpoint_as_register_code` passes with
`table.fx`'s macros (the branch `table-macros`); `rust_compiler::macro_made_code_is_placed_alike`,
`jit_lines::a_macros_code_is_at_its_use`.

Not yet: an image's and a `.fasl`'s words hold ids whose entries are not
written beside them (read elsewhere: "from where not known"); an image's
entries immortal; `copy_graph_from` carrying a word's entries. Later (the
user's): the provenance as a heap object, weakly interned, once the
binary has a portion in the heap's own format (§161, §242).

## 250. The CLI's sessions place a macro's code by position in the form's text (found 2026-11-11; done 2026-11-13)

On the machines that compile a form from its text written out (the
native convention's, `session.rs`), code is placed at characters of that
text, and `sources::resolve` maps a character to the form's innermost
datum there, by position. For a form a macro expanded, the text compiled
is the expansion's and the datums the form's, so a place may map to
another datum: `(spin (+ n 1))`, made by `(again spin n)`, mapped to
`(spin 1)` beside it (the same line, by luck). Lines and `fx-frame`'s
provenance there are only as good as that mapping. To place such code by
the expanded form's own datums (their spans, expansion and all), or to
give it provenance ids as the trees' compile does.

Done (`docs/research/heap-syntax.md`, stage 4): the session hands the Rust
expander's forms to the front end written in FX-26 as `syn`, in the
session's heap, with no text between; a part a template made placed at its
provenance's id (`Syn::handed`), as the Rust compiler's `place_of` places
it. `sources.rs` resolves a place where it is, with no matching.
`fixpt-cli`'s `tests/jit_lines.rs`, `a_macros_code_is_not_at_its_neighbours`.

## 251. What the compilers make of `table.fx`'s lookup (the user's, 2026-11-11)

`,disassemble` and `,disassemble-asm` of `table-ref` (macro version, §245)
and `bucket-find`, register code (and its x86_64 machine code, 608
instructions for 178 cells) and cellular code. What they show, each a
primop or a transformation to try, the first the likeliest to pay:

1. **Call-outs on the cellular machines.** `array-length`
   (`%bloblet-fields`) and `bitwise-and` (`%fx26-bitwise-and`) are `prim`
   cells, which the hand-encoded machine runs by calling into Rust
   (registers saved, `PRIMITIVES` looked up, loaded again): two a lookup,
   on the machine stage 2 runs on. Cells of their own, as `int-sub` and
   `eq` have (register code's machine code already has fast paths for
   both: `direct.rs`, `cellular/x64/regcode.rs`). To count first:
   `FIXPT_CALLOUTS=1`, "commonest primitives".
2. **A boolean made to be tested.** `(or (eq? x y) (same x y))` as a test
   loads `#t`, jumps, and tests it; `entry-of`'s `cond` gives `()` and
   its user tests it for `()` at once. A test compiled as jumps (`or`,
   `and`, `not`, `if` in a test), and a test of an `if`'s or `cond`'s
   value moved into its arms where an arm's value is a constant. (Register
   code keeps tests decided on a path, `r-decided`; not this.)
3. **No constant folding.** `(- (array-length b) 1)` is two `- 1`s (the
   length is its fields less one), each tag- and overflow-checked in
   machine code, then `+ 2` to the element's field.
4. **Copies kept.** A `let` binding a variable to a variable (a macro's
   hygienic temporaries, `same-key?`'s `y`) takes a slot and a move; a
   loop's (a self tail call's) arguments passed unchanged (`bucket-find`'s
   `key` and `same`) are moved through temporaries each time round.
5. **No register allocation** in register code's machine code: each
   `let`'s value stored to the frame and loaded again at once.
6. **Checks the types make needless:** `car` tag-checked after a test
   that the list is not empty; `array-length`'s tag checks of a value
   typed an array; overflow checked on a length less one; the bounds of
   an index masked by the length less one. Each needs the checker's
   types, or a fact a test established, to reach the compiler, sound by
   construction (a type the checker proved, never a guess).

## 252. Where the suite's time goes, by phase (the user's, 2026-11-10; filed 2026-11-11)

Asked 2026-11-10, queued until binding shapes' step 2 was done, and not
filed then: how much of the suite's time is compiling FX-26 code with
the compiler written in Rust, running what it makes, compiling with the
one written in FX-26, and running what that makes. Nextest's time per
test mixes them all. The design sketched then:
1. One entry point per compiler (`compile_with_rust`, `compile_with_fx`),
   each timing its phase and stamping each word it makes with its maker.
2. Running time charged by the stamp of the word entered, at the
   runtime's one hook for entering compiled code (`run_word`), so no test
   changes.
3. Exclusive time, on a stack of timers per thread: the phases nest (the
   compiler written in FX-26 is itself code compiled by Rust; the `rsjit`
   machines compile as they run; native code calls back into cellular
   code), so entering one pauses the one below and each second counts
   once.
4. Collected outside the tests: under `FIXPT_PHASE_TIMES=dir` each process
   writes its totals at exit, which a script sums over a run. Two more
   buckets for the totals to add up: the Rust checker and parser, and the
   rest (the cached front end's loading, I/O, the harness).

The user's leaning (2026-11-11): instrument at phase boundaries, not on
the hottest paths; `perf` and continuation marks for within a phase;
hooks for events such as a collection's. First: a survey of every place
code is compiled or entered outside the entry points (`%run-word`, the
trampolines between native and cellular code, staging, `.fasl`s, tests
that make words by hand), whatever is not routed through them left in
"the rest", and a first run to say how large that is.

Measured (2026-11-11), the debug suite with the times on: 10,286 s of the
processes' time, 2,439 s of it `run:regs;rust-compile`, the cellular front
end's register code assembled again in each test process (§168, now
native: the suite 453 s to 310 s). Then `load:front-end`, 698 s: a test's
load of the native front end into a heap already in use, 1.75 s each in a
debug build, 3 to 4.5 s where a process loaded it more than once, against
0.15 s for the CLI's preload; 70% of such a test's time was the debugger's
registry (`jitdebug`, on by default) remaking each object a new piece
overlapped, once for each of the five thousand new pieces, since every
heap's code is at the same addresses: now once for them all
(`drop_overlapping_all`), a test of two loads 6.8 s to 1.8 s.

Left: a process's time before its first phase is in no file (a thread is
counted from its first `enter`): a test that loads the lowered reader
first showed 1.1 s of its 17.

Then (2026-11-11, the user's): FX-26's sessions on a host of their own,
not on the Scheme engine. Compiled FX-26 code calls nothing written in
Scheme, so the engine is made only where lowered code runs: the front
end's entries entered from Rust (`entries`, not 57 wrappers evaluated);
`runtime.scm` and the prelude loaded only with lowered code
(`scheme_ready`); `fixpt_runtime::host::Host` (the runtime and its handles)
apart from `fixpt_scheme::Session` (a host and the engine); and
`crate::front::Front`, an FX-26 session's: a host, and a Scheme session made
on it only by `Front::lowered`, the one way to one, so that by its type no
path evaluates Scheme it has not made ready. A debug `fixpt eval 0` 0.52 s
to 0.16 s. `tests/scheme_free.rs` holds that a program run compiled loads
none of it.

Then (2026-11-12, the user's): the long debug tests. `direct::
control_on_native_frames` (152 s) and `deep_recursion_through_the_stack_
cache` (109 s) were 99% major collections, the stress policy's: each
copied the 3.4 M words live, 2.7 M of them the front end's register code,
read from its cache (a static image) and copied into the old space. Now:
- The cache spliced into the static area (`as_register_code`), as it was
  written for.
- The static area's mutable half remembered (§161 step 5), not scanned
  whole, in two card tables (the user's): the first for young referents,
  which a minor collection reads; the second (`Heap::old_cards`) for the
  old space's, which a major one reads too. A card is cleaned only by a
  scan that finds nothing there left to remember. Static fields that hold
  code made at run time (some 24 000, each register word's machine code)
  kept as slots (`static_code_slots`), not by cards.
- The code area a generation of its own (static ≫ code ≫ old ≫ nursery,
  `GEN_CODE`): a major collection (`collect_old`) neither traces nor
  sweeps it, finding what it refers to in the old space by its cards (both
  tables); a code collection (`collect`) traces and sweeps it as every
  major collection did, its cards no roots (a dead bloblet's would keep a
  cycle through the heap alive), code an image brought (`Part::fixed`)
  its roots. Each on its own budget (`major_due`, `code_due`), the code
  area's with a backstop at `COLLECT_THRESHOLD` of either part.
- The stress policy as three periods of safepoints (the user's): forced
  collections (`gc_every`: minor, where there is a nursery), major ones
  (`gc_major_every`) and code collections (`gc_code_every`); the CLI's
  `--gc-major-every` and `--gc-code-every`, the runtime's
  `%gc-major-every!` and `%gc-code-every!`. Each test says what it wants.

The two tests 152 s to 69 s and 109 s to 59 s; the debug suite 279 s to
237 s, its long poles now the front end's compiles (`bootstrap::the_
compiler_compiles_the_front_end`, 116 s), `scopes` and the checker's (95
s) and the CLI's cache tests (91 s); the release suite as it was (143 s,
`bootstrap fixpoint` its long pole). Then the heap crate optimized in
debug builds (`[profile.dev.package.fixpt-heap]`, `opt-level = 1`; its
checks kept, which `fixpt-runtime`'s `tests/checks.rs` holds): the debug
suite 236 s to 196 s, a cold prewarm 193 s to 122 s, the front end's
compile 116 s to 70 s; `scopes` (93 s, the Rust front end's own time) its
long pole now. Left: the code collection's marks a bitmap, not a
`HashSet` (SipHash, 8% of a code collection); and why the test's session
makes some 88 MB of machine code.

Then (2026-11-12, the user's): one long pole alone,
`bootstrap::the_compiler_compiles_the_front_end` (64 s), by phase: 46% the
Rust checker making the front end's facts (`syn::rust_facts`), 41% the
compiler written in FX-26 compiling it (what the test is for), 6%
collection. The facts now kept (`facts_cache`): as plain data
(`FormFacts::to_bytes`), keyed by the text, its convention, a runtime's
or not, the facts' keys (`ids::mode`) and the build; only of a check that
read nothing from disk (`reads`, through which every read of the checker's
goes, a failed one and a `.fasl`'s too). The test 64 s to 42 s on a hit.
The front end's facts: 443 909 of them (28.5 MB), but 61 values: 286 843
an effect summary of 0, 75 119 a cellular call (every call). Left: whether
the compiler's defaults let those go unsaid (§258).

## 253. A debug test process with no cache at all overflows its stack (found 2026-11-11)

`direct::speculation_reads_compiled_globals` (and likely any test that
makes the front end itself) aborts with a stack overflow in a debug build
when the cache directory is empty (`XDG_CACHE_HOME` a new directory),
with the cellular front end as well as the native default: the front end
compiled in the test's thread, whose stack is the test harness's. The
suite runs after `fixpt prewarm`, so it never shows there. To find which
recursion, and whether the compile should run on a thread of its own
with a stack sized for it, as the front end's other long walks do.

## 254. ~~`FIXPT_FRONT_END_LOWERED=1` fails in the CLI: `unbound variable: char=?`~~ (found 2026-11-11; fixed the same day)

`printf '(+ 1 2)\n' | FIXPT_FRONT_END_LOWERED=1 fixpt eval -` stops with
"unbound variable: char=?", a release build at 5983942d too (so before
the day's changes to the sessions): the front end lowered wants the
prelude's data (`prelude-data.scm`, `whole_prelude`), which a session
whose strategy is not `Lower` does not load before it. To load it with
lowered code, as `runtime.scm` is loaded (`load_code`), when the Scheme
engine is made only where lowered code runs (`TODO.md` §252's host).
Fixed: `load_code` and `lowered()` make the session ready by what it has
bound (`scheme_ready`: the prelude's control and data, and the runtime).

## 255. `,disassemble`'s names for a native closure's procedures (the Mac team's, 2026-11-11; 1 and 2 done 2026-11-13; 3 is §250's)

`,disassemble` prints a native closure's procedures under names like
`lambda/lambda@1001:2257`, which tell a reader nothing. Two problems, and a
related bug:

1. **The place is encoded.** `c-place-name` (`compile.fx:76`) writes a place
   in a module file as `(1000 + file number):character`, so `1001:2257` is
   character 2257 of the first file `load-module` loaded (`fx26:table.fx`,
   line 48, `bucket-of`'s body); the formatter never maps it to a file and
   line. The data is there: register words carry a source id and a place
   for each cell (`Heap::register_places`, `regcode.rs:110`), and
   `fixpt_fx26::sources::resolve` turns them into a file and line for the JIT
   debugger. `fixpt_runtime::disasm::native_source` cannot call it only
   because `fixpt-runtime` is below `fixpt-fx26` and `fixpt-native`. Their
   proposal: a resolver hook in `fixpt-runtime` (a `OnceLock<fn(u32, i64) ->
   Option<(String, u32)>>`, as `jitdebug::set_resolver`, or that hook moved
   down so both share it), installed in `fixpt-cli` beside the jitdebug
   resolver (`fx26.rs:177`); `native_source` printing `file:line` from the
   word's first place in each procedure's header, and maybe on each register
   code line; the name as now where no sources are kept (`sources::wanted()`
   false, or `FIXPT_JIT_DEBUG=0`). The place's encoding kept for profiles and
   `FIXPT_REG_RANGE`.
2. **A module's members lose their names.** In `c-module-make`
   (`compile-exps.fx:224`) a member is named only on the `c-module-closure`
   path, taken only where it refers to items defined later in the module;
   every other is compiled by a bare `(c-exp x e d c #f)`, and is `lambda`:
   `bucket-find`, recursive, prints as `lambda/bucket-find`, but
   `symbol-hash`, `bucket-of` and `table-ref` as `lambda/lambda`. (A
   polymorphic top-level `define` keeps its name, so not `plambda`.) Their
   proposal: the member's name passed as the binding's on the `c-exp` path
   too, as `let` does. The outer `lambda/` is some unnamed enclosing lambda,
   not identified: probably the one the module file is compiled into.
3. **A wrong place.** After `(define tm (load-module "fx26:table.fx"))`,
   `,disassemble (with tm symbol-hash)` prints `lambda/lambda@1219`: no file
   part, and 1219 wrong as a character and as a byte (the body starts at
   character 1200). To check whether the word's recorded places are right
   there, though its name is not.

(Also to keep in mind: the Rust compiler's naming of the same procedures,
`cellular.rs`'s, so that the two compilers name alike.)

Done (2026-11-13), in both compilers alike:
- 2: a module's member's word named for it on the plain path too, as a
  `let`'s for what it binds (`c-bind-name`, `bind_name`): `symbol-hash`,
  not `lambda`. And the outer `lambda/` was the thunk a definition whose
  value is not a lambda is compiled in (`native_define`): named `define
  NAME` now as a lambda's definition's thunk was, so a member of `m`
  reads `define m/f@63`, of a loaded file `define %shared:lib.fx/f@…`.
  A body the parsers wrapped in `(with %include …)` is still named for
  the wrapper's place (the item's end, of no width): named for the body
  inside, a macro-made body's place differed between the two compilers
  (`modules/own-macros-params.fx`: `@1126899:906842624` and `@1002:459`),
  §250's matter too.
- 1: `fixpt_runtime::disasm::set_resolver`, installed by the CLI beside
  the debugger's: each procedure's header says `FILE:LINE` by its first
  cell's place, where sources are kept (by default where native code
  runs); nothing where none is known (a REPL form has no file).
- 3, found: a built-in module's places (`fx26:table.fx`, `@1219` for a
  body at 1200) are characters of the text a native-convention session
  compiles, the form written out after macros (`->*`'s expansion longer
  than its use): §250's bug; so they say no `FILE:LINE` yet. A module
  file read as a file (`lib.fx`) is placed right.

## 256. A syntactic closure's unbound name could say why (the user's, 2026-11-12)

The user's report: with
`(define-syntax let1sc (sc-macro-transformer (lambda (exp env) … `(let ((,x ,e)) . ,rest))))`,
`(let1sc x 3 (let1sc y 4 (+ x y)))` fails "`x` is not defined at the top
level", where the `er-` and `syntax-rules` versions give 7. Not a hygiene
bug, as found: an `sc-macro-transformer`'s output is closed in the
environment the macro was defined in, and so is any part of its input
left unwrapped; the inner expansion's `(+ x y)`, closed at the top level,
does not see the outer expansion's `x`. The idiom wraps the input in the
use's environment, letting the inserted binder capture what it binds:
`(make-syntactic-closure env (list x) body)` (and `env '()` for `e`), with
which the nested use gives 7 here, as MIT Scheme's does. To do: the
message, where a name a syntactic closure's output names is unbound,
could say so: that the output is closed where the macro is defined, and
`make-syntactic-closure` closes a part where it is used.

## 257. The Mac team's notes on `table.fx`'s code and its listings (2026-11-12; 1, 14 and the `FileId` hashing done 2026-11-13; 8–13 are §255's; left: 2–7)

From reading the code made of `bucket-of`. Measured since (2026-11-12, the
bootstrap compile, release, natively): `table.fx` is 1.1% of samples, all
the native front end 19.9%, so these are small wins now; the listing
items stand on their own.

`table.fx`:
1. `bucket-of`'s `(modulo h n)` as `(bitwise-and h (- n 1))`: the count of
   buckets is always a power of two (8, doubled), and the buckets come out
   the same, negative hashes too; the division, its zero check and sign
   fix-up gone. A comment at `make-table` and `table-grow` of the
   invariant. (To check: whether inline `bitwise-and` still tests for
   bignums.) The branch `table-macros` does this already.
2. Maybe: each entry's hash kept, so that `rehash-bucket` does not hash
   every entry again at each doubling: a word an entry; only if hashing
   is costly (strings) or growth shows in a profile.

The front end, inlining:
3. `bucket-of` inlined at its three callers (`table-entry`, `table-set!`,
   `rehash-bucket`): a native frame less a table operation (fuel and stack
   checks, spills, the call). §245, §251.

The register code generator:
4. Only what is live across a call kept in the frame: `bucket-of` stores
   `t`, `key`, `n` and the hash closure, and reads back only `n` after the
   call; the frame could shrink with it. To check first: whether the
   debugger's frame view or continuation capture relies on those slots.

The native backend (`direct.rs`):
5. `reg k` right after `setreg k` as nothing: `mov x1, x0; mov x0, x1` after
   the call, both gone, nothing reading `x1` after. The compiler tracks what
   each register holds already (it made `load 1 1` a `mov x1, x2`); it
   misses this case.
6. Slow paths out of line, after the `ret`, the fast path falling through
   to the epilogue (`modulo`'s fast path ends `b @76`, over its slow path).
7. A branchless floor fix-up for `modulo` (`add/eor/cmp/ccmp/csel`), for
   `modulo` in general (item 1 makes it moot for `bucket-of`); only if
   measurements show mispredictions.

Names and listings: items 8–13 are §255's (a module's members unnamed,
`c-module-make`; the `lambda/` around them; `symbol-hash`'s wrong place;
`file:line` in `,disassemble` by a resolver hook in `fixpt-runtime`, on
each register-code line too; the name as now where no sources are kept,
the raw places kept for profiles and `FIXPT_REG_RANGE`). And:
14. `,disassemble-asm`'s "code 2" is no callee: the 2-instruction foreign
    stub of the cellular word code 1 was compiled from, found through the
    `CODE_SOURCE` field (`code_text`, `direct.rs`). Walk the fields after
    `CODE_SOURCE`, or label it "the source word's stub".

Done (2026-11-13): item 1, `bucket-of` a hash's low bits (`bitwise-and`,
in line natively in both compilers; the buckets the same, so no table
moves); item 14, `code_text` walking a procedure's fields past
`CODE_SOURCE`; and the `FileId` map `rust_facts` looks up twice a fact,
by `IdHasher`. Left: 2 (only if a profile asks); 3, which wants §245's
inlining of a module's generic procedures; 4, both register compilers,
for a procedure of 1.1% of samples; 5–7, arm64's `direct.rs`, not to be
written without a machine to run it on.

Also seen in that profile, larger than all of the above: collection ~11%;
SipHash of `FileId` keys ~6% (`hash_one::<&FileId>`, `sip::Hasher::write`;
a `HashMap<FileId, …>` looked up very often, likely `rust_facts`' byte
offsets by span), worth a faster hasher or a direct index; call-outs from
native code ~5%, one primitive (`PRIMITIVES` closure #161) 2.8%.

## 258. Facts keyed by what an expression is, not where (the user's, 2026-11-12)

The checker's facts for the compiler written in FX-26 (`rust_facts.rs`)
are keyed by where each expression is (its characters and its place in
the walk): ground data, polymorphism already instantiated at each site.
The front end's: 443 909 facts, but 61 distinct values (§252). Keyed by
what an expression is (its constructor, operator, types; hash-consed, or a
ZDD over those features), families of like expressions would share one
fact, and the facts would survive an edit elsewhere (every offset after
an edit moves now). A decision diagram earns its place only if something
asks of whole families at once; the compiler asks of one expression at a
time. The care it needs: a fact may depend on an expression's context (the
type it is checked against, an instantiation inference chose, the
enclosing convention), which the key must then hold; each kind of fact
argued context-free, or keyed with its context, before any is shared.

First, smaller: whether the compiler's defaults (no summary as 0, no call
convention as cellular) let the 360 000 facts that say only that go
unsaid, which would lighten the compile itself as well as the cache.

## 259. The checker's disk a capability it is given (the user's, 2026-11-12)

What a check found is kept (`facts_cache`, §252) only if it read nothing
from disk, which `reads` counts: each read of the checker's goes through
`reads::read_file` or follows `reads::note()`, and `fixpt-tidy`'s
`tests/reads.rs` finds, by their spellings, reads in the checker's files
that do not. Holes: a read by another API (`std::io::read_to_string` of a
handle, `OpenOptions`, `Path::exists`, `metadata`, `canonicalize`), in a
file not on the rule's list, in a crate the checker calls, or on another
thread; and inputs that are not files (an environment variable, as
`FIXPT_FACT_KEYS` is, which the key holds). Sound by construction instead:
the checker given its disk as an object it holds (reading a text, mapping
a `.fasl`, asking whether a file is there), the one way it has to one,
which records every use; "the check read nothing" a property of that
object. Rust cannot stop a call to `std::fs`, so the tidy rule stays, as a
backstop.

## 260. A tree of session states (the user's, 2026-11-12; probably a non-starter)

Whether sessions could be cheap forks of one ready session, or a session's
imperative state a tree of levels (FORTH's vocabularies), so that tests of
many programs (`compiler::every_program_compiled`: 455 fresh sessions)
need not make each anew. The pitfalls, in `docs/research/session-tree.md`:
a session accumulates by design and is isolated today only by hand-written
resets (`compile_with_own_compiler_showing`); a shared heap isolates
nothing; a tree of names misses code linked to cells and the heap's own
objects, so isolation by construction needs copy-on-write of the heap (a
ready session's image mapped privately, as the front end's cache is) and
a copy of what lies outside it; and moving about such a tree is Baker's
deep-against-shallow-binding question again.

## 261. A primitive that runs code, called with its caller's values not rooted (found 2026-11-12; fixed the same day; left, not urgent: a leaf unable to run code by its type)

A soundness bug, latent: nothing in the suite has met it. Found while
asking what a run of a machine owns (procedural macros run compiled,
`TODO.md` §252). The heap's rule is that allocation never collects, so a
primitive that neither runs code nor collects may be called with its
caller's values where they lie. One that runs code on the same heap (whose
safepoints may collect) needs the caller's stacks, registers and marks
kept where the collector finds them while it runs. Today that is a list by
name, `prim::reenters` (six session primitives), which the cellular machine
written in Rust, the native cellular machine and the direct machine honour
(`reentering`, `call_foreign`), and which:

- leaves out `%run-word` and `%run-front-end`, which run code on the same
  heap: from the cellular machines and native code, they are called with
  the stacks not kept;
- is ignored by both Scheme engines (`vm.rs`, `interp.rs`), which call a
  `PrimKind::Simple` primitive with `&mut self.stack[base..]` and root
  nothing: lowered code that calls the compiled front end
  (`%run-front-end`, the `fx26-reader:` wrappers `session.rs` writes) or a
  word (`%run-word`, as `fixpt-scheme/tests/bloblet.rs` does) leaves every
  value below the call stale if the run it starts collects.

Nothing ensures the list is right, either: a primitive runs code through
the runtime's hooks (`stage_wrap`, `stage_lower`, `sessions`,
`run_word`, `call_native`, …), which no reading by name sees.

The fix, by construction:

1. **A kind of its own**: `PrimKind::Reenters`, beside `Simple`, for a
   primitive that may run code (or collect); `prim::reenters` gone. Every
   machine's call site then must decide, and the compiler sees to it:
   both Scheme engines keep their stack, registers and marks rooted across
   such a call (as `reentering` does); the native compilers call it as
   they call what is not native code.
2. **What a `Simple` primitive may reach**: given not the whole runtime but
   a view of it without the hooks that run code or collect, so that a
   primitive declared `Simple` cannot run code, whatever it calls. Larger
   (every primitive's signature); without it, (1) is a classification
   made by hand, checked by nothing.

Done (2026-11-12): (1), the kind (`PrimKind::Reenters`, thirteen primitives:
`%run-word`, `%run-front-end`, the three `%fx26-stage…` and the eight
`%fx26-session-…`; seven of them were missing from the list), every
machine choosing by it, `prim::rooted_across` the one way a caller's
values are kept; and in place of (2), a check in every build with debug
assertions: a leaf is called through `prim::call_leaf`, which marks the
heap while it runs, and running a word, calling native code, or a
collection then fails loudly (`Heap::assert_not_in_leaf`). It sees only
what the tests run; (2) by type is still the whole answer.
`fixpt-scheme`'s `bloblet::a_word_that_collects_leaves_the_callers_values`
fails without the engines' rooting.

Then (2026-11-12): a run of another session's code inside a call of this
one's, which procedural macros' transformers are (run compiled now,
`Strategy::Cellular`, no longer lowered to Scheme: §262's first). What a
run owns, by tier: the machine's code and trampolines, which never move
(`CodeSpace` neither moves nor grows; `own` never replaced), shared; each
heap's stack, cards and areas, the heap's; each run's state (`DState`),
its own. What was thread-wide and is set aside now: the direct machine
was held for a whole run (only to copy its `Runner`, now held for that
alone, `call_on`); `CALLED_OUT` and the crossing's boundaries
(`fixpt_runtime::crossing`), which captures, prompts and marks walk, are
the session's. `crossing::apart(f)` sets them aside for another session's
run and puts them back however it ends; what it set aside stays where a
walk meant to go past the marker finds it (`SET_ASIDE`). Each boundary,
and `CALLED_OUT`, says its heap: a run of another heap's code begun where
one of them is the innermost, not apart, fails loudly
(`crossing::assert_own_chain`, `call_native`); so does native code run
afresh on a heap whose native code is suspended in a call that keeps no
frames (`RUNS`). The cellular machine keeps its stacks in itself still,
and runs a nested word on a machine of its own, as it did.

The effects, a design of their own (the user's, 2026-11-12): rooting is
the floor, what keeps the suspended caller's values valid whatever runs
(even a `spin`-only run allocates, and the stress policy collects at any
safepoint; and Scheme and Rust callers are checked by no FX-26 type).
Effect bounds are the ceiling: what nested code may do to the world its
suspended caller is in the midst of. A reentering primitive with no bound
is an escape hatch with a name. Each one's FX-26 type to say it: writes of
regions and globals; control, a continuation taken inside and resumed past
the boundary, or an abort through it, delimited there or refused (the
machines catch some today, `THROWN`, `ABORTED`, by run, not by type); `io`
and `spin`. `%run-word` effect-polymorphic: running a word of latent
effect `E` is `E` where it is called. The session primitives: the
session's private state, not the program's. A procedural macro's
transformer has its bound already, both ways: checked at `(subr spin
(datum …) datum)`, and run in a session and heap of its own. And where the
two meet: a bound that leaves out allocating in the caller's heap would
let its collection be held off while the nested code runs, in place of
the caller's stacks copied and rooted (sound only once the bound is
enforced, and the stress policy would have to respect it).

## 262. ~~A library session's default strategy is to lower~~ (the user's, 2026-11-12; done the same day)

`Fx26Session::with_backend` makes a session whose programs are lowered to
Scheme and run on the Scheme VM (`Strategy::Lower`), though nothing else
an FX-26 session does needs the Scheme engine any more (§252). A probe
(`Front::lowered` made to panic, the release suite run) failed 288 tests:
most of them not by choosing the lowered machine but by taking the
default, e.g. every program `common::programs_do_as_they_say` runs, and
the session procedural macros' transformers ran in (`macros::procedural`;
the first to change, §261's reentrancy permitting). The default to become
a compiled strategy; the tests that want the lowered machine (the
scheduler's under seeds, `processes`; the comparisons of the two) to ask
for it. What changes is what dozens of tests exercise: to be done with
the probe at hand, each failure classified by its first caller.

What a session's front end costs, measured (2026-11-12): a library session
loads it lazily, when first wanted, into a heap in use already (copied, and
every reference moved on: some 1.75 s in a debug build); the CLI preloads
it, mapped in place in a process's first heap before anything else is
there (`with_backend_preloaded`). `with_backend` made to preload too: the
debug suite 113 s to 354 s, `compiler::every_program_on_*` 45 s to 212 s
each, since they make a session for each of 455 programs and today's
sessions, lowered, never want the front end: preloaded, each mapped it,
some 0.37 s. Not a fair test of preloading, which is to be measured again
once sessions are compiled (they will want the front end, and mapped in
place beats copied into a heap in use); but what this change must keep:
a front end loaded once per test (or shard), not per program. The pattern
is there already: the compiled side of those tests shares one session
(`common::with_own`), reset between programs by hand
(`compile_with_own_compiler_showing`: `shared_made`, processes,
`own_begun`, `compile-forget-globals!`), its isolation an audit. Each path
that lowers today to be brought to it, and the audit made for it. And a
procedural macro's transformer runs in a session, and a heap, of its own,
a second heap in the process, which cannot be at the fixed base: its front
end is always copied in (about 2 s over the tests heavy in macros, against
the lowered prelude); accepted.

Then (2026-11-12): the paths that lower, found (`Front::lowered` made to
panic, the debug suite run, each failure grouped by its first caller):
the REPL's start loaded the eager reader lowered (`load_own_reader`),
so every interactive session made a Scheme engine. Now the reader runs
compiled with the front end (its entry points among `FRONT_ENTRIES`),
driven by `fixpt_fx26::eager` (the FX-26 REPL's own; Scheme's REPL keeps
`fixpt_scheme::eager`), its licence checked of its text without lowering
it (`session::reader_licensed`, a mark a build, made by `fixpt prewarm`).
Speculation already follows the session's strategy. Left: some seventy
tests that lower by the library default (`run::run`, `eager::session`,
`redefine::run`, the `programs_do_as_they_say` helpers, …), and the tests
that lower on purpose (`processes` under seeds, the comparisons), to ask.


Then (2026-11-12): the default is `Strategy::Cellular`; what lowers on
purpose says so, by `Fx26Session::lowering` (the comparisons with the
lowering: `compiler`, `evaluator`, `run::run`, `eager`'s with the Scheme
reader, `bench`'s reference answer, `processes` under seeds, …). Debug
suite 125 s, release 134 s (its long pole `bootstrap fixpoint`, 131 s, a
test debug skips). Found on the way: the front-end caches' sweep kept the
twelve newest `front-end-*` entries, counting files still being written,
so a burst of processes making a cache (a build with none prewarmed)
removed the caches of the build in use, read by `mmap` and so never
newer under `relatime`; and a machine that may not make the native front
end (`fx-regs-fxjit-nativecc`) then fell back to the cellular one, and
`fixpt dump` refused. Each cache's name now carries its build; the sweep
counts no file being written, never removes this build's, and lets go
other builds whole, past the four most recently used. Next: preloading
measured again, now that sessions want the front end.

## 263. `Heap::collect` to say which collection (the user's, 2026-11-12)

The heap's collections are asked for by five names: `collect` (a full
one, the code area marked and swept too), `collect_old` (the old space
and the nursery, the code area left be), `collect_young` (the nursery,
or on a heap with none, a full one), and `collect_due`/`maybe_collect`
(what the policy says is due). The bare `collect()` hides that it is the
dearest; a caller wanting "a collection now" marks the code area. One
`collect(kind, roots)`, of `enum Collection { Minor, Major, Full }`, each
caller saying which; `collect_due` choosing its kind within. `Minor` on a
heap with no nursery a `Major`, not a full one as `collect_young` does
now: the cheapest asked for never the dearest made. Some sixty callers,
most `fixpt-heap`'s tests; outside them `fixpt-runtime/src/host.rs`
(`collect`), `fixpt-native/src/cellular.rs` (`collect`, `collect_old`),
`fixpt-native/src/direct.rs` (`collect_young`), each to be read for
which it means. Its own commit.

## 264. The globals and the symbol table off the heap, scanned whole by every collection (2026-11-12; done the same day; left, maybe: a slot made when its symbol is bound, survivors moved to the tables area)

The global variables' cells (`Heap::globals`, a `Vec<Value>` a symbol's
global-slot field indexes) and the intern table (`Heap::symbols`) lived in
Rust vectors beside the heap, not in it: no card covered them and
`set_global` had no barrier, so every collection, minor or major, took
each slot as a root and looked at it. With a few hundred, nothing; with
the front end preloaded (§262), 9,785 of each, some 0.15 ms of each minor
in debug, seconds over a test that collects at every safepoint
(`direct::lists_made_in_call_outs_survive_collection`, 13 s to 20 s).

Done (2026-11-12), as the user laid it out: each table chunks of 256
slots (`heap/tables.rs`), written through `set_slot`'s barrier. What an
image brought is in the tables area, a generation of its own between the
old space and the code area (static ≫ code ≫ tables ≫ old ≫ nursery):
chunks that never move nor are freed, one after another, so no hole;
scanned by their cards (first table in a minor, either in a major), and
whole in a code collection, which so marks the code a global holds
(younger than code, so a pointer into code needs no remembering; nothing
points into the area but the tables). What is made at run time is in
chunks of the heap's own, objects as any other, each forwarded as a root.
No collection looks at every slot: a minor with the front end preloaded,
0.161 ms to 0.012 ms (none preloaded: 0.013). An image carries the
tables as lists still; its reader puts them in its tables area. Interned
symbols, and the chunks, are never made in a region, which may end (a
symbol interned in one was freed with it before).

Measured on the way: of a preloaded session's 9,785 globals, 9,230 are
unbound, a slot made for every symbol interned ("a global reference is
one array index"), most never bound (the front end's quoted names). A
slot made when a symbol is first bound would make the table some fifteen
times smaller. Maybe: a major collection moving the run-time chunks that
survive into the tables area (the user's).

## 265. ~~One prewarm's caches for debug and release alike~~ (2026-11-12; done the same day)

A debug prewarm takes some 80 s, a release one 11 s; were the caches
shared, a debug build would read the release one's. They are the same
bytes now but for the build hash (`FIXPT_BUILD_HASH`, `fixpt-fx26/
build.rs`), which keys each (a front-end image's or the reader's lowering's
first 8 bytes, every name): the native front end's image differed run to
run until the maps were unseeded (`fixpt-hash`; `native_image` listed its
code in a seeded map's order), and with that, two cold debug prewarms and a
release one, compared file by file, are the same past the key. Left: the
build hash to leave out the profile's settings (`PROFILE`, `OPT_LEVEL`,
`DEBUG`), keeping the sources, the lock file, the target and the features;
and, so that sharing stays sound, a test that a debug and a release
prewarm of the same sources make the same files (the user's): what would
otherwise let a profile's difference in a cache's contents go unseen.

Done (2026-11-12): the build hash leaves out the profile; a cold prewarm
says which profile made the caches (`prewarm-BUILD.made-by`), and
`fixpt-cli`'s `tests/shared_caches.rs`, run on the other profile's caches,
makes its own and holds them the same file by file. The steps: the
release prewarm (some 11 s cold) and suite before a commit, the debug suite
before a push with no debug prewarm of its own.

Found by it (2026-11-13): the native front end's cache was not the same
whatever made it: `native_image` listed the native code it kept in the
order of a map keyed by where each was in the session's heap, which what
the process did first decides (`fixpt dump` before `fixpt run`), not the
build. Listed in the order of their copies now, which the graph alone
decides; `run`, `dump` and `prewarm` make the same bytes.

## 266. A test of the checker's cost, not only of what it says (2026-11-12; done the same day; left: the checker's other walks with a path)

The FX-26 checker's `k-kept-reading` walked a global's type with the path
to it, not the types seen (the Rust checker's `kept_reading` keeps
`seen`): a type reached two ways was walked again, every member of a
module or a product walking what they share. The same answers (a walk
cuts only cycles, and a revisit outside an ancestor comes after it), so
no comparison of the two checkers could see it; but exponential on a
diamond-shaped type, and some 40 % of the front end's check by the
compiler compiled: `bootstrap::fixpoint` 117 s to 70 s, the release suite
140 s to 114 s. Fixed (`seen` threaded through the walk). The test of cost
(2026-11-12, the user's): `tests/check_cost.rs`, each of `tests/programs/
cost/` a diamond forty deep made by a functor a macro applies again and
again (products, pairs, sums, modules, a procedure at the bottom, a
recursive type there, and an error found only past the whole diamond),
checked by both checkers under a deadline (10 s release, 30 s debug; each
takes some 0.1 s, 0.3 s): with the old walk, the first not checked in
10 s. Writing it found §267. Left: the checker's other walks with a
`seen` or a path (`check-syntax`, `check-subst`, `check-print-parts`)
looked at for the same shape.

## 267. ~~A call through `#%toplevel` lost its latent effect to masking~~ (2026-11-12; fixed the same day)

Found writing §266's test, whose macro calls its functor as `(with
#%toplevel double)`: the FX-26 checker said `((with #%toplevel g) 1)` did
less than `(g 1)`, `(alloc @heap)` gone, where `g`'s type said more than
its body did. Masking: what an expression sees is its free variables'
types, and the FX-26 walk (`k-unseen`) saw nothing through `#%toplevel` or
`#%fx`, so a region only `g`'s type named was unseen, and what the call did
there masked. The Rust walk took `n` as free, but looked it up where the
call is, so a local `g` there hid the top level's: both checkers agreed,
and were wrong. Now each sees the regions of the binding named (the top
level's, the standard one), whatever binds the name where it is used
(`k-unseen`; `mask`'s `named_regions`, its walk's names in a thread-local,
not a field, which made every checker and `with_convention`'s frame
larger). Test: `checker::a_call_through_the_top_level_keeps_its_latent_effect`,
held to what each says, not only to their agreeing. The shared caches'
makers noted file by file (`FILE.made-by`, `session::note_made`), not by a
cold prewarm, which another process may have made them before.

## 268. Cellular words' primitives and pairs without the call-out (2026-11-12; x86_64 done; left: arm64, the interpreter's `prim`, `field!` and `closure`)

What the cellular fixpoints spent their time on (`FIXPT_CALLOUTS`): some
410 M call-outs in stage 2, `prim` 247 M and `cons` 139 M, each with the
call-out's name dispatch, operands read back from the word, arity checks
and a safepoint; the hottest the table library's (`table.fx`: a symbol's
hash, `modulo`, an array's length, each a call-out) and the checker's
products and fields. A compiled word knew `p` and `n` all along: its code
for `prim p n` was the interpreter's routine, pasted (`routine_body`).

Done, x86_64, both word compilers (`cellular/x64.rs`, `native-x64.fx`),
byte for byte (`tests/native_x64.rs`):
- `cons` made in line where the heap has room short of where it would
  collect (`inline_limit`, 0 under the stress policy), else the call-out;
  the machine's own routine too, so the interpreter's.
- A compiled word's `prim p n` called directly (`State::prim_call`,
  `prim_call`), checked as the call-out checks (`prim_checked`); and done
  in line where register code does it (`regcode::inline_prim`,
  `inline_op`; FX-26's `rg-prim-inline-name`, `rg-inline-op`, given to
  `native-x64.fx` as procedures by `native-x64-regs.fx`), the ip kept on
  the machine stack meanwhile.

The release suite 97 s to 89 s; in it `fixpoint_with_words_compiled_by_fx26`
101 s to 72 s, `fixpoint_with_words_compiled` 61 s to 44 s, `fixpoint` 78 s
to 75 s, now the long pole. Left:
- arm64, both word compilers (`cellular.rs`, `native.fx`): the same three,
  over `cellular/regcode.rs`'s and `native-arm64-regs-ops.fx`'s inline
  operations. Not written here: no arm64 machine or emulator to run it on,
  and the comparison of the two compilers checks only that they agree.
- The interpreter's `prim` routine, which reads `p` as it runs: the hot
  primitives done in line behind a test of `p`, what the interpreted
  `fixpoint` now waits on.
- `field!` and `closure`, the call-outs left (14 M, 10 M).

## 269. `io::news_of_any_process` failed once in a release suite (found 2026-11-13)

Once, in a release suite (1212 of 1213 passed), on a change that touches
no process: then five runs alone and 24 at once passed. Not seen how it
failed (the suite's lines were filtered). A guess: `process-news.fx`
expects `b` (`echo B1; sleep 0.1; echo B2`) to end before `a` (`sleep
0.3; echo A`), a margin of 0.2 s a loaded machine may eat; or a race in
the news itself. To find which when it fails again, its message kept,
before widening the margin.

## 270. A sleeping task never woke while another task spun (found and fixed 2026-11-13)

Found trying §211's time slices: a `race` of a branch that never ends
against one waiting for a cell a process fills after `sleep-until` hung on
every machine. The first task's `main-wait` fired what is due (op 21, the
clock, the input, processes' news) only when no task could run; a task
preempted is parked and popped again, so one that spins kept every
deadline from being seen. `preempt` fired them (op 30) only when the first
task itself was preempted, which is why a spinning first task let a
sleeper wake. Now `main-wait` fires what is due each time round
(`processes.fx`); op 30 returns at once when nothing waits on a timer, the
input or a process. Test: `processes/race-deadline.fx`.

**Done (2026-11-13):** as said above; marked so on 2026-12-12.

## 271. A top-level `define-generative` run form by form (found 2026-11-14)

`fixpt eval "(define-generative meters int) (define d meters (up-meters 5))
(down-meters d)"` says the checkers disagree: the FX-26 checker refuses
`up-meters`'s definition (`a meters is expected here, and this is a
int`), not seeing it as the type's own conversion. The same text as a
whole program (`fixpt check`, `fixpt run`) is taken, both agreeing. Found
on fd18a6ec too, before heap syntax: not new. A guess: run form by form,
the conversions' definitions reach the FX-26 checker apart from the
`define-generative` that marks them its own (`k-inside`, set where the
form is declared), or after the mark is taken. The REPL is likely the
same. Not yet looked into.

**Done (2026-12-12; the user's, "address all actual bug in FX26"):** the
reader writes a `define-generative`'s conversions as definitions of their
own after it, and the front end written in FX-26 makes them of the form
itself, its own conversions seeing inside the type then (`k-inside`, taken
once). A whole program's run marks those definitions its own and checks
them no more (`run_forms`'s `own_made`); run form by form (`fixpt eval` of
an expression, the REPL), nothing did, so the FX-26 checker checked each
alone, where it does not see inside: refused (on the native machines by
`native_define`, on the others as the form compiled). Now the session,
running a `define-generative` form by form, notes its conversions, and the
reader's definitions of them that follow at once are its own, once each;
any other form ends that, so a later definition of the name is checked
and run as any is (`session.rs`'s `generative_made`, in `run_expanded`).
Test: `fixpt-cli`'s `generative_forms.rs` (every machine, `5`).

## 272. Two macros' `mu` signatures of one list, written from opposite ends, not taken (found 2026-11-14; *resolved* 2026-11-15: the signature was wrong)

*Resolved* (2026-11-15, the user asking whether the recursive types' comparison is at fault): it is not. The signature below says the list's binders one rib, `(rho (AA var) (D rib))`; but each binder is in the scope of what comes after it, which may bind its name again, a ribcage, `(cage (at D) (rho (AA var)))`, as the signatures inferred say. Written so, from either end, both written or either inferred, they are taken, in both front ends: one list read from its two ends is one type, its `mu`s compared unrolled. The refusals below were right. Tests: `macros/rec-alternating*.fx`.

Even/odd macros whose binding toggles, `define-syntax-rec`, run inferred
(`=> 3`):

```scheme
(define-syntax-rec
  (bnd (syntax-rules
         ((_ () body) body)
         ((_ ((x e) . rest) body) (let ((x e)) (seq rest body)))))
  (seq (syntax-rules
         ((_ () body) body)
         ((_ (e . rest) body) (begin e (bnd rest body))))))
(bnd ((a 1) (+ a 0) (b (+ a 1)) (+ b 0)) (+ a b))
```

Written, `bnd`'s list as `(mu b (oneof (export () (rho)) (export ((bvar
expr) . (import (oneof (export () (rho)) (export (expr . b) (rho (D
rib)))) (rho (AA var)))) (rho (AA var) (D rib)))))` and `seq`'s the same
from its own end (`(mu s …)`, the expression first), each body `(import
expr (rho (A rib)))`, as `fun.fx` writes formals: both written, `bnd`'s
template is refused (`body` is placed in the scope of other bindings
than its signature says it is); one written and one inferred, `rest` is
placed where its syntax type is not one the form takes there. A guess:
two `mu`s compared without unrolling, so one list read from its two ends
is two types; or the signature above is wrong. Not yet looked into. A
`define-syntax-rec` whose signatures cannot be written is a gap either
way: a test of it, inferred and written, when fixed.

## 273. A macro's signature shown (found 2026-11-14)

§221's item, again: no command shows a macro's signature, written or inferred; the inferred
one is printed only where it is refused. Wanted: the REPL (a `,sig m`)
and `fixpt check` showing it, both front ends' the same text. Beside
§230's expander trace.

## 274. Trailmarks: what is not yet (2026-11-14)

Built (`typed-macros.md`, "Trailmarks"). Not yet:

- A trailmark used where an expression is, `(+ else 1)`: both checkers say
  "unbound variable `else`"; the design says "`else` is a trailmark, not
  an expression: " and where it belongs (its string, which the Rust side
  keeps, `Mark::said`, and FX-26's does not yet). Both checkers told of
  the trailmarks for it.
- The kernel forms' `else` and `=>` told by binding, not name, by both
  parsers (a `cond` where `else` is a variable reads it as one).
- `string-cases`' signature inferred: a `mu` of the clauses' list (§272's
  kind), and a pattern's `c ...` read against a `mu`'s list.
- Heist and Kayak rewritten: every `syntax-rules ()` refused until then.

## 275. One form's expansion fills the syntax heap's nursery: a panic (found 2026-11-14)

`(count 0 x …)` 20000 deep (TODO §231's measure; `FIXPT_MACRO_DEPTH`
raised) ends in "the nursery is full: 2 words more", a panic in
`Heap::bump`, after 88 s and 8.9 GB, from the Rust expander
(`transcribe` → `heap_syn::Mk::list` → `Heap::cons`). The syntax heap
collects only at safepoints, never in an allocation (`heap_syn.rs`), and
one form's expansion has none, so everything it makes is kept until it
ends; a generational heap's nursery is at most 2^30 words
(`NURSERY_MAX`), and past it `bump` asserts. Not the nursery's size
(2000 deep with `FIXPT_NURSERY=50000` runs). Why so much: each step's
use is made anew, its list's items copied from the rest a pattern
variable took (`(count (+ n 1) . xs)`, a `lst` of items, each piece's
plain datum beside it made from its parts'), so n uses each a part
shorter make O(n²) words.

(a) built (2026-11-14, the user's "I like your solution"): where the
nursery is full, `Heap::bump` allocates in the old space
(`Heap::bump_old`), each card the object covers marked and the crossing
map told, `Heap::words_spilled` counting; test
`a_full_nursery_allocates_in_the_old_space`. 20000 deep now runs until
memory: 488 s, killed at the 32 GB cap the run had, everything the one
form's expansion made kept. (b) and (c) are what would bound it.

To decide (the user's question, 2026-11-14: do we build new syntax, or
keep a template and its bindings until expansion ends): (a) at the
least, no panic: an allocation where the nursery is full and nothing may
collect goes to the old space, each card it covers marked (a dirty card
only scanned more), or the run fails saying so; (b) a safepoint between
uses, the form held by a handle (`Kept`), so that what an expansion made
and no longer holds is collected; (c) syntax shared, not copied: a rest
that a template writes whole kept as one piece (a `dotted` whose tail is
the bound list), or a template and its bindings kept until read, which
both front ends' syntax and their readers of it would have to take. And
the uses a checked template makes need no check of their own (Herman's:
each part is of an operand that fit), which with (c) would make this
macro linear; §182's typed tier is where that argument belongs.

## 276. A minor collection's cost bounded by the remembered set (the user's, 2026-11-14)

The card table (64-word cards) is bounded only by the old space: a minor
collection scans each dirty card, so its cost can grow as the tenured
space does, not as the nursery. Wanted: promote, collect the nursery,
before the dirty cards make a minor collection costly. `FIXPT_GC_TRACE`
now says each collection's dirty cards. Measured on §231's deep macro,
2000 deep: at most 1856 a collection (about 119 k words, an eighth of the
nursery), on average 115 before §231's fix, 360 after. Two ways, to
choose: (A) feedback, no change to the barrier: where the last minor
collection scanned more than half a nursery's words of cards, the next
comes sooner (the allocation limit lowered); a bound on average only.
(B) the barrier counts each card it makes dirty, and past half a
nursery's words asks for a collection at the next safepoint (the
allocation limit set to the top; the preemption poll for a loop that
stores and does not allocate): a bound by construction, at a load, test
and branch for each store that marks a card, in `Heap::mark_card` and
each machine's stores (x86_64, arm64, the cellular and direct
backends). Chosen (the user, 2026-11-14): (B), one rule on every machine
so that they collect at the same points, the native barriers made to
mark as `Heap::set_slot` does (a card for a young value stored into an
older area, the second table for an old one into the static or code
area, the static code slots for code into the static area), not every
store's card; thread-local counts, summed at safepoints, later.

Built (2026-11-14) for every machine on x86_64: `Heap::card_budget`,
half a nursery's words of cards, one less for each clean card the
barrier's mark makes dirty (`barrier_card`), a collection due and
`inline_limit` 0 when it is spent, restored by each collection. Machine
code tests as `set_slot` does (`x86_64::stored`; FX-26's `x86-stored`
the same bytes, its oracle test): the place young, the value no
reference, or no younger, or young onto a dirty card, and it stores
inline; else the heap stores it (`State::barrier`, `barrier_store`,
`Heap::store_at_address`), every caller-saved register kept, and the
allocation limit it gives written back. At every x86_64 site of the
cellular, register-code and direct compilers, Rust's and FX-26's, and the
stencils' `global!`. Test: `fixpt-cli/tests/remembered_set.rs`, on each
of the twelve machines no minor collection scanning more than the budget
(32 cards for a nursery of 4096 words, which each reaches). The cards
it counts are those of the barrier's mark (2026-11-15): a card's byte is
`CARD_BARRIER` where the barrier made it dirty and spent the budget,
`CARD_OTHER` where anything else did (allocation in the old space, a
spill's or the Rust front end's syntax tenured, §278; what was put there
with no barrier), each only onto a clean card, so the order of a store
and an allocation on one card does not matter; `FIXPT_GC_TRACE` gives
both counts. An arm64 barrier, which marks unconditionally, will need to
test first, as x86_64's does.

Built for arm64 too (2026-11-27, on the arm64 Mac, §314): `arm64::barrier`,
after the store, as x86_64's `stored` tests (the place young; the value
no reference, or no younger; young onto a dirty card: nothing), else the
heap's store again, `barrier_store`, `x0`-`x17` and the link kept, the
allocation limit it gives written back; its jumps' offsets fixed by its
52 words. FX-26's `arm-barrier` word for word (`tests/arm64.rs`), at
each arm64 site of the cellular, register-code and direct compilers,
Rust's and FX-26's (`n-barrier`, `ada-barrier`), each with the stored
value's register and three scratch (`x13`, `x16`, `x17`). Before, the
arm64 barriers marked every store's card and counted none, so on the
arm64 Mac `remembered_set` failed on every machine from the day it came
(a collection scanning 78 to 110 of the barrier's cards against 32): its
native front end, made by the Rust direct compiler, the most of them.
Found on the way, earlier: the machines never
collected at the same points (they allocate differently: 330 to 518
minor collections of one program at a 4096-word nursery), so one rule
makes the budget the same everywhere, not the points; and
`FIXPT_GC_SUMMARY`'s minor-collection time on the FX-26 machines came to
nearly the whole run's (4.6 s of 4.7) where `FIXPT_GC_TRACE` says 0.01 ms
each, to look into.

The barrier in Rust split as machine code splits it (the user's,
2026-11-14: so that a newcomer sees the two parts, and each has its
invariants): `Heap::set_slot`, `#[inline(always)]`, the store and the
test made in line, `barrier_needs_heap` (`#[inline(always)]`), which is
`x86_64::stored`'s exactly; where it says so, the rest, `barrier_slow`
(`#[inline(never)]`), its precondition the test's answer, checked in a
build with debug assertions, so that a machine whose test is not the
heap's is caught at its first store. Machine code's call in,
`store_at_address`, stores and goes to the rest directly, its test made
already. Found on the way: a heap not at `FIXED_BASE` was only
page-aligned, and machine code finds a word's generation by its address
shifted by 30, the heap by its index shifted by 27, which agree only at a
multiple of a chunk (the edge test failed now and then, run beside
others); a heap elsewhere is now reserved at a multiple of a chunk
(`Words::new_aligned`), and the test makes a second heap to check it.
Beside it, the skim over clean cards is the
old space's size over 512, bounded by a summary table if it ever shows.

## 277. ~~Nested calls of `append` checked in time exponential in their depth~~ (found 2026-11-14; fixed the same day)

Both checkers. `(append (cons 0 nil) (append (cons 1 nil) … nil))`, n
deep, in one lambda: the FX-26 checker 0.009, 0.012, 0.025, 0.105,
0.93 s at depths 4, 6, 8, 10, 12, about three times longer for each
level; the Rust checker 0.005, 0.006, 0.011, 0.030, 0.105 s. Found when
`x86_64.fx`'s `x86-stored` (TODO §276), 17 deep, took the check of
`x86_64.fx` from 0.03 s past 300 s, and the front end compiling itself
(`bootstrap`'s fixpoints, `checker`'s every program, `made_code`) on the
machines slower than native from seconds to over ten minutes.

An implementation bug, not the type system's (the user's question: a
design flaw, a bug, or between). Narrowed (2026-11-14): nested `cons`,
`+`, a monomorphic procedure, a `plambda` over a type, and one over a
region and a type as `append`'s is, all flat at every depth; a
monomorphic `vsubr` (`string-append`) flat; `append` of one argument,
`(append (append … nil))`, exponential. So a polymorphic `vsubr` alone.
The rule is the usual one: a polymorphic callee's arguments synthesized
to instantiate it, then held to its instance, each argument looked at
once, which `synth_subr_call` (`k-app-args`) does for a `subr` by taking
what was found (`done`). Its `vsubr` case, written apart, never took
them: it checked each argument again against the element type, so each
level looked at what is below it twice. Fixed in both: the one step for
an argument, found or checked, `Infer::argument` (`k-app-arg`), taken by
both cases; 30 deep now 0.005 s and 0.010 s. The other users of `done`
(`allof`'s calls, `instantiated`, the shapes' errors) take from it.
Between design and bug only in that "each argument once" was the
callers' convention, which one case did not keep; now the one function
for an argument is what both cases call. Test:
`tests/programs/listof/append-nested-deep.fx`, 40 deep.

## 278. A transformer's call may collect: the Rust front end's syntax tenured (the user's, 2026-11-14)

Running a procedural macro's transformer in the front end's heap (§228,
being built) was first to inhibit collection for each call, the Rust
expander holding raw `Syn` (`heap_syn.rs`'s header): a stopgap, since a
transformer that allocates much grows the heap without reclaiming
anything until it returns. `heap-syntax.md`'s decision 1 had said
handles across code that runs, a transformer's call named; but traced
(2026-11-14), the frames that can reach a call are the expander's seven
(`expand`, `expand_top`, `expand_in`, `expand_defn`, `expand_use`,
`expand_procedural`, `contract_expanded`) and above them some fifty entry
points holding a program's forms raw, each a hole if missed.

Decided (the user's, 2026-11-14): syntax allocated in the old space, and
while it is lent collections of the nursery alone, which move nothing
tenured; a major one due waits for the lending's end. `typed-macros.md`,
"Decided: transformers in the front end's heap", decision 3 and stage 1.
Left, if `FIXPT_GC_TRACE` shows majors deferred long or the old space
growing much in lendings: a space of syntax's own (static ≫ code ≫ tables
≫ syntax ≫ old ≫ nursery), so that a major collection may run in one.

Stage 1 built (2026-11-14, branch `shared-heap`); its card marks counted
apart from the barrier's (2026-11-15, §276). Stage 2 narrowed (the
user's, 2026-11-15): a session's checker's syntax is in its session's
runtime's heap already (`Checker::in_session_heap`), and is the one whose
transformers will run there (stages 4, 5); every other checker keeps a
heap of its own, its transformers run in the transformers' session, the
datum copied from heap to heap, not as text (§280).

## 279. A session made without copying the front end's image (2026-11-15)

Each `Fx26Session` copies the native front end's image (72 MB, mapped
from `~/.cache/fixpt`) into its own heap (`Heap::splice_image_from`,
relocated) and scans it whole for what moves (`remember_moving`, the top
of a profile of `fixpt run` of one line: about half the session's
making, with the copy's page faults). Measured: about 16 ms and 40 MB of
RSS a session on a quiet machine; in a release suite (2026-11-15, counted
by a temporary hook, not committed) about 10,000 sessions, about 220 s
summed over 32 threads, at most some 7 s of the 80 s: the first of each
process 45 ms on average (2,957 of them, most the CLI tests' `fixpt`
processes), a later one 11 ms. To weigh: the image mapped at one fixed
address every heap leaves free, read-only and shared (no relocation, no
copy, no scan: its references to what moves remembered in the image
itself), or one position-independent. A design in `fixpt-heap`'s layout,
to discuss before building. It would also make §280's runtimes cheap.

## 280. Runtimes for the checkers that have none (2026-11-15)

Every checker a runtime (`typed-macros.md`, decision 1) was tried
unshared (2026-11-15): a session of each checker's own, made at its first
lending (its construction's syntax, the standard types', in a heap of its
own, let go). Release suite 79 s to 171 s, debug 142 s to 390 s: a
session per checker, and the corpus tests make one per program (`fixpt
check` of one program made 5 sessions, where it made 2: 0.12 s to 0.19).
Reverted; left for later:
- ~~`Fx26Session::fresh_checker`'s checkers (`compare`, `query`,
  `check_reps`, `spec_tests`) on their session's runtime~~: done
  (2026-11-15): `Fx26Session::fresh` gives `f` a checker of the session's
  heap, the runtime lent around it (`Checker::in_runtime`), a program's
  expansion; its held syntax in a vector of its own
  (`SymTable::with_own_kept`; a `Kept` says whose), let go whole after
  (`heap_syn::kept_release`). So `fixpt check` and the comparisons call
  both checkers' transformers in one namespace (`tests/phase1.rs`). Left
  of its own heap: `compare::both_compilers_declining`, whose checker the
  Rust compiler is given outside a lending, and which runs none.
- The runtime's sessions' checkers (`sessions.rs`) in `rt`'s heap,
  their checks lent it (`tried` has `rt`).
- `Checker::new()`'s: a runtime of the thread's, or of each, once §279
  makes a session cheap.
- ~~The expander written in FX-26 defining in phase 1 itself~~: done
  (2026-11-15, branch `per-instance-parser`): each front end's reader and
  parser made by the conductor, its own (`reader.fx` had made one, which
  every front end used); `typed-macros.md`, stage 5.
- Meanwhile their transformers run in the transformers' session, a
  phase-1 namespace of its own runtime, the datum copied from heap to heap
  and back (built 2026-11-15, stage 6), as a lowering session's
  (`Strategy::Lower`, no phase 1, its front end not compiled) and the
  FX-26 expander's where its session's namespace has not the transformer.

## 281. A major collection during a transformer's call: young-only mode taken out? (the user's question, 2026-11-15)

While syntax is lent, collections are of the nursery alone (§278,
`Heap::young_only_enter`), so that the expander's raw `Syn`, held by its
frames and the some fifty entry points above them, stays good through a
transformer's call; a major collection due waits for the lending's end.
Taking the mode out would let a long transformer's run collect the old
space, but a major collection moves every tenured object, the syntax
among them, so one of these would be needed instead:
- handles throughout, every frame that can reach a call holding its
  syntax rooted (weighed and left in §278: the fifty entry points);
- a space of syntax's own, between the tables and the old space, that a
  major collection of the old space does not move: its own collection, a
  remembered set of what it refers to younger, a generation, a barrier
  case (§278's way out);
- syntax pinned where it is by the major collection, awkward in a copying
  one, and in effect the space above without its bookkeeping.
The mode itself is small (two counters, a branch in `collection_due`,
`collect_major`, `bump`). To look into: whether majors deferred during
lendings show (`FIXPT_GC_TRACE`, a major due at a lending's end), and
how long and how much the old space grows meanwhile; if they do, the
syntax space.

## 282. Each front end's state in a region of its own, so that the types say no front end shares another's (the user's, 2026-11-15)

Every front end instance (`conductor.fx`'s `make-front-end`: `stage`'s, a
runtime session's, a phase-1 namespace's) keeps its reader's, parser's and
checker's state in the same named regions, `@s @e @m @c @p` and `@t`. So a
front end that used another's parser (as every one used `reader.fx`'s
until 2026-11-15, §280) is as well typed as one that makes its own: the
effects say what kind of state is touched, not whose. Instead of a tidy
rule naming the stateful instances (weighed and left): `make-front-end`
over a fresh region for its state, its reader, parser and checker made in
it, and its result's latent effect licensed as `licence.rs` licenses the
eager reader's, its own region and what it is given alone. A front end
that reached another's state would touch a region it does not own, and be
refused. Mostly mechanical, but wide: the front end's files name their
regions in effect annotations throughout, and each module maker's region
arguments would take the state's.
## 283. Phase 1 as Flatt's: a module's compile-time instance shared, and transformers that write it (the user's, 2026-11-15: less expressive first)

`begin-for-syntax` (2026-11-15) runs each transformer in a namespace made
for the phase-1 forms in force where it was defined, and a transformer's
type allows it to read phase 1's globals and nothing more. Flatt's
"Composable and Compilable Macros: You Want It When?" (ICFP 2002,
`~/Dev/LangPlay/papers/`) agrees on what is fresh (each compilation's
compile-time code run afresh) and kept apart (each phase's instances), but
shares more: a module `require-for-syntax`ed by two in one compilation is
one instance there, and a transformer may write its state, as his
`define-record` does (`register-def`, a compile-time table later
expansions read). Wanted, if programs need it: a namespace per expansion
holding each module's instance once, by module (not a namespace per list
of forms), and a transformer's effect that may write phase-1 state, the
contracts' determinism argued again for it.

## 284. Delimiters a programmer chooses, in place of anonymous and points-free conventions (the user's, 2026-11-15: revisit later)

A macro whose template is a `syntax-rules` of its own takes R7RS's rule for
now: every `...` in a template is the outer macro's, and the inner's is
written `(... ...)`. The user would rather revisit this and other choices
that lean on anonymous, positional or points-free notation (`...` itself,
signatures' addresses `AD`, `_` for a pattern's head): their own leaning is
toward delimiters the programmer names, as a shell's here-document's
`<<END`. Candidates when this is taken up: an ellipsis named per
`syntax-rules`, which R7RS itself allows (`(syntax-rules ::: (literal …)
rule …)`, §4.3.2), so that an inner macro's names its own, parts named in
signatures in place of addresses, and how each reads in both front ends.
## 285. A template that defines a procedural macro: its use's parts at phase 1 (the user's, 2026-11-15)

A template's `define-syntax` defines a `syntax-rules` macro only, for now
("a procedural one's transformer is phase 1's code, not yet in a
template"); a transformer's output may define either. The user's point:
phases are a tower (Flatt's), so a phase-0 template may make phase-1 code.
Wanted: the template's own code in the transformer checked at phase 1, its
free names the outer macro's phase-1 namespace's (its `begin-for-syntax`
forms), none of the phase-0 names the template binds; and a use's part
placed there only where the signature says that part is phase-1 code (say
`(expr #:phase 1)`), since its author wrote it at phase 0, in the use's
scope. A transformer inside a transformer, phase 2, waits with §283.
`typed-macros.md`, "Decided: what a definition macro defines, said in what
it makes".

## 286. Macros as operands: `(macro σ made)` on the left of a signature (the user's, 2026-11-15: not yet, nothing to rule it out)

A truly higher-order signature: a part a use gives that is a macro of a
signature, which the template uses. Its notation is there already: a
macro's binder's kind is its signature, `(ℓ (macro σ made))`, so `(macro σ
made)` as a part would say a part is one. What it needs: what a use is
checked for about the macro it gives (its own signature the one said, as
`syntax_held` holds a defined one), and a template's uses of it aligned
by `σ`, which the fixed point of heads by scope already does for a macro a
nested use defines (`typed-macros.md`, "Decided: a template's heads read by
their scope, to a fixed point"). `(macro σ made)` is refused in an import
"not yet", never by the grammar.

## 287. A module file's own top level using a macro-defining macro (found 2026-11-15; its own use tested 2026-11-16; exported 2026-11-17)

A file's top-level `define-syntax`es are its macros (`import_file_macros`
collects them by their forms, `file_own_expanded_syn`), but a macro a
use of a macro-defining macro makes at the file's top level is made by an
expansion, not written. Tested (2026-11-16, both front ends, every
machine): the file's own later forms see it (`import-with-syntax/own.fx`,
`clamp`, its `limit` the file's). Not exported: a program that imports the
file with `import-with-syntax` and uses `clamp` is refused, "unbound
variable `clamp`", in both front ends alike. To decide: export it, as a
written one is (hidden if its use is in a `hide`), or refuse its use from
outside saying where it is made, not that it is unbound.

Decided and built (2026-11-17, the user's: `binding-shapes.md`, step 4):
exported as a written one is, kept to the file if its use is in a `hide`.
An importer expands each top-level use of the file's of a macro that
makes definitions again, in the file's scope as the importer has it
(`Macros::define_file`'s `FileEntry::Use`; FX-26's `define-form`), its
form's key the file's apart (`m{F}mm…`, `file_prefix`), and takes the
macros it makes (`import-with-syntax/makes.fx`). A global of a made
macro's name defined before the import: FX-26's scan ahead for a later
form that makes a name a macro (`later-macro-site`, as the Rust checker's
`defined_before` sees it) does not see one a file's use makes, so FX-26
holds each macro an import defines to the globals at the import itself
(`top-made`), refused as the Rust checker refuses it, where the import is
(`main-makes-global-before.fx`).

**Done (2026-11-17):** as said above; marked so on 2026-12-12.

## 288. The old `(macro (export σ β) defn)` taken out (2026-11-15)

Stage 1 of "Decided: what a definition macro defines, said in what it
makes" (`typed-macros.md`) moved what a use defines into the result,
`(macro σ (defn (ℓ δ) …))`, and kept `(export σ (rho …))` around the parts
with `defn` read the same, "for a while", both at once refused. The rewrite
scripts of 2026-11-15 left it where tests write it (`defn-export-given.fx`
keeps one on purpose). Take it out: refuse it saying how it is written now,
the test of the synonym made the test of that refusal, both front ends.
Done 2026-11-18: `(macro/addressed (export σ (rho (ℓ δ) …)) defn)` refused,
"the `rho`'s entries go in the `defn`" (`old_defn_export`;
`old-defn-export?`), `defn-export-given.fx` the test of it. An `export` of
another binding around the parts with `defn` (a ribcage's, which `(defn
…)` cannot say, and which an inferred signature is shown with) is kept.

## 289. A fact under `...` that names what is outside its repetition: imports from an outer region's root (the user's, 2026-11-15)

Facts under an ellipsis (`typed-macros.md`, "Decided: facts under an
ellipsis, each repetition's") hold of each repetition; those whose labels
are all one element's are built, elaborated into the element. Wanted: one
that also names what is outside its element, every repetition's `(v ...)`
or a label of the list's region, as Scheme's `do` needs (each `step` sees
every `v`, no `init` does: §223), `(bind (v ...) in step) ...`. Herman's
form cannot say it: an import inside an element is addressed from the
element's root. Underneath, an import whose addresses are from an outer
region's root, carried down into the element: the aligner's imports are
already a binding paired with the node its addresses are from
(`Node::imports`, FX-26's `with-import`), so that node an outer region's,
the elaboration saying which; its scope still the walk's, of written
bindings, and the shadow restriction as for any import. Both front ends,
and `do` written as a test, both checkers.

## 290. The expander's other program-wide numbers, for a form's expansion cached (Kayak's `INCR_IMPED.md`, 2026-11-16)

Fresh names are numbered within each form (`typed-macros.md`, "Fresh
names per form"), and so are a procedural macro's aliases, `%~K.N:x`
("Aliases per form"); the `mu` table is gone ("Decided: `mu`s as values,
no table"). Still program-wide, and in a form's output, though nothing
but provenance reads them now: the expansions' numbers (a syntax's
`expansion`, `Span::expansion`, the register compiler's uses) and the
source keys (`source-base` and on: a made part's place, the trusted uses).
A cache keeps a form's share of each table and numbers it afresh where it
replays, or a per-form provenance is designed (keys must nest, a list's
around its parts', and tell apart what an ellipsis repeats), when Kayak's
driver says which it needs. And a session's texts placed one after
another by length (`Session::eval_base`, its REPL's text one), where a
module file's places are its own from its load's base, whatever the size
of those before. Each, when a cache of Kayak's needs it.
Found 2026-11-18 (§294): a place's file number is the FX-26 front end's,
counted within one handing of forms from 1, where the session's sources
(`Session::source`, the debugger's lines) and the Rust checker count files
session-wide: two numberings, which agree only where a session reads its
files in one handing. One numbering, the same in both parsers and kept by
a `.fasl` (a table of its files), is what §294's places wait on.


## 291. An instance's macros given on, and a module item's label apart from its binder (found 2026-11-17, building `binding-shapes.md`'s step 4 (c))

Step 4 (c) imports the macros of an instance of a file with module
parameters at a program's top level alone ("(c), as built"). Two things
wait, each a change of the language to discuss first:

- **Module paths.** For a module file to import an instance's macros and
  give them on, a template must reach the instance through the file:
  `(with (with mid lib) x)`, `(select (with mid lib) T)`. `with` and
  `select` took a variable, and an alias, `(define %inst lib)`, would name
  the instance's abstract types for itself (`%inst..t`). Done 2026-11-17
  (the user's go-ahead): paths in `with` and `select`, their abstract
  types their base's (`mid.lib..t`), kept by a `let` or `define` of a path
  (`docs/fx26.md`, "A *path* to a module"). Left: a template's `with`
  takes a module's name alone (`Aligner`'s template `with`;
  `macros.fx`'s), and a module file's import of an instance, whose
  values' `include` would be of an item, needs its own form; then the
  re-export. And `fixpt verify` has no rule for a path: a value a path
  reaches is, to the checkers, of the path's types (`mid.a..t`), and to
  the verifier of the module's own abstract `t`, so it refuses such words
  (`typed_cells.rs`'s `KNOWN_GAPS`: `modules/path-with.fx`,
  `path-deep.fx`); it never takes one wrongly. Its rule would be the
  checkers': a value that is a binding's component, by its term (`(field k
  b)` of the slot or global the binding is), at the binding's names for
  it.
- **A module item's label apart from its binder**, as a `moduleof`'s `abs`
  and `desc` items have (`(abs #:t u type)`): `(define #:limit %limit~… 3)`.
  With it, a captor that is a `module`'s item could be renamed and keep
  what the module gives; until then it is refused (`within_module`;
  `within-module?`), for a file's own macros and an instance's alike.

## 292. Fast, unsynchronized gensyms: a symbol's name filled in when first printed (the user's, 2026-11-17)

Done of it, 2026-11-17: ER's `rename` takes no tag. It gives `%~:x`, and
the expander makes it `%~K.N:x` in what the transformer gave
(`procedural::tagged`; FX-26's `tagged`), so a transformer is given
nothing of the expansion, and the `%apply` request's tag field is `0`:
Kayak's quadratic ER chains (C446) may key ER requests as it keys
syntactic closures'. The rest below, the names filled in when printed,
waits on the `Text` unification (2026-11-17's plan: symbol names in a
non-moving `Text` area, the `Interner` a view of the heap's symbols).

Step 1 of that, 2026-11-17: the process's texts (`fixpt_memmgmt::texts`),
UTF-8, each once, never changed, moved or freed, read as `&'static str`;
a heap's `Text` value an immediate of a text's number (`Value::text`); an
image's texts section (version 12), its words renumbered where a load's
process numbers its texts otherwise. Next: a heap symbol's name a `Text`,
the heap's `symbol_index` by text number (step 2), then the `Interner`'s
`Sym` a handle into the heap's symbols table, the Rust side holding heap
symbols and storing no names of its own (step 3), and `SymTable` gone
(step 4). The texts
are never freed, so a text is made only of what lives as long as the
process already, and no primitive makes one.

Redone under the heap's management (the user's design, 2026-11-17: names
are heap-managed, the collector freeing a name once nothing holds it).
Step 1, 84d65d27: `fixpt_memmgmt::names`, a heap's names (`Owner`), read
as `&str` through it or a `Holder`, freed by a sweep that frees nothing
held. Step 2, 2026-11-17: an interned symbol's name a name of its heap's
(`Heap::text`, `text_of`, `intern_text`), the symbol index by its
number, an image's texts numbered in its own order so a heap holding no
name yet writes none of their words (the front end, at each run: 31.0 ms
to 31.7 ms), copying to another heap by text; the process's texts store
removed. Step 3's first part, 2026-11-17: the `Interner` a `Holder` of names
(`fixpt-read`'s `intern.rs`), its own space or a heap's
(`Interner::of_names`), a `Sym` a name's number there, uninterned ones
the interner's own past `1 << 31`, `truncate` letting names go; in a
debug build a `Sym` carries its space's id, refused by an interner of
another (which found `ids::form_reading` folding a loaded file's trees,
read in the form's syntax, with another interner: the form's `Sym`s
read as other names). The names space in chunks, not 8 GB of address
space each. Its second, 2026-11-17: a runtime's interner of its heap's
names (`Runtime::new_preloaded`, `from_heap`), and the FX-26 session's
checker of the session heap's (`Checker::of_names`), so a name is kept
once for the heap and both; `SymTable`'s `note` and `heap_symbol` by the
name's number where the interner is of the heap's names, by its text
elsewhere (a scratch heap's, a fresh checker's). No printed order
changed. Step 4, in part, 2026-11-17: every heap made for syntax beside
its interner made of its names, so its symbols go by number: `aside`
gives its closure an interner of its scratch heap's names; a checker
makes its names first, its syntax heap made of them
(`Heap::unfixed_with_names`); a fresh checker, and one made again for a
convention, of the session heap's. Its rest, 2026-11-17: one heap for a
checker and all it reads and expands (the user's: "keep everything in
one heap"), so `SymTable`'s maps are gone and every symbol of syntax is
its interner's by its number, asserted. A session's checker is made in
the session's heap from the start (`Checker::in_heap`; it was made in a
heap of its own, lent to read the standard environment before its
names were set, then moved: a checker's interner then not of the heap
its syntax was first made in). A module file's macros share their
importer's world, so the handles its macros keep are into the
importer's heap, not one of their own. An `aside` keeps a heap of its
own: its readings are a closure's alone, of names of their own, nothing
of them kept. (Said here before, and wrong: that a module file's world
blocked this. Its interner was the importer's, but the panic was the
construction order.) A scratch heap stacked on the session's is what a
`letreap` is (`Heap::reap_enter`), if one is ever wanted: measured first.

Step 5 (the user's design, 2026-11-18). "Weak but symbols with bound
globals", as first planned, is unsound: a symbol's place is its identity,
its global's slot and its handle, and the Rust side kept that number bare
(`fixpt-engine`'s cached slot of `raise`, unbound while the prelude is
read; `static_symbols`; the scheduler's; the IR's `GlobalId`), so a place
freed and given again would be read as another global. The user's rule:
no number of indefinite extent; an owning handle or a rooted value, and
a newtype the owning crate alone makes. Its first parts, 2026-11-18: the
Rust side holds a symbol by a `SymbolRef` (`Heap::symbol_ref`), an
`Rc`-shared pin of its place, which it reads and sets the global through
(`global_at`) and never sees; a global it reads once by the symbol
(`global_of`, `set_global_of`); the raw slot accessors are the heap's
alone. Code holds the symbol, not its place: the Rust engine's words
(`GLOBAL k`, `SET_GLOBAL k`, the lowered `[GLOBAL name]`), as cellular
and native code hold a global's cell, which holds its symbol; the IR's
`GlobalId` is the global's name (a `Sym`), the expander's environment
binding globals by name. A name is a `NameId` (`fixpt_memmgmt::names`),
a space a `SpaceId`, a table's position a `Place` (the heap's); a text
value is made and read in the heap alone, only as a symbol's name; the
names index's several-of-a-hash an enum, not a sentinel. The symbols
table weak, 2026-11-18: at a major collection, a symbol nothing pins, its
global unbound, that the collection moves, is taken out of the table
(`Value::FREE_PLACE` there, the heap's alone) and kept only if the
collection reaches it another way (`weaken_symbols`, `weak_moved`);
else freed, its place given to the next symbol made (`free_places`),
and every name no symbol has and no holder holds then swept. A minor
collection keeps every symbol. An interned symbol's handle pins it. An
image (version 14) carries free places; a load takes them up, a splice
skips them. A text or a free place stored anywhere but where the heap
writes it is refused in a debug build (`debug_held`); the heap's own
writes of them go through the write barrier unchecked
(`store_barriered`), never around it: a barrier may need the value
overwritten (a snapshot at the beginning records it if it was a
reference), not only the one stored (the user's warning, 2026-11-18).
Its last part, 2026-11-18: a `SymbolRef` holds an uninterned symbol too,
in an entry of the table of those held, a root, let go before a
collection once no ref holds it (`release_unheld`); the numbered handles,
their marks and `UNINTERNED_HANDLES` gone. A `Sym` stays a number, its
interner's alone, good while the interner holds it; in a debug build it
carries the epoch its interner made it in, and one `truncate` let go is
refused where it is read, though its number is made again (no stale one
found by the suites). Done but for measuring a long session's reclaim
(2,000,000 symbols made and dropped: half the peak memory).

Step 2 as first done (a4be71eb, reverted, 2026-11-17): an interned
symbol's name a text of that store, its `symbol_index` by text number.
Wrong: an interned symbol lives as long as its heap, not the process, and
heaps end (sessions, scratch reads, syntax heaps, tests); the tables'
chunks made at run time are heap objects, so a heap may yet reclaim
symbols it no longer needs. Its names must be the heap's to free (the
user's, 2026-11-17: names under the heap's management, as the tables area
is, not the process's). To redo: where a heap's names live (a non-moving
area of the heap's own beside the tables area, freed with it, say), and
how the Rust side reads a name through a handle to a heap symbol while
the checker holds its heap only on loan. Measured then, for whatever is
redone: the front end's 9,884 names, interned at its load in 0.65 ms; an
image numbering its texts from 0 in its order, so a process holding none
writes none of their words.

Fresh names first (the user's, 2026-11-17): every fresh name is interned
today, so permanent (measured: about 350 bytes each, four per use of an
ER `swap!`, two per use of a `syntax-rules` one, linear in uses). They
become gensyms before the expanders' names reach the texts. Settled with
the user, 2026-11-17:

- **Identity.** `symbol=?` is identity for every symbol: an interned
  one's is its name's, a gensym equals itself alone, never an interned
  symbol of its spelling. An expansion shares its gensyms by tables of
  its own (FX-26's `fresh`/`fresh-of`; ER's `rename` and `tagged` need
  one), for lookup, not identity. A gensym is no immutable datum a
  compiler may rebuild: shared, never remade (`copy_graph` and literals
  to check). `string->symbol` stays `pure`.
- **An effect of its own.** The maker is `(subr gensym (string symbol)
  symbol)` (prefix, seed; a prefix alone, the user's: every fresh name's
  tag spelled before its seed, `%:K.N:x` for `%x:K.N`): `gensym` a
  nullary effect, as `alloc` for the optimizers (no call duplicated or
  merged, an unused one dropped, reordered freely), but of no region, so
  no `letregion` discharges it.
- **Seeded, named lazily.** A gensym records its prefix and seed; its
  pretty name (`display`, `symbol->string`) is built from them when
  first asked for, deterministic, from no counter. Its hash is computed
  when it is made, without building the name.
- **Uniform handles.** The Rust side holds one kind of handle, an entry
  of the heap's symbols table, which each symbol records (one canonical
  handle a symbol). An interned symbol's entry is permanent; a gensym's
  is made the first time it crosses to Rust, the table traced as roots,
  and released when the session drops its forms.
- **Round trips (Chez's `#{pretty unique}`).** By default no unique name
  is made: `write` gives `#{pretty}`, `pretty` its printed name alone,
  no identity. Sharing within a datum by datum labels (the user's,
  2026-11-18): a gensym written more than once is `#1=#{pretty}` first
  and `#1#` after; one written once, `#{pretty}`. Each `#{pretty}` read
  makes a new gensym, none found by its spelling: two gensyms of one
  printed name (two expansions' renames of one `x` under one tag) stay
  two. An image's gensyms are its own, and each load or read makes new
  ones, so no gensym of one run is ever taken for another's.
  Identity across runs is opted into: a build key (base a hash of the
  runtime's identity and the key; distinct keys the build's duty) or
  random (128 bits from the system, once a process; no time, no machine).
  Then `write` and a dump give `#{pretty unique}`, the unique name filled
  in then, and the reader and loader find a gensym by it in a weak table.

Order (the user's "Yes"): (a) the heap's seeded gensym and the uniform
handle table, the FX-26 maker; (b) `Text` steps 2 and 3; (c) the round
trips' reader syntax and table, then FX-26's expander's fresh names
gensyms, then Rust's, fields read where `%alias-base` parses prefixes.

Chez Scheme's trick: a gensym is an uninterned symbol allocated with a tag
saying its printed name is not yet made. Allocating one touches no shared
state. Only printing it for the first time (or `symbol->string`, or
writing it out) fills in the name, and that is what takes the
synchronized counter. Most gensyms are never printed, so most never pay.

For us: keep every symbol's name in an I-cell (`(icell string R)`), for
uniformity. An interned symbol's cell is written when the symbol is made;
a gensym's stays empty until first output. `symbol=?` stays identity, and
uninterned symbols already exist (`Interner::uninterned`).

Where it would help: ER's `rename` (`%er-renamer`,
`macros/procedural-prelude.fx`) now builds `%~K.N:x` with two
`string-append`s and a `string->symbol` for every name a transformer
renames, interning each in the one table. Kayak finds `er-syntax-transformer`
slow; this may be part of why. Maybe elsewhere too: `fresh-name`, the
expander's captor renames, `alias`.

To settle first:

- **Deterministic names.** A renamed name's text is part of what the
  checkers and compilers see, and of a form's cache key: it must not depend
  on how many forms came before or on the order things were printed (TODO
  §290, "Aliases per form"; Kayak's `INCR_IMPED.md` §5). So the name filled
  in on output cannot come from a process-wide counter. It should come from
  something the symbol already carries: its expansion's tag `K.N` and the
  name it renames, `x`, as `%~K.N:x` is made now, with only the string
  building and interning deferred.
- **Identity across the boundary.** ER's `rename` must give the same symbol
  for the same `x` in one expansion (`(eq? (rename 'x) (rename 'x))`). Today
  interning does that; a lazily named gensym needs a per-expansion table
  instead, which is unsynchronized because an expansion is one thread's.
- **What crosses to the Rust side.** Aliases are read back as strings by the
  Rust expander and checker (`%alias-base`, the readers of `%~…` names).
  Each crossing is an output that fills in the name, so first measure where
  the time actually goes.

## 293. No reference into another heap (the user's, 2026-11-17)

A `Value` says nothing of which heap it is a reference into, and several
heaps live in a process at once (a session's each, a transformer's, a
checker's own syntax heap, scratch heaps for a read, the heaps an image is
staged in), each its own address space of `MEM_WORDS` words. Copying
between them is always explicit (`copy_graph`, a splice's `given`, an
image), but nothing stopped a store of one heap's reference into another,
and a collection took such a reference for one an ended region left:
never followed, never keeping the other heap's object alive, so it
dangles once that heap is dropped, and reads another's object once a new
heap takes the address space.

Done, 2026-11-17: a collection refuses one where it meets it
(`Heap::copy_out_object`, both collectors, every root, card, table and
the symbols' handles): a reference to no word of the heap's memory is a
panic. One compare where every traced reference is classified; no suite
test met one.

And in a debug build, where a value enters a heap (`Heap::may_hold`,
`debug_held`): every store through `set_slot` (so `obj_set`, `set_car`,
`set_cdr`, `set_bloblet_slot`, the tables, the globals), machine code's
barrier's rest (`store_at_address`), `cons`'s and `alloc`'s fields, the
roots pushed or set, an uninterned symbol's handle made.

Left:
- **A release build's store check**, if its cost on the write barrier is
  small enough to measure as none.
- **Paths that write words raw**: the image loaders and splices (checked
  by `verify` where tests run it, the references they write their own by
  construction), `copy_within`'s copies, machine code's stores that its
  barrier's test does not send to the heap (a value machine code holds
  came from the heap, or from Rust through a checked store or root).
- **Suffix refs are as sound as any reference that stays in its heap**
  (`copy_graph` and a splice rebuild them, never copying one raw); but
  their owner is a word index of whichever heap reads it, not an address,
  so one that strays is caught only where it names no bloblet's byte
  here: elsewhere it names another object silently.
- **Handles on the Rust side.** A symbol's handle, and any `Value` the Rust
  side keeps, names no heap: the names redesign (§292) to brand them with
  their heap's serial, checked.

## 294. A module file's `.fasl` larger when compiled beside a file it loads (Heist's report, 2026-11-18; after the interning and any remaining macro work)

Seen at 05854885 (x86_64, native code, fasl format 3), in ratfink, a
symbolic executor in FX-26 of about 19 module files. Its top module file,
`main.fx`, takes 18 module parameters, each `(m-x (load-moduleof "x.fx"
m-core ...))`, the last `(m-fx26 (load-moduleof "fx26.fx" m-core m-print
m-syntax m-numbers m-reader m-library))`; a driver, `ratfink.fx`, loads it.

- `fixpt compile-file fx26.fx main.fx` (the others compiled already):
  `main.fasl` 5,990,441 bytes. `fixpt compile-file main.fx` alone:
  515,879. Every other `.fasl` the same either way. `check.fx` with
  `main.fx` does not; `fx26.fx` and `main.fx` is the smallest pair that
  does; the whole program in one call gives the 6 MB one too.
- Line 30 of the big one, a `type` line, is 5,482,760 bytes: `type
  (moduleof (val input (subr (read (globals %fasl-dep:1 %fasl-dep:2))
  ((moduleof (desc rf-st (maxeff ...)) (desc rf-eff (maxeff ...)) ...`.
  In the small one the line is `type ` and nothing. Otherwise the same:
  headers, dep lines, code sections of the same sizes. So compiled
  together, `main.fx`'s whole interface seems written out, each
  parameter's `moduleof` expanded inline, likely again and again down
  the chain of parameters that take earlier ones.
- `fixpt run ratfink.fx`: 6.3 to 6.6 s with the big `.fasl`, 0.7 s from
  source, 0.64 s with the small; the same results. (Their earlier
  "fixpt-fasl-run" report blamed the 18 parameters: wrong, it was this.)

Expected: a file's `.fasl` the same whatever else the call compiles; its
type line, if wanted at all, no larger than alone. Heist has a script
that copies the files to a temporary directory and prints both sizes,
and can send it with the ratfink, kit and combo sources. Not bisected.

Found, 2026-11-18 (ratfink copied from `~/Dev/LangPlay/heist`, read only):
three causes, the first fixed, two to discuss.
- **Its macros left at the session's top level (fixed).** `compile-file`
  read a file's text for its maker as a program's forms are read
  (`read_in`), which expands as it reads, in the session's checker: so it
  defined the file's macros at the session's top level. `fx26.fx` has a
  macro `loop`; `main.fx`'s own `iterate`, binding `loop` as a name, was
  refused when `main.fx`'s text was read next ("`loop` is a macro's
  name"), no maker was made, and its whole type was written instead, each
  parameter's `moduleof` spelt out (5.98 MB). Now its text is read as it
  is, nothing expanded (`Checker::read_plain`): the maker is its
  parameters and the rest as written.
- **Its loads, transitive or not, by how they were read.** A file's
  `.fasl` must name each file whose hidden global its type or maker
  mentions, those it loads through another too (`layer3.fx`'s type reads
  `layer1.fx`'s, loaded by `layer2.fx`), or that global is written by its
  key where it was compiled (`%shared:module-files/layer1.fx`), which is
  another where it is read. They are named only by accident: a fresh
  `.fasl` read while another file is read loads its own loads in that
  file's frame (`reading_deps`), so they are the reader's too; a file read
  from source loads them in a frame of its own, so they are not. So
  `main.fasl` compiled after `fx26.fx` from source named not
  `fx26.fx`'s loads (`table.fx`, `table-types.fx`, `kit/chars.fx`), and
  compiled alone, reading `fx26.fasl`, did; and a type of a transitive
  load's global, compiled beside its source, is written by its key. (A
  frame of a `.fasl`'s own, tried first, broke `modules/load-layers.fx`
  read from `.fasl`s: taken out.) Wanted: each file's loads closed, a
  file's its own and each of theirs, whatever read them; to settle first,
  the path a transitive load is written by, as the file's loader finds it
  from the file's own directory (a load's path is its own file's now).
  Done 2026-11-18 (the user's choice of routes, over paths closed): a
  file's loads are its own, read from source or from a `.fasl`
  (`parse_load_kept` gives a `.fasl`'s read its frame too), and a type or
  maker names a load's load by its route, `%fasl-dep:i.j…`, the `j`th load
  of its `i`th (`fasl::route_name`, `fasl_routes`), which the loader
  follows through each load's own (`routes_resolved`). `layer3.fasl`'s
  type names `layer1.fx`'s module `%fasl-dep:0.0`; ratfink's `main.fasl`
  the same loads, type and maker compiled alone or after `fx26.fx`, 505,352
  bytes either way. Tests: fasl.rs (a load of a load named by its route;
  a `.fasl` keeps its loads whatever was compiled before it).
- **Places in code numbered by the session.** A place in register code
  is `1_000_000_000 * (file - 1000) + char`, the file by the order the
  checker read it (`files_read`); so `main.fasl` compiled after `fx26.fx`
  says its file is another number (37 bytes differ, as 3 for 2), and a
  `.fasl` read where files were read in another order may name another
  file in a place it reports. §290's kind of number: a `.fasl` would keep
  its places by a table of its own files, renumbered where it is read.
  Tried 2026-11-18 (the user's way: no renumbering, the `.fasl` a table
  of the numbers its places use to their files' paths, which a loader
  registers as its code's source, `crate::sources`, each loaded register
  word's source set to it; the word's source made four fixed bytes for
  that), and stopped, not committed (the patch kept, the session's
  scratchpad `q2-places-wip.patch`). What it found: a place's file number
  is not the Rust checker's (`files_read`, session-wide) but the front end
  written in FX-26's, by the files read in one handing of forms, from 1
  (`syn.rs`'s `LOAD_BASE_STEP * read`): `compile-file other.fx helper.fx`
  places both files' code in "file 1". So such a table must be made of
  that handing's own list of files (`syn.rs`), not `Checker::file_paths`;
  and within one session two files read in different handings may share a
  number, while its source (`Session::source`) is keyed by the Rust
  checker's: likely wrong lines in a session already, where its files are
  read across forms (the jit-lines tests read all in one; not shown yet).
  And a native `.fasl`'s code is kept as compiled, so no lines are made for
  it where it is read at all: a place in a `.fasl` matters only where its
  words are compiled as it is loaded (`--cellular`, or the other
  convention). Left for §290: one numbering of files for places, the two
  parsers' the same, before a `.fasl` keeps them.

Measured: `main.fasl` about 505 KB either way (was 5,984,499 bytes
compiled with `fx26.fx`); `fixpt run ratfink.fx` 0.72 s from it, 0.77 s
from source. Test: fasl.rs, a `.fasl` keeps its maker whatever was
compiled before it.

## 295. Local binders and macro names, and `with` and macros (the user's, 2026-11-18: to revisit)

The kernel's forms brought under the same rules: §341 (2026-12-08).

Today a macro's name is reserved: no binder may bind it, nor any
definition define it (`typed-macros.md`, "Not yet", 2026-11-07; the
alignment's "`x` is a macro's name, which is not bound", both front
ends). Never meant, the user's: that a `let` or `lambda` binder, or a
name a macro's use passes to be bound (`(iterate loop …)`, binding
`loop`), is refused because some macro of that name is in the
top-level scope. That is anti-modular: a macro defined at a top level
breaks binders written elsewhere, which never meant it (found by §294,
where a file's macros leaked to the session's top level). And it leaves
a gap: `(let ((foo 2)) foo)`, `foo` a macro, reads the body's `foo` as
its use, the `let` shadowing nothing (`typed-macros.md`, trailmarks).

Why it was held: a `with` binds what its module gives, which the
expander cannot see, its module's type known only to the checker; so
`(with m (clamp x))`, `m` giving a value `clamp` and `clamp` a macro, is
either a call of the value or a use of the macro, and the expander must
decide before the checker knows (refused since 2026-11-07: "`clamp` is a
macro here, and `m` gives a value of that name"). And checked uses rely
on a head meaning at expansion what it meant where the macro was defined
(`typed-macros.md`, "What it relies on").

To discuss:
- Lexical binders (`let`, `lambda`, `letrec`, a use's binders) shadow a
  macro in their scope, as in R7RS and Herman's: the expander sees each,
  so nothing is undecided. What the checked-use argument needs then: a
  head is the macro where no binder in scope shadows it.
- `with`, whose bindings the expander cannot see: the user's intuition,
  second-class signatures declared where a `with` (or a module parameter)
  is, so its names are known before checking ("shades of C header
  files"); or a `with` naming what it binds; or what a `moduleof` the
  expander can read already says (a file's `load-moduleof`, its maker's
  type); or the refusal kept for `with` alone.
- Definitions at a top level of a macro's name (a global named as a
  macro, a later `define-syntax` of a global's name): what `docs/fx26.md`,
  "Redefinition", says of each.

Decided (the user, 2026-11-18): the first part, lexical binders shadowing
a macro, built first, in both front ends; `with` made explicit about what
it binds instead, in steps (§296). Measured for it: of the `with`s whose
body is more than a name, 89 in Fixpt's FX-26 tests bring 228 names, 10
shadowing something outside (the standard `get`, and `clamp`, the test of
the refusal); 58 in Kayak's compiler (`bce2244`) bring 6,931, 120 of them
bound outside as well (11 names: `digits-value`, `poly-type?`,
`made-here?` at its top level, the rest a nested `with`'s or a local's),
none used in the body. Every `with` in Fixpt's corpus, Kayak's and
ratfink has a shape read from the syntax or a type already written.

Built (2026-11-18), the first part, both front ends: a list a macro's
name heads is read by its scope, as the program's walk finds it
(`Aligner::program`; `macros-scopes.fx`'s `program-scoped`): an
application where the program wrote the head (a template's is its macro,
by hygiene, its own binders fresh names), it makes no description, and a
binder around it binds the name (a `let`'s, a `lambda`'s, a use's by its
signature); else a use. Read to a fixed point, each list read anew only
where none around it is, so each round settles one for good. The
expander finds a form's uses so, each whole, expands each, and reads
what it makes in its turn with the macros' names bound around the use
(`Macros::expand_region`; `expand-region`); every program walk reads
heads the same way (the walks after expansion, a contract's checks). A
use's binder may be a macro's name; a template's own may not, not yet,
nor a definition of one; `with` as before (§296). Kayak's stage 0
(`bce2244`): 9.7 s, as before, its output the same. Tests:
let-shadows-macro.fx, use-binds-loop.fx, use-binds-macro-name.fx (was
bind-macro-name.fx's refusal), template-head-hygienic.fx,
template-binds-macro-name.fx.

## 296. `::` paths, then `with` naming what it binds (the user's, 2026-11-18)

To make what a `with` brings into scope obvious, where today a body
`with` binds every name its module gives (Kayak's compiler: 67 of its 75
`with`s open a body, of modules of hundreds of names). Two steps:

1. **`id1::id2::id3`**, short for the path `(with (with id1 id2) id3)`:
   each element must come from the one before it, refused otherwise (the
   path form's rule, §291; not `(with id1 (with id2 id3))`, which would
   find an `id2` from outside where `id1` has none). No identifier in
   Fixpt's corpus, Kayak's or ratfink has `::` in it (2026-11-18). Split
   by the expander, not the reader, where the alignment says a name is an
   expression or a type: a quoted symbol, or a macro's operand of the
   datum shape, stays one symbol; a binder written so is refused. In a
   type position, `m::t` is `(select m t)`, `a::b::t` `(select (with a b)
   t)`; `m..t`, the name a binding's abstract types have, is another
   thing and stays. At a head, `(m::f x)` is a use of `m`'s macro `f` where
   `m`'s shape says `f` is one, by its binding shape. Both front ends.
   Built (2026-11-18), both front ends, but the head's macro: the expander
   writes a path where its walk finds a name referred to, a value's or a
   description's (`Macros::uses_found`, `path_written`; `macros-scopes.fx`,
   `macros-exports.fx`'s `path-written`), each `with` noted as a
   template's `(with m name)` is, so the checkers refuse a name its module
   does not give, saying the path, never taking one from outside (a `with`
   whose body is a name looks there otherwise). At an operator a path is
   the value; a macro in a module's shape waits for those (binding-shapes'
   "Macros in shapes"). `fixpt verify` has no rule for a path still
   (§291's `KNOWN_GAPS`, `colons.fx` with them). Tests: modules/colons.fx,
   colons-macro.fx, colons-missing.fx, colons-outer.fx, colons-binder.fx,
   colons-empty.fx.
2. **`(with m #:binding (id1 id2) body)`** once `::` is in and Kayak has
   taken it up: a `with` whose body is more than a name lists the names it
   takes, each one the module must give; `(with m x)`, a selection,
   stays, as `m::x` may expand to it. The expander then needs of a
   module's shape only which listed names are macros, and their binding
   shapes (the user's leaning: a module's signature gives its macros). The
   rewrite is mechanical: the checker records which of a module's names
   each body uses (`with_vals`); 101 such `with`s in Fixpt's corpus, 67 in
   Kayak's compiler, 122 in Kayak's tests. Left to look at apart:
   `include`, which brings a module's names into a module's items, and a
   template's `with`.

## 297. Byte-identical `.fasl`s, for hermetic builds (the user's, 2026-11-18: later, if wanted)

A `.fasl` now says the same thing whatever else its `compile-file`
compiled (§294: its loads, type and maker), but not in the same bytes:
numbers of the compiling session's stay in it, the places' files (§290,
§294) and the image's digest that follows from them. Nothing depends on
the bytes, so this is not wanted now (the user's: extra complexity and
overhead not needed yet). It may be the right answer for hermetic or
reproducible builds: then an option of `compile-file`, or a variable of
the environment, asking that a `.fasl` hold nothing of its session's,
each such number made the file's own as it is written.

## 298. A parameter chain importing macros compiled in time doubling with each file; a `.fasl` whose load cannot be made refused (Heist's report, 2026-11-18)

Done 2026-11-18. (1) Each file of a chain, each taking those before it as
module parameters and importing a file's macros, took about twice as long
as the one before (10 files 2.6 s, 0.09 s each with its own copy of the
macro; Heist's `eldoc.fx`, 12 parameters, out of memory at 16 GB): the
parser written in FX-26 is handed, for a file that imports macros, the
forms of each file a form before made (`macros-imports.fx`'s `file-of`),
and `syn.rs`'s `supply_loaded_in` read each such file and supplied its
loads again at every file that loaded it, `f0.fx` read 1,042 times for 8
files. Now once a handing (`Seen::forms_read`): 10 files 0.17 s, 20 files
0.70 s. A file is still read again in each handing (each form's), so the
time is about the square of the chain's length, small at these sizes.
(2) A `.fasl` an older fixpt wrote recorded a load in another file's
spelling (`editor/buffer.fasl`, `macros.fx`, `kit/lists.fx`'s), as a
`.fasl` read while another file was read gave that file its loads, fixed
by §294's routes (each file's loads its own); and a `.fasl` whose load
cannot be made from its directory was refused, "cannot read `macros.fx`",
until deleted by hand. Now it is stale, its file read from source
(`fasl_load`). Tests: fasl.rs (a parameter chain importing macros compiles
in its length; a `.fasl` whose load cannot be made is stale).
(3, entry 13 of Heist's should-work note) A program's `import-with-syntax`
read its file from the working directory: `fixpt run prog/main.fx`, and
`compile-file` of a program's file, read its forms, which expands their
macros, before setting its directory, set for running alone. Now from its
reading on (`fx26.rs`'s run, `compile_program_file`). Test:
import_with_syntax.rs (a program's import reads from its directory).
(4, Heist's `fixpt-macro-imports-2.md`, items 1 and 2) A file's macro whose
expansion uses another of its file's, a procedural one, imported only by
the name the importer gives it (`%syntax:key:pw`): in a module file, a
`syntax-rules` template's use of it was taken by the expander written in
FX-26 for a `syntax-rules` macro of no clauses, its transformer kept by the
file's name alone (now by the importer's too, `procedural-as!`); and a
transformer's renamed name of it (`(rename 'pw)`) was taken for a standard
name, `(with #%fx pw)`, at a top level and in a module file (now the
importer's name for it, by the file's macros' map each of its macros'
environment carries: `DefEnv::File`'s `internal`, `def-env`'s fourth;
`procedural_opened`, `file-macros`). Test: import_with_syntax.rs (a file's
macro expanding to its procedural one). Their item 3, the macros of a file
with module parameters imported of a module parameter, is §300.

## 299. A stale `.fasl` answered by its caller (the user's, 2026-11-18)

A `.fasl` not used is out of date, as a build expects (another fixpt made
it, its source, a type it names or a load changed: its file read from
source, said), or not as a build left it (its header damaged, a load it
makes cannot be made, a route reaches no load, its type does not read
back: a bug's, or a build's damage). Decided (the user's): the second an
error by default, and the caller may answer either; a handler written in
FX-26 may write to stderr alone, for now.

Built 2026-11-18, the Rust side: `fasl::Staleness` (`Expected`,
`Suspicious`), `fasl::StaleAnswer` (`Source`, `Refuse`), the checker's
`suspicious_fasl` (refused by default; `FIXPT_STALE_FASL=source`, or a
driver's setting, reads the source), a refusal saying what to do (delete
it, or the variable). Module files' `.fasl`s; a program's (`,load`'s) as
before, each reason read from source.

Built 2026-11-18, the front end's policy: `conductor.fx`'s
`stale-policy`, `(subr (io stderr) (string string string bool bool)
stale-answer)`, given the `.fasl`, its file, why, whether suspicious and
the driver's setting's answer, `stale-answer` `(sumof (source unit)
(refuse unit))`; at first the setting's answer; entries
`stale-fasl-answer`, which the checker asks through the runtime lent it
(`fasl.rs`'s `stale_answer_asked`), wherever a front end is, and
`stale-fasl-policy!`, which replaces it. A refusal of one out of date says
the policy refused it.

Left: a driver's or a REPL's way to give a policy written in FX-26 (a
session's method taking its text, made a procedure and given to
`stale-fasl-policy!`), and its test, the answer changed by it. And later
(the user's, 2026-11-18: plausible, saved for later), a handler found by a
mark key around code that checks code (`session-check`, `stage`), each
staging form's lowering reading it (`first-mark`) and passing it on, in
every place those forms are handled.

## 300. A module file importing the macros of a module parameter (Heist's `fixpt-macro-imports-2.md`, item 3, 2026-11-18)

Heist's editor: `frame.fx` takes module parameters, and so does each of
the 7 files that would use a `define-frame-command` macro, each receiving
`frame.fx`'s instance as a parameter of its own (`(m-frame (load-moduleof
"frame.fx" …))`). The macro must be `frame.fx`'s (its template names
`frame-action` and `frame`, which `frame.fx` defines), imported of the
instance the parameter is: `(import-with-syntax m-frame)`. Refused today,
as is an instance made at a top level, `((load-module "lib.fx") base)`
(only `(proj …)` of regions is taken). This is `binding-shapes.md`'s
"Macros in shapes", Bawden's case: a parameter's declared `moduleof`
(a `load-moduleof` of a file) names the file, so which macro definitions
its instance's macros are is known before checking, and a template's free
names reach the instance through the parameter, `(with m-frame x)`. To
design (the user's), with Heist's second wish: an instance made at a top
level, `((load-module "f") m …)`.

Decided (the user's, 2026-11-18), after discussion:
- A module parameter's macros: `(hide (import-with-syntax m-frame))` in
  the file that has the parameter, refused outside a `hide` (they are not
  given on: `m-frame` is that file's parameter, which no importer of it
  sees; giving them on is §291's re-export). Macros only: how the
  parameter's values are seen is its declaration's (included, or
  `qualified`).
- Expansions reach the hidden members of the file a macro is defined in,
  as syntactic closures carry their environment (Bawden and Rees 1988),
  at run time as Bawden's frames (POPL 2000): a free name of a template
  that its file does not show becomes a closed reference to a member of
  the instance it reaches, `(%member m-frame k)`, the expansion carrying a
  table of what each `k` is (the definition it names, its type in the
  file's terms), which the checkers are given as they are given the
  expander's other tables (`Withs::projections`, `with-uses`); not a
  written path, no `%hidden:` name in a type a program writes. An instance
  of a file whose macros need such members carries one more member, a
  record of exactly those values, Bawden's frame, `k` a slot of it; the
  checker's type of the file has it, unwritten, so no module without it
  passes for one with it. Not 3-D syntax: the instance is made at run
  time (`m-frame` a parameter), so no value could be put in an expansion.
  A procedural macro's renamed name of a hidden member not kept: refused,
  for now. Steps: the frame and its types (both checkers, the compilers,
  `.fasl`s, the verifier); the closed references and their table (both
  expanders); a parameter's macros imported; an instance made at a top
  level, `((load-module "f") m …)`, taken as `(proj …)`'s is.

Refined (the user's, 2026-11-18): a transformer may pass `rename` to code
no reader of the file sees, so what a name means must be the renaming's
own, and the environment it closes over complete. So the frame is an
ordinary shown member of its own name, `%frame:F` (`F` a hash of the
file's text), `(let ((%fr:x x) …) (module (define x %fr:x) …))`: every
hidden value if a macro of the file is procedural; else those its macros'
text names. A name a file's macro means resolves shown, then frame, then
(a name the file binds but does not keep) refused, then standard.

Built 2026-11-18, step 1, the frame; step 2, a file's macros' names
resolved through it. The Rust checker makes it (`Checker::frame_text`),
from the file's forms its own macros' uses expanded (a hidden
`define-datatype`'s and `import`'s expanded too) and its parameters' files'
shapes, where it shapes the file (`file_shapes_of`) and reads it
(`read_module_file_at`), kept by the text's digest and directory
(`syn::frame_made`); the parser written in FX-26 is handed the file's text
with it (`syn::file_text`), made then by a checker of its own if none read
the file before (`Checker::frame_made_for`: a test may run the FX-26
checker first). A file's macro's name it does not show resolves `(with
(with inst %frame:F) x)` if the frame holds it, before any standard name
(`DefEnv::File`'s `frame`; FX-26 `def-env`'s fifth and sixth, the scope's
sixth and seventh, `frame-of`, `alias-written`); a template's name the
frame holds is no longer refused. Nothing the file binds and does not keep
can be reached: a procedural macro's frame keeps every hidden value, a
`syntax-rules` one's every name its macros' text writes. The expander's
shapes keep `%frame:` names (`Macros::own`). Later, if wanted: the frame
made by the front end written in FX-26 itself, which needs a file whose
macros are imported expanded and shaped before its importer is (the Rust
checker's order), not after every file's own expansion.

Built 2026-11-18, step 3, a parameter's macros, and the frame's
descriptions. `(hide (import-with-syntax m))` of a module parameter `(m
(load-moduleof "f" …))` defines `f`'s macros as that instance has them
(`define_file`'s `instance`; FX-26 `import-in-file`'s `ps`, `params-loaded`),
no `include`; refused outside a `hide`. The frame holds the descriptions too
(Heist's `lib.fx` names a type its parameter gives it), each by an alias
of its own, `%ft:T` (a module's `define-type T T` would name itself):
`(define-type %ft:t t)`, `(define-effect %ft:e e)`, `(define-type (%ft:f
(p k) …) (f p …))`, its kind read from the definition, the file's own or
its parameter's file's (`Checker::desc_alias`; an `import`'s `(type t)`
taken for a type's); a template's name of one is `(select (with lib
%frame:F) %ft:T)` (`Action::FrameType`; FX-26 `act-frame-type`,
`frame-selected`). Kept for now (the user's, 2026-11-18, after asking
whether to forbid a parameter's macros instead; Heist's first wish).

Step 4, an instance made at a top level, `((load-module "f") m …)`, taken
as `(proj …)`'s is: deferred (the user's, 2026-11-18), as Heist's files
are module files and it was their lesser wish.

## 301. Scaling tests: superlinear growth caught where it is made (the user's, 2026-11-18; beside §176)

We keep finding quadratic (and twice exponential) costs only after someone's
program grows: each is a step linear in "the rest of the program" run once
per item. Found so far (TODO, DONE, `docs/performance.md`), by what grew:
top-level forms (§240; 1e8b983a, each definition's names held to every
later form); globals looked up per use; a `,load` session's forms; a
quoted datum's length; a list's in the reader; type names in scope; a
module type's components; a type's regions; a procedure's instructions
(§114, `webs`); compiled pieces (jitdebug); nested `append`s (§277,
exponential); a form growing at each expansion; files in a parameter chain
(§298, doubling).

Cost effects (§176's first item) would say so in a type, but need sizes
on data the front end threads unsized through state and closures, and
cover FX-26 alone; several of these were Rust's, or between the two.
First, tests that measure growth, by counts (instructions, `perf stat`,
steady to about 1%; allocations), not times: a program at sizes N and 4N
along one axis, failing where the ratio is well above 4.

The axes from the grammar, not a hand list: `macros-kernel.fx`'s
`kernel-forms` and `scope-forms`, read by both expanders, give each
form's operands in Herman's notation, its repetitions (`mu` lists: a
`let`'s bindings, `formals`, a `module`'s items, `variants`) and its
binding structure (which names each position binds). Descriptions are a
leaf there (`desc`; `type-forms` lists their heads alone).

Type correctness by growing typed seeds, not generating from nothing:
- Seeds: the test programs (about 1,000), which check.
- Width: at a repeated position, an element copied k times, its binders
  made fresh by the binding structure, so nothing is captured.
- Depth: a context `C` around a subterm of its own sort (`(+ [] 1)` in an
  expression of type `int`, a `let` around its body) pumped, `C[s]`,
  `C[C[s]]`, …, as the pumping lemma's construction; its binders renamed
  apart at each copy. Types and effects, at `desc` positions, pumped the
  same way, their contexts found in the seeds, the grammar not having
  their structure.
- Products: two positions of one seed grown together (scope size times
  uses, a type's width times its depth): single-axis growth sees each
  linear.
- The checker the oracle: each grown program checked at each size; one
  that does not check dropped, so no proof of type correctness is
  needed; one that checks at N and not at 4N said, a bug or a limit.

Outside the grammar, written by hand: files in a chain and a fan
(`load-module`, `load-moduleof`, `import-with-syntax`), a REPL session's
length, `.fasl` loads. And an empirical net for products: real programs
(Kayak's stage 0 from its pinned snapshot, ratfink, Heist, the front end
itself), each file's cost against its size, outliers looked at; each
found names a pair to grow.

To start: a few seeds, expressions' width and depth, both checkers and
the run; then the hand-written file axes; then products. What it finds
says where §176's cost effects would pay.

## 302. What a program leaves live: a full collection at its end (the user's, 2026-11-18)

Measured 2026-11-18 (`fixpt eval` of 1600 top-level definitions each
using a macro, `syntax-rules`): the session heap at most 4.5 M words in
use at the end against 1.3 M at 100 uses, about 2,000 words a use, and no
major collection in the run, so promoted garbage counts as in use. The
symbol table is not it: 10,553 symbols for an empty program (the front
end's names and the standard environment), about 3 more a use (the
definition's name and two fresh names; ER's more, some freed by the weak
table), about 2 MB at 1600.

Wanted: `FIXPT_GC_SUMMARY=exit`, at the program's end one full collection
(`Heap::collect`: the nursery, the old space, the code area, the symbols
nothing holds and their names), then what is live: words, by kind
(`sro.rs`'s kinds), globals, symbols, names, the code area's bytes. A leak
is what grows with a program that keeps nothing: forms that are
expressions, not definitions (each `define` keeps its value, type and
code for the session, rightly). What grows, `sro_referrers` of its kind
says who holds. A metric for §301's scaling tests too. Not covered: the
Rust side's (the checker's interner, Rust's allocations,
`FIXPT_ALLOC_PROFILE`'s), the JIT's pages.

## 303. Churn: about 144 KB allocated a macro use and dropped (the user's, 2026-11-18; looked at first)

Measured 2026-11-18, the same programs as §302: 28.9 M words allocated
over 1600 uses, about 18,000 words a use, in 27 minor collections (19 ms
of the run's 1.0 s: collecting is cheap; the work that makes the garbage
is not). The profile of `fixpt check` of 1600 ER uses had
`Heap::make_string` 5.4% and `interned_name_string` 3.2% self (a
symbol's name made a string at each `syn-name`, `head-name`), and
`Heap::alloc` 2.6%. To find: allocation counted by what makes it, an FX-26
function or a Rust one, as `FIXPT_ALLOC_PROFILE` samples Rust's; then the
largest makers made not to.

Counted 2026-11-19 by the cell profile (`probe_phases_as_register_code`
with `FIXPT_PROBE_FILE`, `docs/performance.md`'s table of tools; the
probes, broken since 2026-11-07, fixed), at 100 and 400 forms, words a
form: parse 1,600 a plain `define`, 5,900 a `syntax-rules` use; check
8,500 and 9,200.

- **Done:** check's 7,650 of them were the modules' descriptions in scope
  (TODO §138) gathered for every type printed, `bool` too, each gather a
  1021-bucket array, every binding in scope consed to a list and its name
  made a string: N globals, N lines printed, N² (`k-selects-gather!`; the
  Rust checker's `module_selects`, outside the heap). Now gathered at the
  first part of a type a `select` could name (`k-select-by`,
  `select_named`), printing changing no binding nor link; and the walk
  makes nothing of a name not a module's. Check 857 and 1,507 words a
  form; its cells at 400, 112 M to 19.6 M. Native `fixpt eval` of 1600:
  0.76 s to 0.65 s plain, 1.03 s to 0.94 s `syntax-rules`, 1.07 s ER.
  Left: a type that does have such a part still walks every binding in
  scope. Walking module bindings alone needs a binding's type known never
  to become a module, which links (`set_link` of an `App` or a `select`
  node) do not promise; not done.
- **Done (2026-11-19), a table with undo (the user's choice):** `k-record`
  copied `k-defs`, every definition, at each definition, to drop a
  redefined name's (`k-defs-without`: 9,900 words at 100, 159,600 at
  400), and `k-defined?` walked it for each name defined. `k-defs` stays a
  list, put back by putting it back (`check-try`, `check-staged-undo!`);
  beside it a table of the names it defines (`k-def-name?`), each change
  logged with what it changed, a snapshot the list and the log's epoch and
  length (`k-defs-snapshot`), put back by undoing the log to it
  (`k-defs-restore!`), or, one the log cannot reach (a reset since, or an
  undo past it), by the table made again from the list. The list is
  copied only when a name is defined again. The Rust checker's `defs`, a
  `Vec` each record `retain`ed, is `Defs`, the list and the set of its
  names. Check 366 and 1,016 words a form; its cells at 400, 19.6 M to
  11.4 M. `fixpt eval` of 1600: 0.65 s to 0.59 s plain, 0.94 s to 0.86 s
  `syntax-rules`, 1.07 s to 1.00 s ER.
- **Open, parse:** a macro use's 4,300 words more than a plain `define`
  are spread out: shaping (`fill-shape`, `shaper-begin!`), the nodes made
  (`lst`, `atom`), names made strings (`syn-name`), transcribing, source
  keys. No one maker.
- **Looked at (2026-11-19), parse by cells:** linear. A form of 100 and of
  400, `(define vN bool (my-or #f #t))` against one alike in size,
  `(define vN bool (if #f #t #t))`: 114,600 cells and 5,900 words a form
  against 43,800 and 2,200. The 71,000 more by file: `macros-nodes.fx`
  12,200 (`node-new`, `sig-of`, `fits-within?`), `parser.fx`'s accessors
  9,100 (`syn-symbol?`, `syn-head`, `nth`), `macros-types.fx` 9,000
  (`vars-map`, `addr=?`, `kind-of`), `macros-syntax.fx` 7,200,
  `macros-align.fx` 6,300, `macros-scopes.fx` 5,500, transcribing,
  numbering and source keys 11,000, `regcode.fx`'s keys 3,300 (an array
  doubled). **Done:** `macros-syntax.fx`'s 4,900 were `words-have?`, a
  walk of the kernel's 140 `reserved-words` for each name, about ten a
  use, most names none of them. Now tables made once from the kernel's
  lists (`reserved-table`, `description-words`, `description-heads`,
  `type-forms`), a name found by its symbol's hash (as Clinger's `case`,
  §46): 114,600 cells to 109,600, the lookups 275 a form. The Rust
  expander's `reserved` a set made once, as its description words were
  already. The rest is the expander's work on each node, no one place.

## 304. Heist's should-work note: macros and modules (Heist's, 2026-11-19)

`heist/docs/requests/should-work.md`, 24 entries, each with a repro under
`heist/docs/requests/bench/should-work/` (a draft of Heist's, not yet a
request). Every repro run again on 15385cf5 (2026-11-20): each as quoted;
12, 13 and 21 fixed already. Grouped:
- **Bugs.** 15, 16, 14 and 24 **done (2026-11-20)**, below. 24, `fixpt check` of
  a module file: a file of definitions alone is a program too, whose
  globals a later definition may change, so `b` reading `a` has an effect
  that in a module it has not; wanted (the user's, 2026-11-20), `fixpt
  check` taking a file headed `module-parameters` as a module (it is
  refused now, "not an expression in the FX-26 kernel", entries 18 and 19
  too), and `--module` for a file of none; no header of intent (not yet).
  17 (a module from a record field typed again) and 22 (`include` of a
  shared load copies its code into the `.fasl`, 909,039 bytes against
  65,109) are to look at.
- **Signatures that cannot say a binding structure** (1, one rib of
  several binders; 4, 5, 6, 7, 8, 9; 10 is §289): to discuss.
- **What a refusal and the docs say:** 2, facts' order is rings' order,
  and the refusal "placed in the scope of other bindings" names nothing (9
  of the entries); 3 is §273.
- **Modules:** 11 (parameter chains), 18, 19, 20. **Cost:** 23 (phase 1
  made for any procedural macro, about 15 ms).

**15, done (2026-11-20).** A hidden `define-type` naming a later one was
refused by the Rust checker alone ("`nodes` is not a type"; the checkers
disagreed): `parse_module_in_scope` declared ahead the `define-type`s of
the module's own items, not a `hide`'s, as the FX-26 checker does from its
items, hidden ones among them (`k-module-type-names`). Now a `hide`'s too.
A hidden type is still seen by the module's items, outside the `hide` too,
and by nothing outside the module. Test `modules/hide-type-ahead.fx`.

**16, done (2026-11-20).** A definition's signature's `poly` binders were in
scope in what it is defined as at a program's top level alone; in a module
(a file or `module`), neither checker put them there, so `p` was "not a
region". Now `define`, `define*` and `define-rec` in a module as at the
top level: `parse_signed` (`Checker::bind_signature`); `k-resolve-signed`,
`k-bind-signature` moved to `check-modules-read.fx` from
`check-proofs.fx`. Test `modules/poly-scope-module.fx`.

**14, done (2026-11-20; the user's choice, C).** A `load-module` in a
`begin-for-syntax` was "not read": phase 1's forms are run by their
namespace's front end through `session-step`, which began
`(loaded-files! nil)`, and they were held as text alone, so a relative
path in one said nothing of where it was written, two forms of one text in
two directories were one namespace's, and a refusal in one was said at the
`begin-for-syntax`. Now a phase-1 form is its text and its file's
directory (`phase1::Form`; the FX-26 expander's a string of both,
`macros-written.fx`'s `phase1-form`), `""` the program's: `top.rs`'s
`own_dir`, a file's key's (`dir_of_key`, `key-dir`), so both expanders
make the one namespace. Its namespace is named by the directories resolved
too (`forms_digest`). Each form run is given the files it loads, found and
read from its directory, and those they load from theirs, depth first, as
a program's (`syn::loads_given`), and read by the namespace's own reader
(`session-step`'s `given`, `step-loaded`); a session's step none. A
refusal says where in the form it is (`Refused`, `@I S E` in the answer
to the FX-26 expander), said at the part whose written text holds it
(`written_part`, `syn-at`): a load's, an operand's. No `.fasl` holds phase
1's forms (a file's macros are made again from its source), so none
changed. Found on the way: making the transformers' session told the
pieces written in FX-26 its own directory, none, so the first `%forms`
lost the program's (`with_session_refused` keeps it). The `syn-text`
family moved to `macros-written.fx`, `macros-procedural.fx` at its 1000
lines. Tests `procedural/for-syntax-load.fx` (a load from `../`, and its
file's own load from its directory) and `for-syntax-load-missing.fx`; the
procedural programs run from their directory now, as `fixpt eval` runs
one. Heist's repro gives 3, run from anywhere.

**24, done (2026-11-20).** `fixpt check` of a file headed
`module-parameters` checks it as `load-module` reads it (it was "not an
expression in the FX-26 kernel"), as `--module` does any file; what is
said is the type its load has, after `; FILE, checked as a module file`.
A file of definitions alone refused as a program says `fixpt check
--module FILE` (`definitions_alone`). No header of intent (the user's, not
yet). Entries 18 and 19's files now give their own refusals. Tests
`fixpt-cli/tests/check_module.rs`.

**1 and 2, done (2026-11-20; the user's: one `bind` of explicit levels,
the old form warned of, then refused).** A part's scope levels are one
fact, `(bind L … in name)`, outermost first, each a label, `(x ...)`, or a
list of them, one rib (`contract.rs`'s `level`, `macros-facts.fx`'s
`level`); several, one import of a ribcage, innermost first, as inference
gives (`cage_of`, `cage-of`), so the printers show inferred nested levels
in facts (`levels`, both), `infer-shown-herman.fx`'s two rings among them
(now `infer-shown-levels.fx`; Herman's form kept for an import into a
list's tail). The order was the one of separate facts, innermost first,
written nowhere; it says which binder a name a use gives twice means.
Two `bind`s into one part are read as before and warned of once, with the
fact that says it (`contract::notes_taken`, `say_signature_notes`). Heist
has five (kit's `loop` and one more, `editor/buffer.fx` two,
`editor/frame.fx`); **left:** refuse them once Heist has moved. `(bind g
... in b)` is refused for good (the user's): `(g ...)` is every
repetition's together, and each inside the one before is a
`letrec-shape`'s `export*`, as `my-let*`; a signature a template writes
gets its levels from the template's own ellipsis. The refusal "placed in the scope of
other bindings than its signature says it is" now says both scopes,
outermost first, by the pattern's binders (**done 2026-11-20**,
`scope_said`, `scope-said`): "`body` is placed in the scope of `go`, and
inside that of `(x ...)`, but its signature says it is in the scope of
`(x ...)`, and inside that of `go`"; a rib's binders by name, `a` and `b`;
a binder gathered by lists, `(x ...)`; a description's, so said; none,
"no scope of the pattern's binders". Tests `macros/bind-*.fx`, `infer-shown-levels.fx`,
`fixpt-cli/tests/signature_levels.rs`.

**20, done (2026-11-20).** `restrict` keeps a type spelt as `import`
spells one, `(type t)`, as well as by its plain name, both checkers
(`restricted`, `k-kept-names`), refusing `(type x)` of no type; anything
else is "`restrict` keeps names: `x`, or a type's `(type t)`". Tests
`modules/restrict-type-*.fx`. And entry 24's `--module` hint is said only
where the refusal is of a global read, not of any definitions-only file.
**19, asked (2026-11-20):** a string among `module-parameters` binders is
read by some ten places, both front ends (`module_parameters_of` twice,
`module_parameters`, `parameters_sig`, `macros-shaper.fx`'s
`module-from`, `macros-nodes.fx`'s binding structure, `macros-imports.fx`,
`macros-shapes.fx`, `macros-align.fx`, `parser.fx`).
**19, done (2026-11-20):** the strings are dropped once, as a file is read,
both front ends (`heap_syn.rs`'s `unnoted` in `read_at` and
`read_syn_first`, `eager-reader.fx`'s `parameters-unnoted` in
`read-text-at`), so none of those ten meets one; the text keeps them, for
any other reader (the user's: a datum preserved by reading and writing,
which a transpiler such as Kayak may make comments of; FX-26 has no `read`
of a program's text, so the d7dc11c8 message's "the datum `read` makes"
is the Rust datum reader's, or Kayak's) Test
`modules/module-parameters-noted.fx`. Heist's repro now stops at its own
`first-name`, given by both parameters.

**5, done (2026-11-20).** `(tagcase e (t x body) (else y 0))` of a `label`
`t` was "could be of more than one of this part's shapes": a template's
pattern variable fits any shape, so `t` fit `(else y body)` too, and a
use's label might be `else` indeed (any symbol). Now a use's label is no
reserved word, as a binder (`` `else` is a reserved word, not a tag or
label ``), and a template's `label` never fits a reserved word a signature
writes (`fits_shaped`, `fits-within?`, `pvar-shape`'s 3), both expanders.
Not a `bvar`'s: a use's binder may be any name the checkers let it bind.
Tests `macros/tagcase-label-tag.fx` (Heist's `want`, 3),
`tagcase-label-else.fx`. s7st's `want` may be `syntax-rules` now. Asked, a label never a
trailmark, by binding; the user's (2026-11-20): new reserved words may
break downstream code, as with any language. For trailmarks' step 2 (the
kernel's `else` by binding), the modular way: a use's label put into a
template as its keyword (`go` as `#:go`), which is never a reserved word
nor a trailmark, so no use refused and no name rule needed (to check: no
signature places a `label` where a keyword would show, in a datum).

**17, done (2026-11-20).** `(let ((th (get (extract h th)))) (with th …))`,
the field a `(ref sig @heap)`, was "the names `th` gives are not known
before it is checked": the expander's shapes were modules' and functions'
alone. Now a cell's and a product's too (`Shape::Cell`, `Shape::Product`;
`sh-cell`, `sh-product`): from `(ref T r)`, `(productof (f T) …)` and the
checkers' types of them (`type_shape`, `k-type-shape`), and `(new e)`,
`(product (f e) …)`, to `(get c)` and `(extract p f)`, a label a name or a
keyword; `new` and `get` only where they are the primitives, free and no
definition's (`primitive`, `primitive?`). Sound as any shape is: the
checker holds the module's type to it (`shape_held`). Test
`modules/module-from-field.fx`.

**22, done (2026-11-20).** `(hide (include (load-module "sat.fx")))`, a
two-line client, compiled to 909,039 bytes, 65,109 with an `import` of one
name: a `.fasl`'s image linked a load's cell and its value, and copied the
rest it reached, so each of `sat.fx`'s procedures the client's module kept
was copied with all its code reaches (185 of them; 14 for the `import`).
Now a load's value's parts are linked too (`fasl::dep_parts`,
`Link::DepPart`, `part_at`): its module's fields, and nested modules', by
route. 11,366 and 8,038 bytes; the procedures are the load's own. Test
`fixpt-cli/tests/fasl.rs`'s `a_clients_fasl_links_what_it_includes`.

**18, left (2026-11-20; the user's).** A parameter's type naming an earlier
included parameter's type plainly, `names` for `(select m-base names)`:
`select` says it already, and nothing is blocked (Heist's parameters are
`load-moduleof`s). Weighed: a type-level `(with m T)`, or `module-parameters`
read as `let*`, each parameter's type seeing the plain names of the
included ones before it, as the file's items do.

**11, to decide (2026-11-20).** The chains (`frame.fx`'s seven
parameters, each restating those before it) are FX-91's way of sharing:
its `moduleof` (§2.2.6, now in `~/Dev/LangPlay/papers/`) scopes no `val`
name over another's type, so a bundle of modules cannot say its `buffer`
is over its own `base`. Proposed, the user's direction: a `moduleof`
whose members' types name earlier members, as SML's signatures do;
written up in `docs/research/dependent-moduleof.md`, its questions
answered and set against flatten-and-accumulate, which works today but
merges namespaces. **Step 1 built (2026-11-20):** a written dependent
`moduleof`, a module given at one, its members by path, a procedure's or a
file's parameter of one, both checkers (`Ty::MemberSel`, `ty-member`); the
complete type walker `check-read-helpers.fx` had moved to `check-subst.fx`
(`k-type-kids`), which finds the members. **Step 2 built (2026-11-21):** a
member left out by inclusion gives a kept one's types of it by name, which
the type wanted may say abstractly (`left_members_types`,
`k-reshaped-type`); `restrict` keeps such a member unnamed, `%hidden:x`, a
client's value `x` fitting it but no client naming it (`vals_kept`,
`k-vals-kept`; `val_fits_name`, `k-val-fits-name?`). A client may still
write a hidden type's own name, `(select c %hidden:ticket)`, abstract as it
is (found 2026-11-21; a `with` of a hidden value the expander's shapes
refuse already). **Step 3 built (2026-11-21):** an item's type naming an
earlier item's own types, `base..t`, names them as that member's, so a
file's own module has the dependent type (`items_own_types`, `members_named`,
`k-items-own-types`, `k-members-named`). **Step 4 (2026-11-21):** an
`include` of a path worked already, `(include (with env base))` aliasing
by the path; `env::base` did not in a module file without macros of its
own, which skipped expansion, so no path there was written as its `with`s
(any `a::b` in such a file, §296's gap): now one writing a path is
expanded (`file_own_expanded_syn`, `paths-in?`). The expanders'
comparison (`tests/scopes.rs`, FX-26's `program-shaped`) shapes a module
file from its forms as read, not so expanded, so a file's `(include
env::base)` has no shape there though both checkers read it alike: the
test file writes `(include (with env base))`. **Step 5 (2026-11-21):**
Heist's editor over an `env.fx` of `base` … `view`, on a copy: its
parameter lists from 132 parameters, 758 module names and 12,831
characters to 72, 242 and 7,210, `frame.fx` so checking
(`dependent-moduleof.md`, §7). `calls.fx`, `files.fx`, `process.fx` and
`scheme.fx` import `m-buffer`'s macros as a parameter's instance, which
`import-with-syntax` took no path to, `env::m-buffer`. **Built
(2026-11-21):** `import-with-syntax` of a path, in a module file from a
module parameter (in a `hide`) and at the top level, the file found
through the files' `define`s as written (`path_file`, `path-file`), the
instance written as its `with`s, its first name kept from capture
(`module_named`; `module-named`); `((load-module "path") arg …)` read as an
instance, as `((proj …))` was; a file's frame holding what a hidden
`include` of a parameter or a path from one brings; the driver handing
the forms of the files below a file that imports macros (`syn.rs`'s
`wanted`). The whole editor so written checks, both checkers agreeing.
Tests `import-with-syntax/path/`. **A second bundle (2026-11-22,
`dependent-moduleof.md` §8):** `env2.fx` over `env`, `frame.fx` …
`help.fx`, the editor's parameter lists 53, 129 and 6,066; and what that
found with an abstract type: a file over a bundle could give out no value
of a member's type. Built: `(select (with $k m …) t)` (`Ty::ParamSel`'s
path, `ty-param`'s), a parameter's paths' abstract types in the
procedure's type, filled at a call by the path from the argument; a
module item of a path keeping its types. Both checkers; the cell
verifier's known gaps gain those programs' words (§291's path types).

## 305. A top-level definition's made-up region is exported unlike by the two checkers (2026-11-20; done 2026-11-23)

`(define h2 (product (#:th (new m))))`, no type written, has its cell in a
region the checker makes up, `@r.1`. The FX-26 checker keeps it as its own
kind (`r-fresh`, `check-env.fx`) and exports it `(rfresh 1 @r.1)`; the
Rust checker has it as a constant named `r.1` and exports `(rconst @r.1)`,
and its reps (`reps.rs`) read no `rfresh`. Found by `tests/reps.rs`'s
`both_checkers_export_each_type_as_one_rep` on entry 17's test (which now
makes it in a `let`); no other of the 1,068 types it compares has one. To
decide: which is right, a fresh region as a constant or as a kind of its own
on import (FX-26's effects order and compare the two apart), and make both
checkers export it alike.

Done (2026-11-23), decided with the user: a constant, `(rconst …)`, as
the Rust checker had it (the user's: a region's role is to keep threads
from interfering, not to abstract). `modules/module-from-field.fx`'s `h2`
top-level again.

Then, probed with two files (the user's, "for science"): a made-up
region reaches a module file's type (`(define g (lambda () (product (#:c
(new 5)))))`, `(subr (alloc @r.2) …)`), and its name was a session's
count, uninterned in a check from source, interned read from a `.fasl`.
So `user.fx` read from its `.fasl`, `dep.fx` from source, `peek`'s effect
named one interned `@r.2` and `g`'s the uninterned: one region two,
which `regions_distinct` takes not to overlap (two constants), each atom
of the program's effect said twice, no `.fasl` stale (the two print
alike) and `FIXPT_FASL_VERIFY` none the wiser. Now a made-up region is
named by the top-level definition it is made in, counted from one in each
(`@r.h2.1`, a module file's `@r.%shared:dep.fx.2`), interned, both
checkers (`fresh_region_named`, `fresh_scope`, set by `top_here`;
`k-fresh-region`, `k-fresh-begin!`, by `k-top-lines`): one name from
source or a `.fasl`, whatever was checked before. Two definitions of one
name share theirs, which is only less precise. The FX-26 checker's
`r-fresh` kind is gone, and with it two places it took a made-up region
where the Rust checker does not: as a `reify-region`'s "fresh" evidence
and as a variable given evidence. Test
`a_region_made_up_is_one_from_source_or_a_fasl` (`fixpt-cli/tests/fasl.rs`).

## 306. Frozen strings in UTF-8 (kayak's request, 2026-11-22; deferred: for later)

kayak's `docs/requests/fixpt-utf8-strings.md` (drafted 2026-11-22, not
yet committed in kayak's tree when noted; kayak's `TODO.md` §54, step 2)
asks that a frozen string, `string`, hold UTF-8 in the heap in place of
UTF-32, still indexed by character, so that `utf8->string` and
`string->utf8` are copies of bytes and a runtime can lend a string's text
as a `&str`. Its proposal: the one field the length in characters (ASCII
exactly when it equals the length in bytes); a non-ASCII string past a
threshold (64 characters) carrying the byte offset of every 64th
character, made with the string and never written, so `string-ref` stays
O(1) and the character loop O(n) (`heap.rs`'s quadratic concern); a
mutable `(stringof r)` kept UTF-32 under a kind of its own, frozen either
by re-encoding in `letfreeze` (a copy, which `run/stringof.fx` says is
not made) or by a frozen string being of either layout, told apart by
kind (kayak leans to the second). What it touches here: `fixpt-heap`'s
`make_string`, `string_with` and readers, the native layouts
(`native-direct-x64-layout.fx`, `native-direct-arm64-layout.fx`),
`eval-prims.fx`'s string primitives, the printer and the reader;
`object-model.md`'s table and `PLAN.md`'s decision 5, "Strings stay
UTF-32", which this would reverse. kayak-rt has run UTF-8 strings since
its C482 (with a per-thread cursor in place of breadcrumbs). Its
questions: breadcrumbs in the suffix or a second field, the stride and
threshold; (a) or (b) for freezing; which layout keeps kind 1. To decide
when taken up, with the user: a change of the language's settled layout.

Decided with the user (2026-11-22), as the answer to take to kayak:
neither (a) nor (b). `string` and `(stringof r)` stay UTF-32 (in the
strict sense: a `char` is a Unicode scalar value, a Rust `char`), and
everything said of them now stays true: `string` is `(stringof const)`,
`letfreeze` of one copies nothing, `string-set!` is O(1). UTF-8 text is
a type of its own, `utf8`: frozen only, its one field the length in
characters (set by the validating pass that makes it; ASCII exactly when
it equals the header's length in bytes), its suffix the text, lendable as
a `&str`. A layout is so known from the type, never by a kind tested at
run time (against (b)), and no `letfreeze` walks its value to re-encode
the strings in it (against (a), whose copy would be of every string the
frozen value holds, found by its type).
- `string` to `utf8` and back are explicit conversions, a copy each.
- `utf8->string` and `string->utf8` change meaning to those
  conversions; `utf8->bytes` and `bytes->utf8` (validating) take over
  the bytevector ones they were.
- No breadcrumbs (the user's, 2026-11-22): a `utf8` is indexed by byte
  offset, as Rust's and Go's strings are (Swift's `String.Index` is one
  underneath), not by character, so kayak's reason for them, an O(1)
  `string-ref` by character, does not arise. `utf8-ref s k` reads the
  character starting at byte `k`, checked in O(1): `k` in bounds and the
  byte there no continuation byte (`10xxxxxx`), which, the text valid,
  makes it a character's start; `utf8-next s k` gives the next one's
  offset, so a loop over the text is O(n); `utf8-substring` checks both
  ends so. The `i`th character, if wanted, is a procedure saying its O(n)
  by its name. Should breadcrumbs ever be wanted, they are fixnum fields
  after the length (the user's: in the bloblet's fields): their count
  from the header's *F*, skipped by the collector as any fixnum, written
  once as the `utf8` is made (no barrier, no race), the suffix left pure
  text; 8 bytes per 64 characters where kayak's suffix had 4.
- Reading a `utf8` has operations of its own, not the `string` ones made
  generic over both: code that only reads text takes `utf8`, code that
  builds by writing takes `(stringof r)`, and the conversion between is
  where they meet, its cost in the program text.
- Opt-in: literals, the reader, symbols' names and ports stay `string`;
  kayak's gains (memory, lending a `&str` without a copy) come where a
  program uses `utf8`. A `utf8` literal, and readers giving one, are
  for later, with kayak.
- Later: a validating freeze, bytes built at a region and frozen into a
  `utf8` with nothing copied, sound as `letfreeze` is (the value is the
  only way into the region's data when the body ends), the check able to
  fail.
Open: `utf8`'s kind; the operations' names.

Taken up 2026-11-23, settled with the user:
- **Kind 49**, a bloblet proper after `keyword`: one field, the length in
  characters (a fixnum); the suffix the text, its exact length the
  header's *B*; fields and suffix frozen. The collector, images and
  `.fasl`s read only *F* and *B*, so need nothing of it.
- **Operations**: `utf8?`; `utf8-length` (characters, O(1));
  `utf8-byte-length`; `(utf8-ref s k)`, the character starting at byte
  `k`, an error if `k` is out of range or inside a character;
  `(utf8-next s k)`, the offset after it; `(utf8-substring s a b)`, both
  ends checked; `utf8=?`; `(string->utf8 s)` and `(utf8->string u)`, the
  conversions; `(bytes->utf8 bv)`, validating, `(sumof (text utf8) (bad
  int))` (`bad` the offset valid up to); `(utf8->bytes u)`. Printed
  `#utf8"…"`, no reader for it yet.
- **Renamed now**, as decided: `string->utf8` and `utf8->string` are the
  conversions at once; Heist (about 20 files) and kayak's tests move to
  `utf8->bytes` and `bytes->utf8` on their side.
- Native code calls each through the generic primitive call; fast paths
  later.

Done (2026-11-23): the heap's kind and its readers (`heap/utf8.rs`), the
runtime's primitives (`%fx26-utf8?` and kin, appended; the two
conversions' primitives in place, their meaning changed), the printer and
`equal?`, a base type and a shape of their own in both checkers (last, so
no type or shape before them moved; `typecase`'s `utf8`), the standard
environment and the lowering, the evaluator written in FX-26 (`utf8` a
`val` of its own), `docs/fx26.md`, "UTF-8 text". Fixed on the way: the
FX-26 checker named shapes 13 to 16 "product" (`k-shape-name`). Tests:
`fixpt-heap/tests/utf8.rs`, `run/utf8.fx` on every machine
(`fixpt-cli/tests/stringof.rs`), the programs of the old meanings moved.
For Heist and kayak, the rename, mechanical: a string's bytes,
`(string->utf8 s)` before, are `(utf8->bytes (string->utf8 s))`; bytes as
text, `(utf8->string bv)` before, giving `(sum text s)`, are `(bytes->utf8
bv)`, giving `(sum text u)`, `u` a `utf8` (`(utf8->string u)` the
`string`). Left: more operations as wanted (`utf8<?`, `utf8-append`, a
search, a hash).

Done (2026-11-24, the user's word: `#utf8"…"`, and views into statics
perhaps later): literals. Both readers read `#utf8"…"` (FX-26's profile, a
string's escapes; `Datum::Utf8`, `eager-reader.fx`'s `read-bytes`), a
`datum` of its own, `utf8` appended to the union (`check::DATUM`). Both
parsers make it a quote's constant of type `utf8` (`Exp::Quote`,
`e-quote`), so no compiler needed a new expression: made once, interned by
its bytes (`Heap::intern_datum`), a whole `utf8`, marked ASCII as made; in
a `.fasl` and an image the frozen object it is. Whether two literals of
one text are one object unspecified, so a literal may later be a view of
text the binary holds (§242) without a program's types or answers
changing. Tests: `run/utf8-literals.fx` on every machine, the readers'
(`fixpt-read`'s, `eager.rs`'s), a `.fasl`'s (`fasl.rs`).

Done (2026-11-24, the user's word: "a byte string analogous to `b"abc"` in
Rust"): `#u8"…"`, a bytevector written as text (SRFI 207's spelling), in
FX-26's profile: each character ASCII, its byte; a string's escapes;
`\xHH;` any byte (`read_quoted` in the Rust reader, `read-string`'s
`bytes` in `eager-reader.fx`, their errors alike). With it a bytevector
constant, `#u8(…)` too, quoted or not, which both parsers refused: a
quote's constant of type `bytevector`, interned by its bytes
(`Heap::intern_datum`), the lowering's `Sx::Bytes` (tag 12), the
evaluator written in FX-26 copying it to its own and interning that by
its bytes, so one object each time as elsewhere. Written back as
`#u8(…)`: a bytevector keeps nothing of how it was spelled (the user's
choice; printing `#u8"…"` would be a choice of its own, every bytevector
having such a spelling). Tests: `run/byte-strings.fx` on every machine,
the readers', a `.fasl`'s.

Done (2026-11-24, the user's word): native fast paths. `utf8-length` (its
field), `utf8-byte-length` (its header's B), and `utf8-ref` and
`utf8-next` of a character of one byte (ASCII), an offset a fixnum in
range; a character of more, a continuation byte, an offset not one, the
primitive's, which refuses as before. In every native compiler, both
languages, both targets: the native convention's (`direct.rs`'s and
`direct/x64.rs`'s `pure_fast`, `native-direct-*`'s), register code's,
`prim` (compiled cellular words) and the `prim1` and `prim2` of a
primitive that never collects, one helper for both (`utf8_fast`,
`ar-utf8-fast`, `rg-utf8-fast`). A walk of 200 000 ASCII characters,
fifty times: 0.07 s natively, 0.14 s in register code, 0.40 s in compiled
cellular words, against 1.6 to 2.5 s for as many bytes of `é`. Tests:
`native_direct_arm64_prims.rs`'s names, `utf8_offsets_refused_on_every_machine`
(`stringof.rs`). Left: a character of two to four bytes in line too (the
primitive's call, some 200 ns, is most of such a walk); `string-length`
and `string-ref` are no more in line in register code's `prim1` and
`prim2` than `utf8`'s were.

## 307. The cell verifier's rule for a path's types (the user's, 2026-11-22; beside §291)

`fixpt verify` takes a value a path to a module reaches at the module's
own abstract types, where the checkers take it at the path's (`mid.a..t`),
so it refuses those words (`typed_cells.rs`'s `KNOWN_GAPS`). The plan,
with the user: the certificate says, of each path type, the root (a global
cell, or a word's parameter) and the members from it; the verifier gives
a value read by that very path, as its terms show, those types, and so
checks the claim rather than trusting it. A global so named must not be
assigned for this to hold, nor for the checkers: found first, a module of
abstract types defined again at a type written alike was assigned, so a
use kept from before gave the new module's procedures the old one's
values (a crash, both checkers agreeing). Now such a global is never
assigned, a new global made and its users checked again (`docs/fx26.md`,
"Redefinition"; `programs/redefine/module-abstract*.fx`).

Done 2026-11-22 (`docs/research/typed-cellular-code.md`, §10, "A path's
types"): roots, reads, writes and dependent module types, each checked;
the known gaps lose 17 words. Left:
- ~~A module taken as a dependent module type and given where a member is
  left out~~ (done 2026-11-23), `(the shown (the env-t …))`: the type made
  packs that member's abstract type, which the checker names through
  `env-t`'s own binder (`left_members_types`), and no value the verifier
  has carries it (`dependent-moduleof-drop.fx`, `-restrict.fx`
  `program`). Now the verifier finds the witness itself: where a module
  made, or a value given a module type, is not within it as it is, each
  abstract type of the type no witness is given of (nor a name of the
  value's own type) is given what the value's type has at its places
  (`Checker::witnesses_matched`; `Verifier::packs_matched`,
  `packed_at_witnesses`), members matched by name as `module_sub` matches
  them, and the values then checked at the fields so: an existential's
  value is one at any witness its value is of the body at, so nothing
  found is trusted. And a global's path types are found at the member
  `restrict` keeps unnamed (`%hidden:base` for `base`, `witnessed`).
- ~~A module of abstract types defined twice~~ (done, §308, step 3): each global's cell is
  certified at the name's last type (`Compiler::push_global`'s
  `global_type`), so neither is a root (`redefine/module-abstract-path.fx`);
  as for `knot-spin.fx`'s redefinitions, the certificate wants each
  cell's own type.
- ~~The other side~~ (done 2026-11-22): an abstract type of a module
  read where no path names it was the variable of the type the module was
  made at (`make`'s `t`), which two such modules share, so a compiler that
  read one for the other there was not caught. Now each such read is
  opened fresh, one variable for its term where the term is one value
  wherever read, unless the value is certified to be the module the
  variable names: a global's cell alone binding it, written once; a
  parameter or free value alone binding it; a module opened as a `let`
  opens one; a module made here (`Verifier::unpack`, `owns`;
  `docs/research/typed-cellular-code.md`, §10). Test
  `a_module_read_for_another_of_its_type_is_refused`, on
  `modules/include-two-of-one-type.fx`: each of the four reads made the
  other module's, verified before, refused now. New known gaps:
  `redefine/module-abstract.fx`'s words, whose two globals the
  certificate gives one type (as `module-abstract-path.fx`'s), and that
  program's `make2`, a module made of two items of one type, refused
  before as well (each item's type its own, `p..t`, the made module's
  layout the maker's).

## 308. ~~Two modules of one type, included as members, taken for one~~ (found 2026-11-22, by §307; done the same day)

Both checkers accept
```
(define m (module (include (module (define m1 (make #t)) (define m2 (make #f))))
                  (define x ((with m1 value) (with m2 zero)))))
```
where `make` gives a `sig`, `(moduleof (abs t type) (val zero t) (val value
(subr pure (t) int)))`, one of `int`'s and the other of `string`'s: run, it
is "expected an exact integer" (`m1`'s `value` given `m2`'s string). An
`include`'s hidden binding keeps the names its module has (§69), and its
members `m1` and `m2`, each a `sig`, bind one `t`. The cell verifier now
refuses such a program (§307).

Not the `include`'s alone: any `with`'s body. `(define both (module (define
m1 (make #t)) (define m2 (make #f))))`, `(with both ((with m1 value) (with
m2 zero)))` is accepted by both, the same failure run; where
`((with (with both m1) value) (with (with both m2) zero))`, and a `let` of
each, are refused, `both.m2..t` not `both.m1..t`. A `with` binds its
module's values in its body at their types as the module's type has them
(`in_scope(&vals)`), and a module value's type binds its abstract types,
which two of one type share; a path, `(with both m1)`, is at the path's
(`component`). To decide, with the user, then both checkers: each module
value with abstract types a `with` binds taken as `(with m x)` would be, a
path from `m`'s binding where it has one, else opened fresh as a `let`'s
is (`include` is a `with` of its hidden binding).

Done so (decided with the user, from the literature: F-ing modules' unpack, each a
fresh variable, and Harper and Lillibridge's strengthening, `S/p`, for a
path): `with` binds each member module that has abstract types at what
`(with m x)` gives it, the path's types from `m`'s binding if it has one
(`component`, `k-component`), else opened there as a `let`'s is
(`name_nat`, `k-name-nat`), and forgets what it opened as a `let` does
(`forget_nats`); the Rust checker's `with_as`, the FX-26 checker's
`k-with-knot` (`check-binders.fx`). New test programs
`modules/with-two-of-one-type.fx`, `-each.fx`,
`include-two-of-one-type-mixed.fx`, `include-two-made-mixed.fx`;
`path-not-binding.fx` refused now where the two paths' types meet,
`outer.m.a..t` not `mid0.a..t`, rather than where `(with m a)`'s leaves.
Next (the user's): every type path the checkers form held to the stable
path rule (DOT's; 1ML's valuable paths), and the verifier's rule (§307)
as explicit unpack points in the certificate, TAL's, not inferred.

With it, the cell verifier: a `with`'s member opened so is said in the
certificate as a `let`'s is (`Facts::with_opened`, an `Item::Open` at its
slot); and a module made of two members of one module type, each binding
that type's own variable, is no longer taken as one member's types tying
the other's (`members_given`, `ties_members`: `mentions_free_var`, not
`mentions_var`, which a binder's own variable fooled, the two members'
variables crossed). `make2` (§307's known gap) verifies now.

The stable path rule, audited (2026-11-22, the user's step 2): every
type path both checkers form is a variable, then selections of a
module's members. A variable is one value for as long as its binding:
FX-26 has no assignment to one, and a global whose module has abstract
types, defined again, is a new global, what used it run again
(`fits_old`); a module's members never change. Paths are formed only
from a binding's anchor while that binding is in scope (`path_base`:
its slot, its anchor among the skolems), so a `let` of anything not a
path (an `if`, a call, a field of data) opens its abstract types fresh
(`name_nat`), and `with` takes only a variable or a path. A procedure's
types that depend on a parameter's paths are given an argument's only
where the argument is a variable (`dependent_args`: 1ML's valuable
paths). No path's type leaves its base's scope (`forget_nats`,
`anchored`). The hidden `%include` and `%extend-0` bindings keep their
module's own names (§69), unopened; no program can name them, and their
members are opened by the `with`s that read them (above). Probed, both
checkers agreeing; kept as tests: `modules/stable-path-alias.fx`,
`-alias-other.fx`, `-param.fx`, `-result.fx`, `-result-unnamed.fx`,
`redefine/stable-path.fx` (whose `program` the cell verifier does not
verify yet, a module defined again, as `module-abstract.fx`'s: a known
gap). No hole found.

Step 3, the cell verifier's rule as unpack points (2026-11-22, the
user's go-ahead): each place a value is taken for the module its type's
variables name is a point the certificate says and the verifier checks
(`docs/research/typed-cellular-code.md`, §10, "Unpack points"): a
binding opened (`Cert::opens`), a parameter opened (`Cert::inside`), a
dependent parameter (its callers giving its types as their argument has
them), a free value claimed only where another type of the signature
names its variable and shown so where the closure is made
(`free_claims`, `shown_free`), a global's one write, its cell at its own
binding's type (`Facts::defined`). New test program
`modules/closure-two-of-one-type.fx` and test
`a_closure_over_another_module_of_its_type_is_refused`: a closure made
over `q` for `p`, verified before, refused now. Known gaps closed: the
redefinition ones, ten words.

## 309. ~~`define*` of no type, taken for `define`~~ (found 2026-11-23, writing `run/prompt-delimits.fx`; done the same day)

`(define* name e)`, no type written, is no form of the language
(`docs/fx26.md`: `(define* name type lambda)`; the expanders' kernel
table, `macros-kernel.fx`, its one shape), but both checkers took it for
`(define name e)`, even `(define* g (+ 1 2))`; and the expanders, by the
table, read `e` as a type, so a macro's use in it was refused as "`m`
makes an expression, not a description". Decided with the user: refused.
Both checkers now say "`(define* name type lambda)`: `define*` finds what
a procedure reads, for a type written; with none written, `define` finds
the whole type" (`Checker::define`, `parse-define`); the table gives
`define*` `define`'s shape of no type too, so that a macro's use in `e`
is expanded and the refusal is that one. Nothing in fixpt, Heist or
kayak wrote it. Test program `arrows/define-star-untyped.fx`
(`an_arrow_star_finds_its_effect`).

## 310. Views into text and bytes: `bytes`, `str`, `utf8` (the user's, 2026-11-24; designing)

A piece of a string, a bytevector or a `utf8` is a copy today
(`substring`, `bytevector-copy`, `utf8-substring`); the nearest thing to
a view, a suffix ref (`blobref`), has no length. The design so far, with
the user:

- **Views are the supertypes, whole buffers the subtypes**, as `i8 <:
  int`: a whole buffer is a view of itself, nothing converted. Code typed
  at the whole type keeps today's fast paths (no check); code typed at a
  view pays one test of which it is (the header's kind) per operation.
  Not a uniform type behind which every buffer may be a view (every hot
  path would pay), nor overloading (FX-26 has none; the user chose named
  operations over overloading `+`, 2026-09-29).
- **The rule for an API is variance**: parameters wide (an operation that
  only reads takes the view: search, compare, parse, hash, print),
  results narrow (a maker returns the whole buffer), the whole type only
  where it is needed (writing, a buffer given to a syscall).
- **Names** (the user's): `bytes` and `str` the views, `bytevector` and
  `string` the whole buffers; a view of a mutable buffer has its region,
  as `string` is `(stringof const)`:
  ```
  (bytevectorof r) <: (bytesof r)     bytevector = (bytevectorof const) <: bytes = (bytesof const)
  (stringof r)     <: (strof r)       string     = (stringof const)     <: str   = (strof const)
  ```
  Regions keep a view honest: a view of `(bytevectorof r)` reads `(read
  r)` and dies with `r`; one of frozen data is frozen, `letfreeze` as
  ever.
- **`utf8` is one type, its own view** (the user's, 2026-11-24): frozen
  only, so a whole `utf8` is a view whose owner is itself. **Its count of
  characters goes** (as Rust's and Go's strings have none): only a view's
  ends say what it is, so `utf8-byte-length` is O(1) and a count of
  characters a walk.
- **Slicing is new operations; the copies stay copies** (the user's,
  2026-11-24): `str-slice`, `bytes-slice` and `utf8-slice` give views
  (a view's start and end, a slice of a view a view of the first owner,
  no chain); `substring`, `bytevector-copy` and `utf8-substring` copy as
  now, giving whole buffers, so no program's types change, and they are
  the plainly named way out of a view keeping its owner alive (open
  item 2).
- **Views only read, for now** (the user's, 2026-11-24): `(strof r)` and
  `(bytesof r)` are read through, `(read r)`, and see the buffer's own
  writes; writing takes the whole buffer. A writable view (a read into
  part of a buffer, no copy) can come later as a type between the two,
  `(bytevectorof r) <: (mbytesof r) <: (bytesof r)`, breaking nothing.
- **An all-ASCII `utf8` is marked so** (the user's, 2026-11-24): noted
  where it is made, in the pass that validates it, and true for ever,
  since it is frozen; it changes no answer, only speed (Swift's strings
  have such a flag, Python's compact ASCII strings, PEP 393). Used only
  where it changes complexity: `utf8-length` O(1) again for ASCII text
  (its byte length), and any operation by character index, if one comes.
  Not a second set of fast paths: `utf8-ref` and `utf8-next` in line
  already take an ASCII byte for one compare. A view of a marked owner is
  marked, nothing scanned; a view of an unmarked one is not, even if its
  piece is ASCII. Where the mark is kept (a kind of its own, which
  `utf8?`, `typecase`, the printer and `equal?` take too, as
  `procedure?` takes six; or a field) is decided with the view's
  representation, open item 1.
- **First, apart from views**: plain `bytevector`, the reader's opaque
  one (`datum`'s), becomes `(bytevectorof const)`, as `string` became
  `(stringof const)` (2026-10-28): the same heap object already, never
  written.

**A `utf8` of a frozen bytevector's bytes, viewing them** (the user's,
2026-11-24): validated once, nothing copied, sound since the bytes are
frozen. Only of `bytes`, `(bytesof const)`: one frozen into a place
`(const p)` dies with `p`, and a `utf8` has no region to say so.

**`utf8` has no region, for now** (the user's, 2026-11-24): made whole
and frozen into the heap, it is what `(stringof const)` is, so a region
would only ever be `const`. What having none costs: a `utf8` cannot die
with a region or a place, only by the collector; `bytes-as-utf8` is of
bytes frozen into the heap only; a `utf8-slice`'s owner is never in a
place. When kayak or Heist want text that dies with a place, the way is
`string`'s (2026-10-28), breaking nothing: `(utf8of q)`, `utf8` short for
`(utf8of const)`, reading pure at `const` and `(read (const p))` at a
place; covariant in the order of lifetimes, as frozen data is, since
nothing writes one.

Settled along the way: a slice is always a view, whatever its length
(no short piece copied instead: a rule that it was would complicate
reasoning more than it would save, the user's); the copies stay the way out of a view keeping its
owner alive; `utf8-length` stays, an O(n) walk, `docs/fx26.md` says so,
its fast path in line going with the field; `str` stays the name though
Rust's is UTF-8, `docs/fx26.md` says so where it introduces it.

### The proposal (2026-11-24; to review)

**Representation.** A view is either the whole buffer, as it is now, or a
*slice*: a frozen bloblet of a kind of its own, fields its owner (a whole
buffer, never a slice: a slice of a slice takes its owner) and its start
and end, fixnums, as offsets into the owner's *suffix* in bytes. So a
reader of a slice reads `owner's suffix + offset` whatever the owner's
kind: a `bytevector`'s bytes after its length word, a `string`'s
characters likewise, a `utf8`'s from the suffix's first byte. Kinds,
appended (none before them moves): `str-slice`, `bytes-slice`,
`utf8-slice`, and `utf8-ascii`, a whole `utf8` all ASCII. A `utf8-slice`
has a fourth field, whether it is ASCII: its owner's mark (a `utf8-ascii`,
or a bytevector found so by `bytes->utf8`'s validation), never found by
scanning the piece. The whole `utf8` loses its field, its character
count: a header and its bytes.

**Types and subtyping.**
```
(bytevectorof r) <: (bytesof r)     bytes = (bytesof const)
(stringof r)     <: (strof r)       str   = (strof const)
utf8                                one type, its own view
```
New generative types `bytesof` and `strof`, each of a region, read only:
reading one is `(read r)`, so pure at `const`. The rule, in both checkers
(`Checker::sub`, the FX-26 checker's): `(bytevectorof r) <: (bytesof
r')` and `(stringof r) <: (strof r')` where `r = r'`, the region
invariant as a buffer's is. (A view only reads, so it could be covariant
in its region as frozen data is; not now: a rule to add when wanted, not
one to take back.) Shapes: `bytes?` and `str?`, true of a whole buffer
too; `typecase` has them, a whole buffer's arm before a view's catching
the whole ones. `bytevector` becomes `(bytevectorof const)` first, as
`string` is `(stringof const)` (the reader's bytevectors, the same
objects, never written).

**Operations.** Each family the reading ones, by its own name, so that
each name means one representation's cost:

| `str` | `bytes` | `utf8` |
| --- | --- | --- |
| `str-length`, `str-ref` | `bytes-length`, `bytes-u8-ref` | as now: `utf8-length` (O(n); O(1) when ASCII), `utf8-byte-length`, `utf8-ref`, `utf8-next` |
| `str-slice` | `bytes-slice` | `utf8-slice`; `bytes-as-utf8`, of `bytes`, viewing |
| `str=?`, `str<?` | `bytes=?` | `utf8=?` |
| `str->string`, a copy | `bytes->bytevector`, a copy | `utf8-substring`, a copy, as now |

The copies and conversions that only read take views, widened from the
whole types (none of a program's types change: a whole buffer is still
one): `substring`, `bytevector-copy`, `bytevector-copy!`'s source,
`string->utf8`, `bytes->utf8` (which still copies, of any region), `io`'s
writes. `string-ref`, `bytevector-u8-ref` and kin stay of the whole type:
their fast paths, unchanged. `str-ref` and kin dispatch on the kind; the
lowering, which knows an argument's type, may give `str-ref` of a
`string` the whole one's code (an optimization, no meaning).
`bytes-as-utf8`: `(subr pure (bytes) (sumof (text utf8) (bad int)))`,
its `text` a `utf8-slice` of the bytevector.

**Printing, equality.** A view prints as its contents, as the whole does
(`"…"`, `#u8(…)`, `#utf8"…"`); `equal?` by contents, a view equal to a
whole buffer of its contents; `eq?` as ever, a view never its owner.
Views are not literals; a `.fasl` holds none.

**Cost.** Code at a whole type: nothing. At a view: one test of the kind
per operation, and a slice made per `-slice`. `utf8` is the one family
with no whole type, so its operations, this morning's fast paths among
them, test the kind first: a whole `utf8` or `utf8-ascii` in line, a
slice in line too (its owner's suffix plus its start), the rest the
primitive's.

**Order.** (1) `bytevector` = `(bytevectorof const)` (done 2026-11-24:
`Arena::frozen_bases`, `k-frozen-base`; `run/bytevector-frozen.fx`,
`regions/write-a-bytevector.fx`, `regions/narrow-to-bytevector.fx`). (2) `utf8`'s count
dropped, `utf8-ascii` and the mark (done 2026-11-24: `heap/utf8.rs`,
kind 50; `utf8-length` in line only of a marked one, in each native
compiler; `run/utf8.fx`'s counts, marked and not, on every machine). (3) The view types, the subtyping
rule, the slices and their operations, both checkers, the runtime, the
evaluator in FX-26, native fast paths: first (3a) `utf8-slice`, a type
already its own view (done 2026-11-24: kind 51, `Heap::utf8_slice`, every
reader through `utf8_span`; native code tests the word before the bytes
is a header, a whole one's, so a slice is the primitive's, its fast path
in line left to a measurement; `run/utf8.fx`'s slices and the refusal
test's, on every machine); then (3b) `bytes` and `str` (done
2026-11-24: generative types 22 and 23, `bytes` and `str` their frozen
names; the rule `VIEWS`, `views_related`, `k-view-of?`, in subtyping and
inference, both checkers; kinds 52 and 53, `heap/views.rs`, a slice's
offsets in its owner's elements; eleven primitives appended, the reading
ones widened; the evaluator's `o-bytesv` and `o-strv`, its `string`
copied to `@v` where read as a view; `run/views.fx` on every machine,
`regions/view-is-not-whole.fx`, `regions/view-escapes.fx`). Left from
3b: shapes of the views' own (`bytes?`, `str?`, in a union and
`typecase`), as no generative type has one; `str-ref` and kin in line;
the lowering giving `str-ref` of a whole `string` `string-ref`'s code. (4) `bytes-as-utf8`. Each its own
commit, both suites between. (Done 2026-11-24: `Heap::utf8_of_bytes`, a
`utf8-slice` whose owner is the bytevector, its offsets past the length
word; `%fx26-bytes-as-utf8`; the evaluator copies, its bytes at `@v`;
`run/views.fx`, `regions/bytes-as-utf8-written.fx`.)

Left to say: whether `utf8-slice` is worth a fast path in line at once,
or after a measurement.

Done (the user's, 2026-11-24, at once after deferring it): a slice's ASCII mark found lazily, as its count kept, below. A
slice takes its owner's mark, so a piece all ASCII of text that is not is
walked by `utf8-length` each time. A third state, not yet known, settled
by the first walk (which reads every byte anyway), perhaps the count
itself kept, making `utf8-length` O(1) after the first for any slice. What
is written is the slice's own field, never the bytes it views, and an
immediate, so no barrier. The slice made not frozen (the user's
picture: a thing not frozen holding a cell written once and its frozen
owner), not by `make_frozen`: the heap's flags then say the truth, and an
image puts it in its mutable half, as it does any object whose fields are
not frozen, never in the immutable half a write would fault in. The types
are untouched (`const` is a region's, not the flag), the write no effect a
program sees, its value the bytes'. Done so: the field the count, `#f`
until known (`Heap::utf8_known_chars`), known where it is made if free
(its owner all ASCII; `bytes-as-utf8` counting as it validates; the whole
of a slice whose count is), else kept by `utf8_chars`'s walk; all ASCII
exactly when the count is the length. `utf8-slice` settable (an image's
immutable half may be mapped read-only: a test faults without it).
Native code unchanged, a slice the primitive's already.

Speed (2026-11-24, measured): the primitives read a `utf8`'s text in
place, where it is found once (`Heap::utf8_text`, by
`Heap::bloblet_suffix`, by `Words::bytes`, little-endian only), not a
byte at a time each finding it again (since slices, `utf8_span` per
byte); `utf8-ref` and `utf8-next` read first and check only to say an
error. 200,000 `é`, walked 50 times, native convention: 2.96 s, now
0.79 s (2.02 s before slices); `utf8-length` of it ×1000: 1.56 s, now
0.14 s. A slice walked, ASCII: 1.04 s, the whole 0.07 s (in line): a
slice in line next. The views' `bytes_of` and `str_chars` still copy an
element at a time.

A slice in line (2026-11-24, the user's, after the measurement above):
every native compiler, both languages, both targets, finds where a
`utf8`'s bytes are and how many first (a header the word before them, a
whole one, else a slice's owner plus `start`, and `end - start`;
`layout::utf8_slice`, `utf8-slice-*`, `d-utf8-slice-*`), then reads as
before; a slice's `utf8-length` its count once known. A slice of 200,000
ASCII walked 50 times, native convention: 1.01 s, now 0.08 s, the whole
one's. Found by the way: the native convention's non-ASCII walk, all
call-outs, 0.78 s to 0.93 s with no more instructions but 65 times the
instruction cache's misses, the Rust code each call-out runs laid out
anew; the heap's small readers of a `utf8` marked `#[inline]` (across
crates they were calls), it is 0.74 s, and a slice of it 1.05 s to 0.66 s.

The views in line likewise (2026-11-24, the user's): `bytes-length`,
`bytes-u8-ref`, `str-length` and `str-ref`, every native compiler, both
languages, both targets, a whole buffer (a header before its suffix: its
first word the length, its elements after) or a slice (its owner plus
`start`'s elements, `end - start`; `layout::view_slice`, `view-slice-*`,
`d-view-slice-*`), where they were all call-outs. 200,000 characters
walked 50 times, whole or a slice, native convention: 0.61 s, now 0.07 s;
register code 0.47 s, now 0.15 s; cellular words 1.28 s, now 0.40 s.
Bytes alike, but register code's walk is 0.29 s: its `u8->int` a call-out
still, which the native convention does in line (fixed-width integers in
register code, another matter).

## 311. ~~A staged load of a file using processes: `attempt` refused~~ (found 2026-11-26, measuring staged loads for Heist; urgent: Heist's `view.fx` cannot be staged; done the same day)

**Done:** `k-library-type` knows the scheduler's module's hidden global
marked or not (`k-processes-global?`), so `k-library-op` and the forms'
types (`k-attempt-te`, …) are a staged or a session's load's too. The
only place either checker names a built-in module's global literally;
the Rust checker's (`shared_loads` by key) staging never marks. Heist's
`core.fx` and `base.fx` stage on both conventions. Test:
`staged_loads_use_the_schedulers_forms` on every staging machine
(`programs/stage/attempting.fx`, `loads/attempting.fx`). What follows is
the report as found.

A staged `load-module` of a file whose code uses the scheduler's forms is
refused where the program's own load of it is taken. Heist's `core.fx`, line
222, `(attempt e on-failure)`: ``argument 1 is a (subr (maxeff (read ed) …)
…), where a (subr (maxeff (read @sched) (write @sched) (alloc @sched) (alloc
@run) (goto @run) (comefrom @run) spin) () …) is expected``. On every
machine whose front end is the one written in FX-26; `base.fx` loads
`core.fx`, so nothing of Heist's editor above it stages, `view.fx` among
them.

**Cause, found:** staging's own. A staged load's key is marked
`~stageN` (a session's `~sessionN`) so that its hidden global is never the
program's (`stage.rs`'s `staged_loads`, `sessions26.rs`'s `step_loads_by`):
the built-in `fx26:processes.fx` too, whose hidden global is then
`%shared:fx26:processes.fx~stage0`. The FX-26 checker knows the
scheduler's procedures, `attempt1` and the rest, by the literal
`%shared:fx26:processes.fx` (`check-processes.fx`'s `k-library-type`, and
`k-library-op` beside it), and types them by their forms (`k-attempt-te`)
only then; marked, `attempt1` is checked at its plain type, whose
effect is the scheduler's. The Rust checker's sessions mark no key, so
`rs-scheme-vm` is not touched; check whether its `library_type` names the
global as literally.

**Where to start:** either leave a built-in module's key unmarked (a
`fx26:` path is the library, the same text in every load, pure; but then
its hidden global's definition, made again by the staged code, is the
program's own global's, so give it as made, base -1, where the program has
it, or make it so) or have `k-library-type` and its kin take the key
before its mark. The first keeps every other place that names a built-in
module's global literally working, and there may be more (grep
`%shared:fx26:`). Test: a staged load, and a session step's, of a file that
uses `attempt`, `par` and `spawn-process`, on every staging machine
(`fixpt-cli/tests/stage.rs`).

## 312. ~~A procedural macro in a staged load, in the native convention~~ (found 2026-11-26, measuring staged loads for Heist; urgent: Heist's `sexp.fx` cannot be staged; done the same day)

**Done:** not the transformer's run but the file's reading: a staged
load's files are read by `syn::loads_given`, whose `file_text` makes the
frame of a file that defines macros where no checker has
(`Checker::frame_made_for`), defining each procedural macro in the
transformers' session (`macros/procedural.rs`), whose front end, native,
was entered on the thread's native machine, held by the program's code
that called the stage. A session's procedural `define-syntax` failed so
too. Now the thread keeps a second transformers' session, of a cellular
front end, made and used only while the native machine runs
(`fixpt_native::direct::machine_in_use`); the native one as before
otherwise, so a program's macros cost what they did (0.09 s for the
repro's program, before and after; making a native front end cellular
for all, 0.30 s, was not taken). Heist's `sexp.fx` and `buffer.fx` stage
on both conventions. Test: `procedural_macros_where_staging_runs` on
every staging machine (`programs/stage/procedural.fx`,
`loads/swapping.fx`). What follows is the report as found.

A staged `load-module` of a file that defines a procedural macro and uses
it fails on every machine of the native convention
(`fx-regs-rsjit-nativecc`, `fx-regs-fxjit-nativecc`,
`fx-cells-rsinterp-nativecc`): ``in `er.fx`, 4:5: `swap-args`'s
transformer: the transformers' namespace: error: cellular word: native
code called from code native code called``. The program's own load of the
file takes it, and so does staging on the cellular and lowered machines.
Heist's `sexp.fx` reaches it through `buffer.fx`, which loads
`kit/records.fx` (`product-with`, an `er-macro-transformer`). A session
step's `define-syntax` of a procedural macro (§186) very likely does the
same: test it.

Repro: `er.fx`, a module file,

    (define-syntax swap-args
      (macro (_ f @ expr a @ expr b @ expr) expr)
      (er-macro-transformer
        (lambda (form rename compare)
          (list (car (cdr form)) (car (cdr (cdr (cdr form)))) (car (cdr (cdr form)))))))
    (define diff (subr pure (int int) int) (lambda (a b) (- a b)))
    (define ten int (swap-args diff 1 11))

staged as `'(let ((e (load-module "er.fx"))) (with e ten))`.

**Cause, as far as followed:** the error is `fixpt_native::direct::with_machine`'s,
the thread's native machine borrowed already. Staging runs inside a
call-out from the program's native code, which holds the machine; the
transformer runs in phase 1's namespace, on the cellular machine
(`phase1.rs`'s `on_cellular`), but its cellular code calls native code
somewhere (a standard procedure's, the front end's own native code, or an
adapter `adapt` compiled natively), which wants the machine again. A
program's load expands its macros before any native code runs, which is
why it is not seen there.

**Where to start:** find which call reaches `with_machine` (a backtrace at
the error, `RUST_BACKTRACE=1` with the error made a panic for the hunt).
Then either keep phase 1's code from calling native code (as
`on_cellular` means to: its adapters cellular, `compile_when_adapting`
off within it), or let a native call nest (the machine's state saved and
given back around the inner call, as `CALLED_OUT` does for call-outs). Test: the repro, staged and as a session
step's macro, on every staging machine.

## 313. ~~`made-code-arm64/allocated.fx` refused: `pack-code` reads `@heap`~~ (found 2026-11-26, failing on the arm64 Mac since 2026-10-29; done 2026-11-27)

**Done: the program was wrong, not the checker.** `pack-code` makes its
instructions by `append` of lists at `@heap`, and `append` reads them,
`(maxeff (read r) (alloc r))`, so it reads `@heap`, which its result's type
names. Until `61a2e792` (2026-10-29, "Masking keeps reads and writes on the
result's regions", Heist's) masking dropped a read of a region only the
result named, unsoundly; since, it keeps it, and the declared effect must
say it. Found by bisecting `fixpt check` of the file between `0edd761c`
(2026-10-15, which wrote it, checks) and `7385b073` (2026-11-01, refused).
`pack-code` now declares `(read @heap)`, as its x86_64 twin had from the
start (`made-code-x86_64/allocated.fx`, `makes`); no other arm64 program
of `made-code-arm64/` is refused. Both tests pass.

**Why it went unseen four weeks:** the two directories are twins, each
run only on its own architecture (`made_code.rs`'s `DIR`; `checker.rs`'s
`every_program_meant_to_run_checks` takes both, but a `define-convention`
of the other architecture's `code` clause is refused there, so it is passed
over), and `61a2e792`'s measurement (885 of 887 programs the same) was a
machine's of the other architecture. Left: a change to what the checkers
accept, measured on one architecture, can break the other's twin unseen.
Checking a twin's types on either machine, all but its convention's
`code` clause, would catch it; or the habit of running the arm64 Mac's
suite after such a change.

What follows is the report as found.

`crates/fixpt-fx26/tests/programs/made-code-arm64/allocated.fx` no longer
checks, so two tests fail on every run of the suite:
`fixpt-fx26::checker::every_program_meant_to_run_checks` and
`fixpt-cli::made_code::a_bloblet_made_by_the_routine` (whose `values`
takes the program's last lines, so it compares the type lines printed
before the refusal, `a64` and `role-reg`, with the values it wants,
`"made 24 24"` and `1000000`). The refusal, at line 93:

    `pack-code` is declared a (subr (maxeff (read @globals) (alloc @heap) spin)
    (convention) (listof int @heap)): … and this is a (subr (maxeff (read @heap)
    (read @globals) (alloc @heap) spin) …)
      beyond what is expected, it has (read @heap)

Both checkers alike. Found failing at `710e70dc` (2026-11-20) as at
`ec31a434` (2026-11-26); the file was last changed on 2026-11-24
(`e8613c90`, views, §310), so what it was refused for on 2026-11-20 is not
known yet.

**Where to start:** what in `pack-code`'s body reads `@heap`: a `car` of
`(extract rg arguments)` (a list at `@heap`?), an `extract` of a product
held at `@heap`, or a primitive whose effect changed. If the reading is
real, its declared effect says it, `(read @heap)`, and so should
`made-code-x86_64/allocated.fx`'s; if not, the change that made it so is
the bug. Bisect from before 2026-11-20 (each step a release build of a
worktree with its own `CARGO_TARGET_DIR`, about two minutes).

## 314. ~~The remembered set's bound: a minor collection scans past its budget, on every machine~~ (found 2026-11-26, failing on the arm64 Mac since 2026-11-14; done 2026-11-27)

**Done: §276's arm64 half,** which was not built (the user's choice,
2026-11-14: x86_64 first); its test, `remembered_set.rs`, ran on arm64
anyway and failed there from the commit that added it (`c4110b09`, whose
trace counted none of the barrier's cards, so a bisect finds it good).
Built now on this machine: §276, "Built for arm64 too". Every machine
passes. What follows is the report as found.

`fixpt-cli::remembered_set::on_*`, eleven tests, one a machine, fail: a
minor collection of `programs/gc/cards.fx` (fresh lists stored into 1000
old references, ten times, `FIXPT_NURSERY=4096`) scans far more dirty
cards than §276's bound allows, 32 for that nursery and a slack of 2:
78 on `fx-cells-rsinterp`, 110 on `fx-cells-rsinterp-nativecc`, the others
alike. Found failing at `710e70dc` (2026-11-20) as at `ec31a434`
(2026-11-26).

Every machine alike points at what they share, not one machine's
barrier: the collection no longer due once the budget is spent (the
count of cards made dirty, `Heap`'s, not reaching the trigger, or reset),
or cards marked that the budget does not count (the test counts what a
collection scans of the barrier's mark, `; gc minor … the barrier's`,
`FIXPT_GC_TRACE`). Check first whether it fails on the Linux x86_64
machine too: if not, what differs (page or card size, the arm64 heap's
layout).

**Where to start:** `FIXPT_GC_TRACE=1 FIXPT_NURSERY=4096 fixpt --machine
fx-cells-rsinterp eval crates/fixpt-cli/tests/programs/gc/cards.fx`, each
minor collection's line: the dirty count at each, against when it was
triggered. Then bisect from before 2026-11-20, as §313.

## 315. ~~Tagged literals, `#Ltag"text"`~~ (Heist's `fixpt-tagged-literals.md`, 2026-11-27; done the same day)

**Done,** as the user decided it: `#Ltag"text"` reads as `(literal:tag
#utf8"text")`, a use of the name `literal:tag`, so a tag means what that
name is bound to: a macro's, run at expansion, a procedure's, where the
literal is evaluated. FX-26's profile only. Both readers, every writer
(the reader's, the runtime's, the Rust expander's `Syn::written`, the
FX-26 lowering's `Sx`, `show-syn`, the FX-26 evaluator's `show-val`). `docs/fx26.md`, "Tagged literals".

Left: a maker's refusal placed at an offset inside the text (now the
whole literal); a pure procedure run at check time for a constant
(partial evaluation, to be argued sound on its own); and the FX-26
evaluator's `show-val` writes a string's, a `utf8`'s and so a tagged
literal's text unescaped (`\n`, `\"` written raw), where every other
machine escapes it (as before this).

## 316. ~~The cell verifier gives a constant pair no type~~ (found 2026-11-27, by §315's test; done the same day)

`(car '(a b))` in a word is left open by the verifier, "pair-car of a
value of no known type", on any quoted list, a tagged literal's or not:
`lit_type` (`typed_cells.rs`) types a fixnum, a boolean, `()`, a char, a
symbol and a closure made while compiling, and no pair. A quoted list
bound to a global verifies (`(define d '(a b)) (car d)`, the global's
type `datum`); one in the word, or a `let`'s, does not. No test program
did this before §315's `run/tagged-literals.fx`, whose `program` word is
`typed_cells.rs`'s one known gap for it.

**Done, as the user decided it** (the third way of three: the constant's
parts folded, and a type for it whole): the verifier asks the heap
whether a constant is interned (`Heap::is_interned`, read only), which
says it is a quote's, that nothing writes it and no cycle runs through
it. Of one interned, `pair-car` and `pair-cdr` give the part as the
literal it is, of its own literal type, so exact, O(1), no walk; and
`lit_type` gives the constant whole the standard `datum` if every part
is one's (`inhabits`), a string `string`, a bytevector `bytevector`, and
a `utf8` and a keyword their types. Of one not interned, nothing, as
before. Where a type is asserted, a constant was checked against it
already (`fits`, by `inhabits`). The gap is gone; `run/quoted-parts.fx`
takes constants apart in a word, through a `let` and a join.

Not done: a constant typed more precisely than `datum` whole (its exact
structure), which only a checker giving quotes sharper types would need.

## 317. Tables keyed by more than identity: by value, and frozen data by structure (Heist's `alibi/ground.fx`, the user's, 2026-11-29; steps 1 and 2 done the same day)

Heist keyed predicates by symbols through buckets of its own, since
`eqtable` takes only pairs, refs, arrays and i-cells. The user wants
`eqtable` a general foundation, keys compared so that two keys are one
entry by the program's values alone, never by what a compiler shared:
(1) by value, as `eqv?`: `int` (bignums too), floats by their bits,
`char`, `bool`, `symbol`, `keyword`; (2) frozen data by structure:
products, sums, frozen lists, strings, `utf8`, equal ones one entry,
identical ones found without a walk; never procedures. Later (3): each
hash cached by address, in a weak side table, where it holds no address.

Done, steps 1 and 2, as the user chose (2026-11-29): `(identity-of T)`, a
form whose witness both checkers derive from `T` (`keys.rs`, `k-identity-of`),
its witness `T`'s description, a constant `fixpt_runtime::eqtable` reads;
`docs/fx26.md`, "Identity". A part compared by identity is at the table's
key region, which its operations write, so never frozen; every such part
at one region. Each entry keeps its hash; a table is rehashed after a
collection only if its keys' hashes hold an address. The evaluator's
tables compare by the description too. The `typecase` constants moved to
`parser-forms.fx`, and the evaluator's table helpers to `eval-values.fx`,
for room. Not done: step 3, the hash cache; a key type with a type
variable, given its part's witness (with `polytypic.md`); arrays at a
frozen region, bloblets, views (`bytes`, `str`) and `datum` as keys.

Constant factors (2026-11-29, the user's, before deciding on step 3): a
description is walked in place, no list made of it per step, and a symbol
hashed by the hash it was made with (its field 1, a collection changes it
not), not its name made again. 2,000,000 lookups of 1000 keys, release
build, the default machine, best of 5, less 0.04 s of setup: a symbol
0.27 s to 0.17 s; a product of an `int` and a symbol, made for each
lookup, 0.60 s to 0.25 s; a ref by identity, for comparison, 0.13 s.
Step 3 waits on a workload whose large keys are hashed again.

## 318. Two independent hashes for a key, for cuckoo hashing (the user's, 2026-11-29)

A key's witness (§317) gives one hash. Cuckoo hashing (Pagh and Rodler,
2001), and other schemes that probe two places (two-choice hashing),
need two independent: a second seeded hash of the same equality, from
the same witness, and available to tables a program writes in FX-26 as
well as to the runtime's.

## 319. ~~Syntax types for literals, and a `match` whose binders are `,x`~~ (the user's, 2026-11-29; done the same day)

The user asked for a typed `match` macro: symbols and other atoms in a
pattern matched as themselves, `,x` a binder (Racket's quasipatterns, with
no `,(== e)` of a value at run time). Its pattern type is a `oneof` of
`()`, the literals, `((trailmark unquote) bvar)` exporting `x`, and pairs;
an `id` member for the literals overlaps the trailmark (any name may be
`unquote`), and a `data` member everything. Plan, in steps:

1. ~~Syntax types for the reader's kinds of literal~~ (done 2026-11-29):
   `symbol` (a name no trailmark at the use), `keyword`, `string`, `utf8`,
   `bytevector`, `char`, `boolean`, `integer` (exact), `real` (inexact);
   no ratio, which FX-26 does not read (§320). Pairwise disjoint, and
   disjoint from `()`, lists, lambdas and trailmarks; a symbol overlaps a
   binder, an `id` and a word, and a keyword, a symbol or an integer a
   label. Placed as data only; a `oneof` of literals, `()`, trailmarks
   and lists of them is a datum too. Both expanders (`macros.rs`'s
   `Leaf`, `macros-syntax.fx`'s `syn-leaf`); `macros/leaf-*.fx`.
2. ~~A clause's pattern variable narrowed by the clauses before it~~ (done
   2026-11-29): `match`'s last clause, `((_ t a k f) (if (eq? t 'a) k
   (f)))`, was refused, "`a` is placed where its syntax type is not one the
   form takes there", its `a` of the whole pattern type, the binder member
   and pairs too, which the clauses before it took. A member of a `oneof`
   is covered by an earlier clause whose pattern matches all of it there
   and anything elsewhere (`covers_at`, `covers-at?`: pattern variables,
   `_`, `()` and trailmarks where the type is just that, lists part by
   part; no `oneof` or ellipsis on the way); a pattern variable there is
   of the members left, and exports what they all export alike (a
   pattern variable whose type exports nothing gives nothing).
   `macros/narrow-covered.fx`, `narrow-uncovered.fx`.
3. ~~Named syntax types a program defines and a module exports~~ (done
   2026-11-29): `(define-syntax name (syntax-type σ))`, bound as a
   trailmark is, apart from the macros (`Mark::sty`; FX-26's a trailmark's
   number keyed in `syntax-types`, `trail-in` taking none for a
   trailmark), so carried into a file's importers as its trailmarks are;
   `σ` read and its `oneof`s checked where it is defined; a built-in
   name refused, a macro of its name hiding it (FX-26's procedural ones
   now hide trailmarks too, as the Rust expander's did). The standard
   `atom`, a literal of any kind; `macros/match-quasi.fx` written with
   it. `macros/syntax-type-*.fx`; `import-with-syntax/main-stypes*.fx`.
4. ~~`match` as a test program on every machine~~ (done 2026-11-29):
   `macros/match-quasi.fx`, both expanders, and every machine
   (`fixpt-cli/tests/match_quasi.rs`); with step 3, rewritten with `atom`.

Considered and set aside, for now: `(firstof …)`, an ordered union whose
members may overlap, the first that fits a use's. It does not make
`match`'s `(unquote x)` clause one shape: `,(a b)` falls through to the
pair member, a list whose car is the symbol `unquote`, so `x` is a binder
or any pattern. It needs, where a template places a part in a `firstof`,
that the part fits no earlier member (else a template's literal list
`(unquote y)` would be read back as a binder): a subtraction of syntax
types, in both expanders. Wanted when a signature truly needs ordered
overlap.

## 320. A ratio in FX-26 source panics the front end (found 2026-11-29, by §319)

`'1/2` in a program: "internal error: entered unreachable code: an atom
FX-26 does not read: 1/2" (`heap_syn.rs`'s `view`). The shared reader
reads an exact ratio in every profile; FX-26 has none. Its profile should
refuse one where it is read, as a read error at the literal.

**Done (2026-12-12; the user's, "address all actual bug in FX26"):** so,
in both readers: the shared Rust reader's profile says whether it reads
exact ratios (`SyntaxProfile::ratios`, off in FX-26's), and refuses one
where it is written, "`1/2` is an exact ratio: FX-26 has none"
(`reader.rs`'s `number`); the reader written in FX-26 refuses a token
`parse-number` reads as neither an integer nor a real, the same
(`eager-reader.fx`'s `atom-finish`). `a/b` is a symbol, as before. Tests:
`fixpt-read`'s `a_ratio_is_fx26s_read_error`; `dialects.rs`'s
`a_ratio_is_refused_where_it_is_read` (the REPL's reader and `fixpt
eval`'s; an internal error before).

## 321. ~~`equal?`, of data at any region, cyclic or not~~ (the user's, 2026-11-29: "I *want* it to be able to handle cyclic data"; done the same day)

For a typed `match` (§319) whose literals `eq?` compared by identity, so
that a string, a bignum or a float in a pattern matched none: the
standard `equal?`, R7RS's, of `(datumof r)` (`check::DATUMOF`, a type
family of both checkers, `STANDARD_FAMILIES`), each argument at a region
of its own: a `datum`, frozen data that may be cyclic (`const`), data a
program may write (`@r`). The same tree: pairs and vectors part by part,
atoms as a table by value compares its keys (§317), a float by its bits.
A work stack and a union-find of the compounds compared
(`fixpt_runtime::equal::structural`), so a cycle is walked once and a
long list takes no stack; Scheme's `equal?` is now the same walk, its
atoms by `eqv?`, no longer recursive (a long list overflowed) nor a list
of the pairs compared past a budget searched whole. The FX-26 evaluator's
(`eval-values.fx`'s `ev-equal?`), its pairs compared kept in a table by
identity. And both checkers' unification: one actual of no member's
shapes but within one's (a pair where a member is a list) meets that
member (`infer.rs`'s `unify`, `check-infer.fx`), so a pair of data at
`@r` finds `r`, where it fell back to `acyclic`. `tests/programs/run/
equal.fx`, `fixpt-cli/tests/equal.rs`; `macros/match-quasi.fx` matches
by `equal?`.

Not done: `(identity-of datum)`, refused ("a union of more than atoms"),
so that tables keyed by data and `equal?` share one equality: the
descriptions have no union told apart by shape (§317).

## 322. ~~`eqv?`, two values compared as a table compares its keys~~ (the user's, 2026-11-29: "I guess that would just be sugar for something that dispatches to `eq?` or `equal?` based on the (semantic) type of the input"; done the same day)

`(eqv? (identity-of T) a b)`, `(poly ((kr region)) (poly ((k type)) (subr
pure ((identity k kr) k k) bool)))`: the comparison `(identity-of T)`
already gave tables (§317), as a procedure: an atom by value, frozen data
by structure, a mutable object by identity, so equal by the program's
values alone and one with a table's keys by construction
(`fixpt_runtime::eqtable::same_key`; the evaluator's `ev-eqv?`, its
`ev-key-same?`). `eq?` is unchanged: the user's, the same day, "it is
sort of meant to be a semi-breakage of the abstraction, with the
guarantee that it is like a single machine instruction".
`tests/programs/run/eqv.fx`, `fixpt-cli/tests/equal.rs`.

The same day, the user's ("Yeah okay add support for case 1"): `(eqv? a
b)`, the witness the type the call is instantiated at, its operands'.
The explicit one renamed `eqv-by?`, `eqv?` a form, read as `(%eqv? 0 a
b)` by both parsers (`'(0)` by the FX-26 one, as for `identity-of`); the
first operand made the description of the call's `k` where it is checked
(`keys.rs`'s `eqv_keys`, after the call is instantiated; `k-eqv-keys`,
from `k-note-call`), noted as a code fact (Rust's `CodeFact::Keys`), so
that a body checked under each member of an `allof` is compiled once only
where each finds it the same (the FX-26 checker compared any two
descriptions alike till now). Refused where `T` is not known: a type
variable, which a procedure of any `t` takes as a witness instead.

Found by it, and fixed: the FX-26 compiler's body kept to be inlined or
specialized in a later form (`c-resolve-extracts`) kept a quote as it was
read, so an `(identity-of T)`'s operand, whose description is a fact of
its own form's, compiled in the later form as `(0)`: a native-convention
definition of a lambda (inlined at a call in the next form) gave
`%fx26-eqv-by?` that, and the runtime's `unreachable!` panicked. Now
each such quote is made its description (`c-quote-keyed`).

Not done: the floats' two zeros and NaNs (bits today, as tables and
`equal?`): one place decides for all three, should SameValueZero be
chosen. Nor case 3, a type variable bounded so that its instantiations
pass the witness (`(t type #:eqv)`), `Eq t =>` implicit.

## 323. A standard `unquote` trailmark, imported by the libraries that want it (the user's, 2026-11-30; undecided)

A library that writes a `match` whose binders are `,x` (as `match-quasi.fx`
does, and as Heist may) defines its own `(define-syntax unquote
(trailmark))` today, since FX-26 provides none, and `import-with-syntax`
gives it with the macros. The user's, the same day: "I *think* the
'right thing' here is for there to be an `unquote` trail marker that fx26
itself provides, and then macro defining libraries that want to use
`(unquote x)` import it themselves. But I haven't made up my mind about
this."

Today a program that imports two libraries, each with its own `unquote`,
cannot use both (2026-11-30, every machine, both expanders alike): the
second `import-with-syntax` is refused ("`unquote` is defined already: a
file's trailmark may not be defined again"); importing it `(except
unquote)` or `(only m)` loads, but then the program's `,w` is the first
library's marker, so a use of the second's macro is refused ("`(unquote
w)` is of none of the shapes this part may have"); and no import renames.
One standard marker both import would settle it. Questions: whether the standard one
is bound in every program, as `else` and `=>` are, or only where imported;
and how it sits beside quasiquote's `,e`, which both parsers read by
name, not binding (with a library's `unquote` imported, `` `(a ,x b) ``
still builds a list on every machine, 2026-11-30).

Found while checking that a library's `match` (in its own file, imported
with `import-with-syntax`) runs: the clause's import path that a
`syntax-rules` taking one clause off `(_ t (p k) c ...)` accepts is
`(path #:a #:a)`, where one matching `((p k) ...)` whole accepts `(path
#:a)`; whether that difference is meant is not yet known either.

## 324. Mappings: the table interface reconsidered (Heist's `docs/requests/fixpt-tables.md`, 2026-11-30; the user's decisions the same day)

Heist's review of `eqtable` as it met it: a lookup typed a write of the
keys' region, so no table in an `attempt`, `race` or `par`, nor behind a
reader, and a region made up for every table by value; no key of a
generative type; no walk, no emptying, a lookup needing a default, no
update in one step; structured keys some six times an `int`'s cost; the
name. The user's, the same day: drop the keys' region; no work added to
a collection ("either do it lazily, or make split tables, or something
else"); insertion order not paid for by every table ("maybe make a
subclass of table that maintains that and offers that extended API");
named `mapping` ("table" is `fx26:table.fx`'s, which the front end and
Heist use); the order of work mine.

**Step 1, done (2026-11-30).** `(mapping k v r)` and `(identity k)`, the
keys' region gone; `make-mapping`, `mapping-ref`, `-has?`, `-set!`,
`-delete!`, `-count`; a lookup `(read r)`. The guard that kept frozen data
from being compared by identity, a write of the keys' region by every
operation, moved to where a witness is made: `(identity-of T)` writes the
region of each part of `T` compared by identity (Rust's `keys.rs`,
`identity_of_call`, the effect added in `synth_app`; `k-identity-of`, in
`k-synth-app`), so a region variable there instantiated `const` writes
frozen data and is refused, by the rule that refused the operations
(`plambda` bodies are pure, so no witness is made under a `poly` but in a
procedure, whose call says the write). Found doing it: the old guard was
needed, not vacuous as Heist thought: `((proj mk const))`, `mk` making
`(identity-of (pairof int int r))`, gave a witness of frozen pairs by
identity, which only the first operation refused
(`regions/identity-of-made-const.fx`). Lifted, its reason gone: the parts
compared by identity at one region (the one `kr`); now each region is
written. Retired: `pair-identity`, `ref-identity`, `array-identity`,
`icell-identity`, `identity-of` of those types the same. The relinking
after a collection stays lazy, at the first operation after (no work for
the collector), and a lookup that relinks is still a read: it changes no
answer, and no two operations run on one heap at once (each runtime
primitive takes the heap `&mut`; a process has its own heap; tasks switch
between primitives). `docs/fx26.md`, "Mappings". Tests:
`regions/mapping-read-only.fx` (a lookup in an `attempt`, behind a reader;
every machine), `regions/identity-of-*.fx`.

**Step 2, in part, done (2026-11-30).** The user's, the same day: a lookup
returning a sum, "and also make a compiler optimization to inline the
lookup and rewrite it to the form", "I can live with the code being slower
when the compiler cannot figure out the inlining". `mapping-lookup`, `(sumof
(#:some v) (#:none unit))`, every `#:none` one object (a global made once,
`mapping_entry_sum`); a `tagcase` on the call reads the entry in place of
the sum (`%fx26-mapping-entry`, `-entry-tag`, `-entry-payload`,
`-entry-sum`): `lower.rs`'s `TagCase`, `c-tagcase`/`c-arms`, `r-tagcase`/
`r-arms` (moved to `regcode-helpers.fx`, `regcode-core.fx`'s debt lowered).
Not where the sum is bound by a `let` first, nor where an arm takes the
value apart as a tuple (the sum made: correct, slower). `mapping-clear!`.
Tests: `run/mapping-lookup.fx` (every machine), `mapping-lookup-few`,
`-many`, `-kept` (`fixpt-cli/tests/mapping_lookup.rs`: 200000 lookups
allocate what 10 do, by `FIXPT_GC_SUMMARY`, on every machine but the
evaluator). The Rust compilers that are the FX-26 ones' twins do it
alike (`cellular.rs`'s `arms`, `regcode.rs`'s `r_tagcase`;
`mapping_lookup_args`), each finding the standard name as it finds any
(`rust_compiler.rs` compares them on every test program); the cell
verifier takes the entry as the sum (`typed_cells.rs`: the lookup's
certificate noted, its tag and payload the sum's fields 2 and 3).

`mapping-update!`, done the same day (the user's: "Keep it", a change
counter per mapping agreed): no counter needed after all. A form, both
parsers' (`parse_mapping_update_form`; `mapping-update-exp`, in
`parser-forms.fx`, with `session-commit!`'s expansion, moved there for
room), over `%mapping-entry`, `%mapping-entry-value`, `%mapping-entry-set!`
and `(mapping-entry k v r)` (generative type 24): the entry found before the
procedure is written after only if it is still in the mapping's chain for
its kept hash, by identity (`eqtable::entry_set`), else the key set anew.
Tests: `run/mapping-update.fx` (every machine: counting; a procedure that
deletes its key, empties the mapping, sets another; operands in order),
`datum/mapping-update-*.fx`.

**Step 3, done (2026-11-30).** The user's: a flag, named
`#:identity-via-rep` ("maybe the name needs changing"), not implied by
`#:unseal` ("we can control the scope of the binding introduced by
#:unseal. We cannot similarly control scope of #:identity"); in modules,
option (c), the comparison in the module's type, static ("Yes"), so that a
module with it is a subtype of one without. Top level: `Generative::via_rep`,
`k-via-gens`. Modules: the abstract type's component `(desc %keys-t rep)`
(`KEYS_PREFIX`), first among its components in both checkers; each binding
and path renaming it notes its variable (`keyed`, `k-keyed`); a `%keys-`
name defined by no item. The FX-26 parser wraps the representation,
`(%identity-via-rep T)`, for the checker to find (`via-rep-wrapped`,
`k-via-rep?`); the expander's kernel takes the trailing keyword;
`check-test-facts` given to `check-program-defs`. Refused, for now: a
representation with a part by identity, a type of parameters, a module
parameter's abstract type.

**Step 4, the runtime's part, done (2026-11-30).** Heist's `7-list-keys-*.fx`
(3,000,000 asks of 500,000 lists of three ints) measured here 1.73 s by a
mapping, 0.28 s by casing's own buckets. Most of that six times is the
benchmark's order, not the table: it asks for the gates in the order they
were made, so casing's arrays, indexed by that order and laid out in it by
the collector, are read in sequence and the prefetcher hides their misses;
a hash table's entries are in hash order. Asked in a new order on each
pass (`j = i * m mod 500000`, `m` ending in 1, a new `m` a pass), casing's
takes 0.87 s, and the mapping's 1.86 s. Kept in the cache (1,000 gates),
0.54 s against 0.21 s. What the profile showed, and what was done
(`eqtable.rs`):
- every hash and compare walked the description's lists, looked its names
  up, and allocated a Rust `Vec` for them: now the description is compiled
  once, when the table is made, to a plan of `u32`s in the table's own
  bytes (`Compiler`, `Plan`), a name the offset of what it names, a sum's
  tags in a vector the table traces (field `TAGS`); nothing allocated by
  a lookup. `eqv?`'s compare uses the same plan, made for the call (a key
  compared whole, none);
- reading the plan's bytes read the table's header, a backward scan for a
  bloblet with no trailer: its length is kept in a field
  (`Heap::bloblet_suffix_prefix`, which reads no header);
- each part compared whole (an `int` of a list) was a recursive call: now
  hashed and compared in line (`part_hash`, `part_same`);
- a chain could reach two entries a bucket, each a cache miss in a large
  table: now one; and a bucket found by a mask, not a division.
After: 1.20 s (in order), 1.64 s (in a new order), 0.31 s (in the cache).
What is left is the call into the runtime and the ~700 instructions of a
lookup between the loads that miss: casing's loop, compiled, overlaps its
misses; a lookup's are one after another. The rest of the gap closes only
by compiling a key type's hash and compare into the program, the
compilers' work, not the runtime's: not begun, for the user to weigh.
The in-order advantage is the layout of an insertion-ordered table (a
dense array of entries in the order made, buckets holding indices, as
CPython's dicts since 3.6): a thing to weigh in step 5's design. Test:
`run/mapping-plan-shapes.fx` (names within names: lists of lists, a rose
tree; a sum in a product, 3000 keys; every machine,
`fixpt-cli/tests/eqtable_keys.rs`).

**Step 5, designed (2026-11-30; the user's: "Your recommendations sound
fine").** (1) Every mapping laid out as CPython's dicts are since 3.6, its
entries dense in a vector in the order added and an index of `u32` slots,
if it measures no slower; (2) a mapping's walk order deterministic, a
function of its operations alone, but not specified; (3) `(ordered-mapping
k v r)`, a delete keeping the order, given as a mapping by a conversion
that costs nothing, `ordered-mapping->mapping`, not by subtyping; (4) a
walk fails if the mapping's entries are added, taken out or moved during
it.

The layout, done (2026-11-30). `eqtable.rs`: the entries' vector, three
words each (key, value, kept hash, `#f` a hole); the index a raw object
the collector does not trace, two slots a word, linear probing, a delete
by moving back the slots after it (no tombstones); a mapping's delete
moves its last entry into the place, an ordered one's leaves a hole and
drops its holes in order once they are half (`ORDERED`, made `#f` until
the type is); the count of changes, `VERSION`, for walks; a rehash after
a collection indexes the entries anew in place, allocating nothing, their
places kept. The entry a `tagcase` on `mapping-lookup` and
`mapping-update!` read is now the value found, or `Value::ABSENT`, a new
immediate no program holds, so no compiler changed; `mapping-update!`'s
write finds its entry by what the lookup noted (the key object, its place,
the version then), else sets anew. Measured (Heist's `7-list-keys-*.fx`):
in order 1.20 s to 0.48 s, in a new order each pass 1.64 s to 1.36 s, in
the cache 0.31 s to 0.28 s (casing's own: 0.27, 0.86, 0.20). Tests:
`eqtable.rs`'s own, a mapping and an ordered one against a model of the
order through 20000 operations, and keys by identity through collections.

The walk and `ordered-mapping`, done (2026-11-30; the user's, asked
whether walk primitives were hard and whether lists could be written with
them: "Go ahead" on primitives plus a library). Found on the way: a fold
cannot be a form (its loop's types, the accumulator's and `f`'s effect,
cannot be written by an expansion), nor a primitive that calls `f` (an
escape from `f` cannot leave through one); but a polymorphic procedure
written in FX-26 is instantiated where it is called, effects too, so a
fold is a library. The primitives: `mapping-walk`, a small vector made in
a region `g` of the caller's (its mapping, the mapping's version then, its
place), so that no walk's place is ever read in another mapping, and
`mapping-walk-next!`, `-key`, `-value`, each failing once the version
moved (`eqtable::walk`, `walk_next`, `walk_entry`; generative type 25);
`make-ordered-mapping`, `ordered-mapping->mapping` (generative type 26),
the latter a primitive that gives its argument, a call, not the identity
the compilers erase: the cell verifier refused the erased one, an ordered
mapping where a mapping is typed and no test certifying it (as one does
`certify-nat`'s); so not free, as designed, but a call that does nothing. The version no longer wraps (a fixnum's range). The
library, built in, `fx26:mappings.fx` (`STANDARD_MODULES`):
`mapping-fold`, `-for-each`, `-keys`, `-values`, `mapping->list`. The
evaluator written in FX-26 keeps each mapping's association list in the
machines' order (a new key appended; a delete moving the last in, or,
ordered, keeping the order) and a count of changes bumped where theirs is
(not as often: they bump it for moves of their own; a walk asks only
whether it moved). A walk printed is the machines' vector, the
evaluator's `#<mapping-walk>`: opaque, not compared. `docs/fx26.md`,
"Walks, and ordered mappings".
Not here: a witness for a type variable (§322, case 3).

## 325. A mapping's probe compiled at its call site, for a key type known there (the user's, 2026-11-30, filed)

The user asked whether §324 step 4's last factor of two could come from
compilers specializing the mapping operations; filed on the user's word.
After step 4, a lookup is a call into the runtime that walks the table's
plan: ~700 instructions between the loads that miss, so a lookup's misses
come one after another, where casing's compiled loop overlaps them
(Heist's `7-list-keys-*.fx` in a new order each pass: 1.64 s against
0.87 s). At nearly every site the key's type, and so its description, is
known statically (`m : (mapping (listof int acyclic) int @t)`): a compiler
can make the hash in line (a list of ints, a loop folding fixnums), walk
the bucket's chain and compare in line, and call the runtime only off the
hot path. Expected: near casing's own buckets out of order; in order, the
rest is the layout (§324, step 5).

What it takes, beyond `mapping-lookup`'s `tagcase` rewrite:
1. The table's layout becomes a contract with compiled code (buckets,
   entries, the kept hash), read by every compiler alike: the Rust
   lowering and twins (`cellular.rs`, `regcode.rs`), the FX-26 compilers,
   and the cell verifier. Settle step 5's layout first, since that is what
   an inlined probe would read.
2. One hash, two implementations: a specialized site and the runtime's
   generic path (a witness passed as a parameter, code generic over `k`)
   share a table, so they must agree bit for bit. Make the in-line code
   from the same plan the runtime walks (`eqtable.rs`'s `Compiler`), and
   cross-test the two on every machine.
3. Keys with parts compared by identity hash by address: an inlined probe
   checks the table's collection stamp and calls the runtime to rehash
   when it is stale.
4. Only the probe in line (`-ref`, `-has?`, `mapping-lookup`, the found
   case of `-update!`); a set that adds, and growth, stay runtime calls.
Not worth doing alone: the hash in line passed to a primitive that walks
the chain (saves some instructions, keeps the call and its serialized
misses). Its design, the layout contract and the plan-to-code generator,
to the user before it is built. Also noted, small: per-shape fast paths in
the runtime (a list or product of fixnums) would help in the cache, not
the misses.

**Design** (2026-12-02, the user's: "All of what you said sounds good";
for review, not begun).

Measured first, Heist's `hashcons-eqtable-big.fx` (as `mapping`) against
`hashcons-by-hand-big.fx` on 5926600e: 0.54 s and 0.27 s. Where the 0.54
goes (`perf`): `Plan::hash` 14%, `find` (the index and entries, the
misses) 12%, the call-out itself 11% (a `memcpy` its hottest
instruction), `Plan::same` 11%, the program's own code 10%,
`collection_due` (asked at every call-out) 4%. So about half is the plan
walked and the call made, which in-line code does not pay; the misses it
pays as casing's code does.

1. **Made once per front end, as FX-26.** For each key description a
   program's sites need, the front end makes procedures in FX-26 (a
   probe and a compare, `%mapping-probe:n`), and each compiler makes a
   site's call to them in place of the primitive's. Not instruction
   sequences in each of five compilers: generated source is compiled
   like any code, so every machine gets it, the inliner (§326, 1) may put
   it in line, and the generators are two (the Rust front end and
   FX-26's) where the alternative is five. **Corrected** (the same day,
   before it was begun): not checked as a program's code is. A probe
   takes apart keys of the program's types, abstract ones among them
   (`#:identity-via-rep`), so it is internal code over unchecked
   accessors, trusted as the runtime is; and code made after checking,
   compiled with the program and kept in its `.fasl`, is a mechanism not
   yet had. To the user again before it is built. Which description a site
   has is a checker fact, as `equal?`'s kind is (`EqualAs`): the key type
   synthesized at instantiation, `None` where it is generic, a site whose
   two checks disagree generic. Generic code keeps the runtime call.
2. **What is trusted.** A few internal primitives read the table, each
   bounds-checked and in line: a field of the bloblet, an index slot (a
   word since step 2: an entry's number and its kept hash), an entry's
   words, a symbol's kept hash (field 1). One cast is
   trusted: an entry's key is a `K`. It holds because `mapping` is opaque
   and only the table's own operations write it. That is one stated
   invariant, not a check per lookup.
3. **One hash, two implementations, the runtime's changed to suit.**
   The hash becomes 32 bits (the user's, 2026-12-02: change the
   runtime's hash to one cheaper to embed; "a pair of u32's"): each part
   folds in as two `u32` halves, FNV-style (`xor`, then multiply by
   16777619), with one `fmix32` (MurmurHash3's finalizer) at the end of
   the key, where SplitMix64 now mixes at every part. Every constant fits
   a fixnum and every value is a `u32`, so the generated code never makes
   a bignum, boxed or not. An index slot's entry number is 32 bits, so no
   table outgrows a 32-bit hash. Measured in FX-26, 3,000,000 lists of three made and
   hashed: 0.07 s with no hash, 0.11 s with SplitMix64 in `u64` (written
   in the shape that stays raw), 0.11 s with the `u32` hash. The same
   speed, without depending on item 4. The generated hash is the
   runtime's, bit for bit: a description's parts in the order
   `Plan::hash` takes them, a fixnum by its value, a bignum part or a
   string by a call to the runtime (no collection, off the hot path). A new
   primitive, `%eqtable-hash`, gives the runtime's hash of a key. A test
   compares the two for every shape on every machine (lists, products,
   sums, nesting, symbols, negative ints, bignums, chars). The layout
   (field numbers, three words an entry, a slot's word, `home`, linear
   probing) moves from `eqtable.rs`'s constants to `layout.rs` and
   `layout.fx`, where both read it.
4. **Two things found while measuring** (separate commits, worth
   having alone, no longer in this one's way since item 3 is `u32`). A
   `u64` in FX-26 is fast only if it stays raw in native registers, and
   today it does not always:
   - `(int->u64 -4658895280553007687)`, a constant past a fixnum, is
     made from a bignum each time it is met: 0.82 s against 0.03 s per
     million in a loop. Fold such a constant at compile time.
   - In a loop, `(let* ((x (int->u64 (if (null? l) 0 (car l)))) (r
     (u64-xor h x)) (z (u64* (u64-xor r (u64-shr r 30)) K))) …)` takes
     0.59 s for 300,000 lists of three. The same with `x` written in
     place, not bound, takes 0.05 s. A value is boxed (a bignum, once
     past 60 bits) each time around. Not yet found where; the `reps`
     pass is the suspect. (Scratch: `style/4-structured-keys/v1.fx`,
     `v3.fx`.)
5. **Scope of the first step.** Descriptions whose hash holds no address
   (`moves` false: ints, chars, booleans, symbols, strings, and products,
   sums and lists of them), so no stamp is read and no rehash is needed
   in line. A description with an identity part keeps the runtime call,
   which covers item 3 of the list above. Later, the stamp check: the
   heap's count of collections read in line.
6. **The operations.** In line: `mapping-ref`, `mapping-has?`, and
   `mapping-lookup`'s `tagcase` (which also writes `LAST_KEY`,
   `LAST_ENTRY` and `LAST_VERSION`, as `entry` does, so that
   `mapping-update!` still finds its entry). Runtime: everything that
   adds, deletes, grows, or walks.
7. **Tests.** The hash test above; each `run/mapping-*.fx` gives the same
   answer with the fact and without it (`FIXPT_NO_PROBE`, as with other
   facts); `register_code.rs` checks that a site with a known key type
   makes no call-out; the debug build asserts after each in-line probe
   that the runtime finds the same entry.
8. **Expected.** The plan's walk and the call-out are gone; the misses
   overlap as in casing's loop. 0.30 to 0.35 s against casing's 0.27 s,
   not measured until built.

Settled since, in conversation (2026-12-02): a probe is the whole loop,
not the first slot in line and the rest a call (simulated: the first slot
settles 76 to 86% of keys found and 52 to 71% of keys absent, and the
loop is a few instructions around the first probe's); one probe
procedure per key type, shared by its sites; the full compare out of
line, since a kept hash almost never matches another key's.

**A second option, offered beside the first, not in its place** (the
user's, 2026-12-02: "a procedural macro that the customer invokes",
"feed the explicit type into the macro", "less magical"): a built-in
form, expanded natively by both front ends (no phase 1, so none of
§326 item 5's start), given the key type written out:
`(define-mapping-ops gates- (listof int acyclic))` binds `gates-ref`,
`gates-has?` and `gates-lookup`, ordinary definitions in the program's
module, each typed over `(mapping T v r)` for any `v` and `r`.
- Checked as any code is: the expansion writes `T` into each binding's
  type, so a call on a table of another key type is a type error; an
  alias of `T` at the call is the same type. What is trusted is item 2's
  primitives, named hygienically, out of the user's reach.
- The macro derives the key's description from the written type, a third
  copy of `keys.rs`'s derivation. So that a disagreement fails loudly, not
  by lookups that miss, the expansion evaluates `(identity-of T)` once,
  at load, and compares it with the description it used.
- No code made after checking: the definitions are the module's,
  compiled, inlined and kept in its `.fasl` as the rest are.
- Not for a named type it cannot see (a product or sum defined elsewhere
  must be written out), a region variable (refused), or an abstract key
  type (`#:identity-via-rep`); `derive` (`docs/research/polytypic.md`)
  would be the way for those.
- Opt-in: plain `mapping-ref` keeps the runtime's speed.

**A third option: keys described by dictionaries, PolyP's way** (the
user's question, 2026-12-02: "is there a way to do this via polytypic
programming, in the sense of polyp"; not begun).
- PolyP proper does not fit. It defines a function by cases on a
  datatype's pattern functor and specializes it to each type. FX-26 lacks
  the second half: a type-case over a type's structure that the
  compilers instantiate, `docs/research/polytypic.md`'s option (c), the
  costliest it weighed (a typing rule in both checkers, effects computed
  from types, instantiation repeated by both compilers). The first half,
  abstracting over a functor, exists now: `polytypic.md` §2.5 F
  (2026-09-29) says FX-26 has no kind `type → type`, which is stale since
  higher kinds were built (2026-10-04; noted there).
- What fits is "Generics for the masses" (`polytypic.md` §2.5 C), by
  `PLAN.md`'s decision 4 (dictionaries and tags over specialization): a
  combinator per type former, written once in FX-26 (`int-key`,
  `symbol-key`, `(list-key k)`, `(product-key k …)`, `(sum-key …)`), each
  making a dictionary of a hash and a compare of its parts'. Either (a) a
  table library in FX-26 over such a dictionary: checked, nothing
  trusted, but a type of its own, not `mapping`; or (b) `(identity-of
  T)` made the dictionary composed by `T`'s structure (`polytypic.md`'s
  `(derived equal T)`): its tables are `mapping`s, so the dictionary's
  hash must be the runtime's, with item 3's cross-test.
- Not known: its speed with nothing specialized. Each part of a key is an
  indirect call of a closure, the knot through a recursive type costs
  `spin` and `(read @globals)`, and the compilers specialize one level, at
  a known lambda; a recursive dictionary unrolled needs a partial
  evaluator.
- Measure first: the combinators and a table laid out as casing's, in
  scratch, Heist's benchmark through `(list-key int-key)`, against
  casing's own (0.27 s) and `mapping` (0.44 s). Near casing's, this
  option needs nothing trusted and no compiler's work; near `mapping` or
  past it, it pays only once the compilers specialize a known dictionary.

**The third option measured** (2026-12-03, the user's choice of it over
options 1 and 2: "measure dictionaries"). In scratch
(`scratchpad/style/dict/`): `kd`, a product of a hash and a compare;
`int-key`, `(list-key d)`; a table library polymorphic in its key, laid
out as casing's (buckets, chains), given a `kd`. Heist's benchmark, 3,000,000
asks of 500,000 lists of three, in order and in a new order each pass,
best of three, all native, each giving casing's answer:

| table                                          | in order | new order |
| ---------------------------------------------- | -------: | --------: |
| casing's own, its hash (`h*31+x`)              | 0.26 s   | 1.00 s    |
| casing's, its hash and compare from a `kd`     | 0.33 s   | 1.08 s    |
| the library, a vector a field                  | 0.31 s   | 1.25 s    |
| the library, an entry's hash, chain and value together | 0.30 s | 1.11 s |
| the same, the runtime's hash (FNV-1a, `fmix32`) | 0.50 s  | 1.26 s    |
| casing's own, the runtime's hash               | 0.42 s   | 1.24 s    |
| `mapping`                                      | 0.41 s   | 1.19 s    |

- A dictionary costs 0.07 to 0.08 s here, in either order; the hash
  through it, alone, 0.12 s against 0.11 s in line: the indirect calls are
  cheap, and nothing is boxed (`u32`s cross them raw).
- **The gap to casing is its hash, not the call or the plan.** `h*31+x`
  sends consecutive keys to neighbouring buckets, and the benchmark asks
  consecutive keys: locality a mixing hash gives up. Casing's own table
  with the runtime's hash is `mapping`'s speed. So `mapping` is already at
  par with code written by hand with the same hash, and §325's expected
  gain (0.30 to 0.35 s) was measured against a hash `mapping` should not
  take (clustered keys under linear probing).
- So option 3 buys no speed: with a hash as good as `mapping`'s, a library
  over a dictionary is `mapping`'s speed or a little slower, and a type of
  its own. Options 1 and 2 could still take off what instructions the
  plan's walk and the call-out cost, but on this benchmark the misses are
  most of it; not worth their mechanism until a benchmark shows it.
- Heist's `kit/tables.fx` (`htable`, the user's pointer, 2026-12-03) is
  this option already: generic in key, value, effect and region, its hash
  and compare kept in the table, casing's layout and hash. On a copy:
  0.30 s in order, 1.19 to 1.22 s in a new order; `mapping` 0.42 s and
  1.22 s beside it. Its header's "0.43 s against 0.27 s" was its hash's
  locality, before step 2. (A difference first seen between starting at
  16 places and at 1024 was a suite running beside the timings: none.)

**Step 1, done** (2026-12-02): the runtime's hash is item 3's, 32 bits;
image version 15. Heist's benchmark 0.54 s to 0.51 s.

**Step 2, done** (2026-12-02, the user's: option C first, measured, with
an index slot keeping its hash: "Okay go with that"). Cuckoo hashing was
considered (the user's question) and not chosen: simulated with these
keys, a lookup by linear probing touches 1.03 index lines (16 slots to a
line), cuckoo's 1.29, and an absent key's always 2, where linear
probing's 1.08; what linear probing wasted was reading an entry for each
slot passed, to compare its kept hash. Done (`eqtable.rs`):
- an index slot is a word, its entry's number and its kept hash, so a
  probe reads only the entry whose hash is the key's (image version 16);
- a list of values compared whole by value, and a product of them, are
  hashed and compared by loops of their own (`Shape`), the plan looked at
  once a lookup; the same hash and answer, checked in a debug build.
Measured, best of six interleaved, Heist's benchmark (3,000,000 asks of
500,000 lists of three), asked in order and in a new order each pass:
0.54 s and 1.36 s on step 1's build, run beside it, 0.44 s and 1.20 s
after; casing's own, 0.27 s and 1.05 s. Tried and not kept: the
call-out's copy of its operands made a fixed eight words, not a call of
`memcpy` (no change). Not done: lookups by the call-out with no
collection check (§328).

Found: `tagcase` on `mapping-lookup` is slower than `mapping-ref`
(0.63 s against 0.44 s, the same benchmark). It calls out twice a lookup
(`%fx26-mapping-entry`, then `%fx26-mapping-entry-tag`), the second
interning `#:some` or `#:none` each time (`intern_text`, the names'
`find_hashed`: some 7%), and `entry` stores the key it found in the table
each time (`LAST_KEY`, for `mapping-update!`), a young key written into
an old table. Open: the tag tested in line against `ABSENT`, with no
call; the found key kept only where `mapping-update!` will read it.

**Step 3, done** (2026-12-02, the user's: the plan made by the
compilers, "Go with compiler side plan", then a datum, "(c)"): `eqv?`'s
witness made its plan as the code is compiled, a datum `(BYTES TAGS
DESCRIPTION)` (`%keys-plan`, `eqtable::plan_of`, which gives back
anything not a description, the name being standard), so that no call
compiles it and a body the FX-26 compiler inlines keeps it. Which
witness is `eqv?`'s is the checkers' fact, `n-eqv-plan` (`eqv_plans`):
`(identity-of T)`'s is a value a program may show
(`run/eqtable-keys.fx` prints one), so it stays its description, the
same on every machine and the evaluator. `eqv?` of two lists of three ints, 3,000,000 times: 0.70 s to 0.24 s,
in a helper inlined too. Tables still compile their own plan, once each.
The design space this sits in (the user's: "this sounds like polytypic
programming"): `docs/research/key-descriptions.md`. Tests:
`eqtable.rs`'s `a_plan_compares_as_its_description_does`.

Also seen, not part of this: the call-out's own cost (11% here, with a
`memcpy` at its top) is paid by every primitive called from native code.
Worth a look on its own.

## 326. Heist's `docs/requests/fixpt-style-costs.md`: where the better-styled program is the slower one (2026-11-30; the user's: review it, then "Go ahead")

Five measurements of Heist's (against 799d0ed5), re-run here at 4fbd1a81
on a copy (Heist's `run.sh` deletes and writes `.fasl`s in its own tree):
1. **A module file's small procedures cost a call each** (0.45 s against
   0.84 s, 300,000,000 calls). Not `define*`: a program's procedures by
   `define*` are as fast as by `define`, and a module's by `define` as
   slow. The inliner, in both compilers, takes top-level definitions; a
   module file is one `module` expression, its members a `letrec*`'s
   slots. The user's (2026-11-30, "Go ahead", after asking whether it
   would do the guard top-level inlining does: no, a member is never
   redefined; and that it follow re-export and import chains), in stages:
   - **Stage 1, done (2026-11-30):** a member called by another, inlined
     unguarded, where it is a small lambda naming only globals and
     standard operations; the calls found by where they are, a name bound
     on the way hiding the member. `within-module.fx` 0.83 s to 0.44 s
     (`docs/performance.md`, "A module's members inlined").
   - **Stage 2, at program top level, done (2026-12-01; the user's
     choice (b), a `.fasl` keeping its members):** a re-export `(define f
     (with m f))` (or `(import m f)`) of a module's small member inlined
     behind `f`'s guard, `m` a `module`, a name for one, or a
     `load-module`: members found from the module's tree (stage 1's
     test), `(define m g)` keeping `g`'s; noted on the native
     convention's definitions too (`compile-note-defined!`, which `fixpt
     run` takes); and a module file's `.fasl` keeping its small members
     as text read back to the same tree (`fasl_inline.rs`), its load
     binding them as `%fasl-inlines`, which the compiler keeps
     (`compile-note-loaded!`). `across-modules.fx` 0.83 s to 0.46 s from
     source, 0.44 s from its `.fasl` (`docs/performance.md`, "A loaded
     file's members inlined through re-exports"). Not done: the `.fasl`
     keeps only a few forms (literals, calls, `if`, `let`, `begin`,
     `extract`, `the`).
   - **Stage 2 in a module file, done (2026-12-02):** a file importing
     another's member and calling it, inlined behind a guard on the
     load's hidden global (a program may define a `%shared:` name again);
     and a body that loops as `this` (a module's member, a `letrec`'s) may
     have a fast version, its guards at its start. The same loop in a
     module file 0.82 s to 0.49 s (`docs/performance.md`, "A file's
     members inlined in another module file").
   - **Stage 3:** members naming other members, those references read
     through the slot that holds the module. Measured first (2026-12-02,
     the user's): of the members compiled, those small and not calling
     themselves that name only other members, Heist's programs 0 of 7,
     Kayak's own code (`kc`, `stage`, `kfx`) 14 (most in small tests), our
     front end 410 of 6859 (501 inlined now; 5765 too big). Not built: a
     count of the calls into those 410 from outside their modules, while
     the checker runs, would decide.
2. **A quoted symbol in a test**: misdiagnosed. The benchmark's chain calls
   `(string->symbol "=")` (and `"+"`, `"*"`, `"/"`) at each test it
   reaches; those four hoisted, the quotes left, 0.10 s, as fast as ints
   (0.63 s before). A quote is a constant (`quote_value`); `'=` reads.
   For Heist to correct. Then (2026-12-02, the user's: code generators
   write it) every compiler makes `(string->symbol "name")` of a literal
   as the quote `'name` (`cellular::symbol_literal`, `c-symbol-literal`,
   the register compilers' and the lowering's): `b-dispatch-symbol.fx`
   0.61 s to 0.11 s, as the hoisted one (`programs/run/string-symbol.fx`;
   `register_code.rs`'s `a_literal_strings_symbol_is_its_quote`). 41 such
   calls in Kayak's code, 137 in Heist's tree. Not done (the user's: not
   for now): the number parses on a literal (`parse-nat`, pure, a fixnum,
   exact to fold; `parse-number` and `string->f64`, whose list is fresh at
   a region that may be written, the parse alone, or the whole a constant
   where the checker instantiated the region frozen); neither Kayak nor
   Heist calls one on a literal.
3. **`equal?` of two symbols**: done (2026-11-30). `structural` set up a
   work stack and cycle classes before it looked, and `datum_atoms` looked
   for numbers and contents of two symbols. Now two atoms are compared at
   once, an immediate or a symbol unequal to any other value at once, and
   the classes kept only after 64 pairs of compounds (which changes no
   answer: they only add assumptions of equality). `dispatch-by-match.fx`
   0.98 s to 0.51 s; the symbols-first library 0.35 s, the rest the call
   out of native code. Then (2026-12-02) `(equal? x 'sym)` compiled as
   `eq?` by every compiler (exact: a quoted symbol is equal only to
   itself, and is one object; `cellular::run_as`, `c-run-as`, the
   lowering's `App`): 0.51 s to 0.26 s, faster than the symbols-first
   library (`programs/run/equal-symbol.fx`; `register_code.rs`'s
   `equal_of_a_quoted_symbol_is_eq`). Then (2026-12-02, the user's: "do
   that") by its operands' types, in both checkers (`NodeFacts::equal_as`,
   `k-note-equal`; to the FX-26 compiler `n-equal`): `eq?` where one's
   values are all atoms equal to themselves alone (`symbol`, `bool`,
   `char`, `unit`, `i8` to `u32`, `nil`, `false`, unions of them), and a
   literal integer, character, boolean or unit; `=` of two `int`s;
   `string=?`, `utf8=?`, `bytevector=?` of two of those. What two checks
   of one call find otherwise (an `allof`'s members, a split) makes it
   `equal?`, never an error. `equal?` of two `int`s 1.12 s to 0.07 s, of
   two strings 3.57 s to 0.21 s (`docs/performance.md`); and the runtime's
   `equal?` compares strings a word at a time (3.6 s to 1.95 s where it
   is still called). `programs/run/equal-kinds.fx` (every machine:
   `equal.rs`), `register_code.rs`'s `equal_runs_as_its_operands_types_say`.
   Then (2026-12-02, the user's "Okay" to generalizing it) `eqv?` by its
   witness's description (`Checker::eqv_as`, `k-note-eqv`, the same
   `n-equal` fact; `run_as` and `c-run-args` leave the witness out): by
   identity, `eq?`; by value, `eq?` of atoms and `=` of integers; contents,
   `string=?`, `utf8=?`, `bytevector=?`; else itself. A certificate's
   `string=?` of a call checked as `eqv?` takes both regions from its type
   (`eqv_run_inst`). A loop of 20,000,000: of `int`s 1.03 s to 0.08 s, of
   strings 3.1 s to 0.23 s; and the runtime's key comparison, which tables
   and `eqv-by?` call, compares strings a word at a time and bytevectors as
   slices (3.1 s to 1.25 s). `programs/run/eqv-kinds.fx` (`equal.rs`),
   `register_code.rs`'s `eqv_runs_as_its_witness_says`.
   Open: of a string and a wider type (a datum), the string's comparison
   behind a test of the other's tag; an `f64`'s by its bits (not `f64=`,
   which is numeric: `0.0` and `-0.0`, NaN); a constant string's length
   tested in line first.
4. **A table keyed by a list of ints**: out of date. Ported to `mapping`,
   0.51 s against casing's 0.26 s (their 1.69 s); the rest is §325.
5. **A procedural macro at start**: +18.7 ms with `.fasl`s, +156 ms from
   source, as reported. Profiled (2026-12-02, the user's: "Profile
   procedural macro startup now"; Heist's `er-drv.fx`, a file defining one
   `er-macro-transformer` and using it nowhere): from a `.fasl`, the
   main session's phase-1 namespace (~13 ms: `make-session-compiler`, a
   whole front end made again, ~6; its checker begun in the standard
   environment, ~7; the prelude, ~6, by an instrumented build) and the
   transformer (~3). From source, ~112 ms more: the Rust checker,
   checking the loaded file inside a lending of the heap, defines the
   transformer in the transformers' session (`macros/procedural.rs`), a
   session of its own: its front end's cellular image loaded again (~64
   ms: a second heap is not at `FIXED_BASE`, so the image is copied and
   every reference moved, not spliced in place), its namespaces (~26 ms),
   and at exit its heap unmapped (~14 ms; forgetting it instead only
   moved that into the kernel's unmapping at exit: no gain, so not kept).
   Done: that session made a namespace and let it go as it started
   (`phase1()…end`), only to have its front end loaded and the standard
   environment read; now `phase1_ready`, ~9 ms. Then (the user's: "Go
   ahead with option A") a namespace made ahead: made where the native
   front end's image is saved, kept in it (`(front-end . mode)`, the
   root's last), read back into `%phase1:ready`, and the first namespace a
   session makes, under the same mode, is it, once (`Phase1::made_at`,
   `take_ready`; `tests/phase1.rs`'s
   `the_first_namespace_is_the_one_made_ahead_and_the_next_is_made`).
   Exact: a namespace sees nothing of phase 0, and this one was made of the
   image's own front end, standard environment and prelude. Not taken
   inside a call-out from native code, where none could be made (its front
   end is native, §312): there a transformer runs apart, as before (the
   suite's `procedural_macros_where_staging_runs` caught it taken there). The image
   81.2 MB to 85.1 MB. Both sessions take one: the transformers' session
   loads the native image too, copied (not, as said above, the cellular
   one). `er-drv.fx` from a `.fasl` 57 ms to 42 ms (a program with no macro,
   38 ms), from source 182 ms to 153 ms. Open, each a design for the user:
   the transformers' session's load of the image, copied because a second
   heap is not at `FIXED_BASE` (~74 ms: a second fixed base, or the
   transformers in the main session's heap, ~112 ms in all).

## 327. kayak's `docs/requests/fixpt-icell-flush.md`: I-cell writes seen late, and `(flush)` (2026-12-01; the user's: "All your choices sound good")

kayak's runtime (M:N, a heap per worker) would move an I-cell's value into
the shared heap at a collection, not at the write. Done (2026-12-01):
`docs/fx26.md`, "When a write is seen: `flush`".
1. **Late visibility**, accepted, with what kayak's wording lacked: at a
   top-level form's end and before a deadlock, flush and run what woke
   until nothing changes; a writer's writes seen within a bounded time.
2. **A cell written twice**: not "either writer" (a failure in a
   `spawn-monitored` process is seen, so which fails is observable, and
   two tasks could see two values). The writer whose value is not kept
   fails, by its next flush; every reader sees the value kept. Fixpt's
   eager error at the second `icell-put!` is within it.
3. **`flush`**: a standard procedure, `(subr flush () unit)` (not a form,
   as kayak asked: the user's, 2026-12-01; it needs nothing of the
   scheduler), its effect a new atom `flush` (no region, never masked,
   harmless to `par`, allowed in `race`, `attempt` and processes;
   `Atom::Flush`, `a-flush`, ordered after `gensym`). `%fx26-flush`, a
   no-op under Fixpt's scheduler. Not extended to `send`.

## 328. `mapping-ref` takes three operands; the call-out that skips the collection check takes one or two (the user's, 2026-12-02, filed)

Register code calls a primitive that never collects
(`fixpt_runtime::never_collects`) by `prim1`, `prim2` and `prim2imm`, or
`prim3imm` when the third operand is a constant: the registers kept
around the call, no frames walked, no `collection_due` at the call-out.
`%fx26-eqtable-ref` (`mapping-ref`) and `%fx26-eqtable-set!` take three
operands, so they go by the general `prim` call-out. Heist's
`hashcons-eqtable-big.fx` (as `mapping`) pays `collection_due` there,
3 to 5% of the run, and part of the call-out's 11%. What a path for
three would gain is not measured.

What it takes: a `prim3` in register code (the Rust compiler and the one
written in FX-26) and in every native machine (direct, on arm64 and
x64; the cellular machines); then those two in `never_collects`, which
`-set!` may join, since allocation never collects. Measure first.
`mapping-lookup` (`%fx26-mapping-entry`, of two) cannot stand in for that
measurement: its path is slower for reasons of its own (§325, step 2).

**Tabled (2026-12-04, the user's: "Table the callout experiment").** A
cheaper step, tried and not measured: the call-out (`direct.rs`,
`callout`) treating a general `Prim` call of a primitive that never
collects as quiet, so no `collection_due` (a table by number,
`never_collects_at`), with `%fx26-eqtable-ref` and `-set!` in
`never_collects` (a rehash allocates, which never collects). The code
`gate!` gets is byte for byte the same. Heist's `hashcons-eqtable-big.fx`
(0.42-0.43 s on e30af6fc) has the call-out at 11% of a run: its
`collection_due` (3.5% more), calls into `fixpt-heap` not inlined
(`collection_due`, `live_regions`), the arguments copied in, the
primitive's call. The one timing taken of it (0.54 s) was on a machine at
load 4 to 47 (kayak's tests, a `rustc`), the same instructions in 25%
more cycles: not believed. Time again quiet before and after.

## 329. Heist's `docs/requests/fixpt-mapping-in-dump.md`: a mapping by identity in a heap dump (2026-12-02, reported to the user)

Two faults of a mapping by identity, a global of a dumped program
(`fixpt dump`, `fixpt resume`). Both reproduced on bd090a49; both fixed.
1. **The first write after a resume, a segmentation fault.** A dump
   (`Heap::image_split_static`) put an object in the image's immutable
   half, mapped read-only where it is resumed, if its kind may not have a
   reference written in it (`layout::settable`): the collector's question.
   A string's characters and a bytevector's bytes may be written all the
   same, and a mapping's index is a bytevector. Not the table's alone: a
   program's own string (`string-set!`) or bytevector
   (`bytevector-u8-set!`) at a region faulted alike. Heist's patch (its
   F10) made the index another kind; here the rule is mended instead: an
   object goes to the immutable half only if neither its fields nor its
   suffix may be written (`layout::suffix_written`, a frozen suffix
   aside).
2. **A key set before the dump not found after it.** A table hashed by
   address knew its hashes stale by a stamp, the heap's count of
   collections; an image loaded or spliced, and a graph copied between
   heaps (as `dump` makes the heap it writes), move every object and
   counted nothing. Now `Heap::move_count`: the collections, and past the
   source's count at each image loaded or spliced and each graph copied;
   an image carries its heap's (version 17). No stamp in an image is then
   current where it is loaded, and a table rehashes on its first use.
   `intern_datum`'s table, stamped alike, had the same fault, unreported.
   `collections()` is as it was, for what reports it.
Tests: `dumps.rs`, `what_a_dump_keeps_is_written_and_found_after_a_resume`
(`programs/dump/written-after.fx`, `found-after.fx`): each run, dumped,
resumed, 0.

## 330. `target/debug` grows without bound (the user's, 2026-12-02, filed)

Measured 2026-12-02: `target/debug` 166 GB, of `target`'s 434 GB:
`deps` 122 GB (17,989 files, 1,599 test executables), `incremental`
35 GB (2,100 sessions, some 35 a crate), `examples` 3.4 GB. Cargo never
deletes what a build superseded: a test binary's name carries a hash of
how it is built (its dependencies, features such as `gc-stress`, flags),
so a dependency added to a crate names every binary that depends on it
anew, and the old one stays. `modules`'s test binary has copies from
2026-10-10 to 2026-12-02, about two every few days; `fixpt`'s, 30
(4.7 GB). Each is large because the dev profile keeps full debug
information (`debuginfo=2`). `target/release` is 7.4 GB.
- To reclaim: `target/debug` removed and built again (minutes, once), or
  pruned by age (`cargo-sweep`, not installed, or `find` by mtime).
- To slow it: the test profile's debug information `line-tables-only`
  (backtraces keep their lines; a debugger sees fewer variables): the
  user's call.
- Not this: `target/tmp`, which tests' scratch directories filled
  (258 GB, cleared the same day), a leak in the tests themselves, fixed.

## 331. Heist's `docs/requests/fixpt-inlined-member-extract.md`: a module's member that reads a field, inlined, cost its caller its native code (2026-12-02, reported to the user)

A module file's member `(lambda (t) (extract t #:count))`, imported by a
program and inlined there (§326, stage 2), left `main` with no register
code, so it ran as cellular code, and `fixpt run` said so on standard
output. Reproduced on b5226f6e, from source and from the file's `.fasl`.
- **Cause.** An inlined body's `extract` needs its field, a check's fact,
  resolved (`c-resolve-extracts`); a top-level procedure's is resolved
  as it is kept. A module's members were resolved only when a re-export
  of them was noted, in the importing program's form, whose facts hold
  nothing of the module's. Now `c-keep-members!` resolves them as it
  keeps them, while the module's form is the one compiled. For a module
  file read from its `.fasl`, the driver checked the kept members but
  gave the compiler only the trees: `check_only_noting` now passes the
  check's facts and numbering too, and `compile-note-loaded!` takes them
  first (`c-set-facts!`), as `compile-checked` does.
- **The note's stream.** `fixpt run` writes a form's notes, the lines
  that begin `; ` (cellular code, a file compiled, a name defined
  again), to standard error, and a top-level value to standard output
  (`print_run`); the REPL shows both, inline, as before. `fasl.rs`'s
  tests that read `; compiled …` of a run read it there.
Test: `fasl.rs`, `an_imported_member_that_reads_a_field_keeps_its_caller_native`
(`fixpt-cli/tests/programs/member-extract/`): from source and from the
`.fasl`, no note, nothing on standard output.


## 332. kayak's `docs/requests/fixpt-icell-sendable.md`: every I-cell of what may cross, and a procedure reading a global that may not is not transmissible (2026-12-02, the user's decisions)

kayak will run processes on several workers, each with a heap of its own,
cells and mailboxes in a heap they share. With a cell that never crosses
free to hold an array, that heap would hold objects written again, and
need a barrier on every store into them.
- **Every I-cell holds what is transmissible.** `make-icell` and
  `rmake-icell` bind `t` as `sendable` (both checkers' standard types).
  The scheduler's own cells, of anything (`par`, `race`, `attempt`,
  `attempt-within`), and the evaluator's, are
  `%processes:make-local-icell`'s, built in only (lowered as
  `make-icell` is).
- **A global's binding read crosses only if the global may** (kayak's
  question 3, the user's rule: "a procedure that reads a non-sendable
  global is also not sendable"). `(read (globals g))` is a crossing atom
  only if `g`'s binding (the global's, under any local of its name) holds
  what is transmissible; `(read @globals)`, any global's, never (the user:
  variants of `@globals` restricted to sendable globals, "fine to start
  without"). Before, a process reached a global array through a global
  procedure, took its length, moved it into a cell (probes, 2026-12-02).
- **A global not yet defined is relied on, not refused** (the user's:
  "Deferring the static check to the end of the definitions that form the
  cycle", lest code be refused "because some of its obligations were not
  yet evaluatable"). A check that reads `(globals g)` records `g`
  (`relied`, `k-relied`); each `define`, `define*` or `define-rec` of a
  relied-on global, then or later, must be transmissible, else an error
  at it (`relied_defined`, `k-relied-defined`). So `run/icells.fx`'s knot
  checks, and a global redefined is held to what it was relied on for.
  Put back with a refused form (`keep`/`put_back`; `check-try`, stages).
- **Measured** (`fixpt check` over our and kayak's snapshot's 3,664 test
  programs, before and after): two refused, both kayak's, both the ones
  its request named (`kc/tasks/icell-kinds.fx`,
  `kc/heap/tasks-shared-writes-large.fx`); none else; none accepted anew.
  The same sweep found `fixpt check` panicking on `datumof` (11b93cca).
- Not yet: a `define-syscall`'s definitions are not checked against the
  relied-on globals in the Rust checker (the FX-26 checker's go through
  `k-defining`), so a syscall named like a relied-on global would make
  the two disagree; a syscall's procedure is transmissible, so neither
  would refuse.
Tests: `processes/reads-array-global.fx`, `reads-any-global.fx`,
`reads-int-global.fx`, `icell-array.fx`, `relied-defined-later.fx`,
`relied-redefined.fx`; `run/icells.fx`. `docs/fx26.md`, "What a process
may hold".

## 333. kayak's `docs/requests/fixpt-sched-workers.md`: a spawn's task offered to a runtime with workers, and what a worker's loop calls (2026-12-02, the user's: "Go ahead with it")

kayak's runtime goes M:N, each worker a heap and a `%sched` state of its
own, and compiles `processes.fx` unchanged. Added, nothing changed of
what a program means:
- **`placed?`** (`%sched`'s operation 56, `sched::op::PLACE`): a spawn
  offers the runtime the process's task (`process-task`) and its
  monitor's handler (`#f` for `spawn-process`) before forking it; taken,
  nothing is forked here. Fixpt's runtime answers `#f`. The handler is
  made where the process is spawned and stays there (kayak's question 2:
  `on-fail` is not checked transmissible, and need not be).
- **`%adopt`** `(subr any (thunk (oneof false handler)) unit)`: a task
  forked as the spawn would have (`fork`, or `fork-group` with the
  handler), nothing run.
- **`%turn`**: the deadlines due fired (30), the queue drained, then at
  most one parked task run (`pop-any`), as `preempt` runs one for the
  first task. kayak asked for 30 then `drain`; `drain` runs no parked
  task, so a process preempted as it spins would never have run again on
  a worker that only turns (the user and kayak agreed, 2026-12-02).
Test: `processes/worker-adopt-turn.fx` (every machine). Not tested: a
parked task run by `%turn` (preemption is by time). `docs/fx26.md`, "A
runtime with workers".

## 334. kayak's `docs/requests/fixpt-sched-monitored.md`: a placed monitored process's failure relayed to where it was spawned (2026-12-03, the user's: "Go ahead")

On §333's hooks; nothing of what a program means changes.
- **`%adopt`** now `(subr any (thunk bool) unit)`: told whether the
  process is monitored, not given its handler, which stays where it was
  spawned. A monitored one is forked in a group whose handler hands the
  failure's message to the runtime (`%sched`'s operation 57,
  `sched::op::RELAY`).
- **`relayed`**: a failure the runtime brought back (58, `TAKE_RELAYED`:
  `(message . handler)` or `#f`) handled as `run-task` handles one
  (`handle-failure`, which `run-task` now calls too: the handler, then
  `reap`), with preemption held off around it (29), as in `run-task`
  (Fixpt's change to kayak's draft). Called once a round in `main-wait`,
  after operation 30, and in `%turn`. Not in `preempt` (kayak's question
  2): FX-26 leaves when a monitor's message arrives to the schedule.
- **Fixpt's runtime**: `TAKE_RELAYED` answers `#f`; `RELAY` fails ("a
  failure relayed, and no worker to take it"), since it places nothing
  (Fixpt's change: a fault, not a failure dropped).
- **Asked of kayak's runtime**: a worker waiting in `main-wait` (operation
  21, when nothing can run) must count a failure relayed to it as
  something to wait for, or a supervisor that waits for its `on-fail`
  message is reported deadlocked.
Tests: `processes/worker-adopt-turn.fx` (a monitored adoption that does
not fail), `processes/worker-adopt-relay.fx` (one that fails reaches
`RELAY`), every machine. Not run here: the way between two workers, which
is kayak's. `docs/fx26.md`, "A runtime with workers".

## 335. Heist's `docs/fx26-surprises.md` reviewed: what is Fixpt's (the user's, 2026-12-03: "Yes" to filing it)

Every refusal its open entries quote was run again on 4372677f, from
copies in scratch: each as quoted (7's `e6b-fused`, 43's `mods/v5` and
44's bare `if` in other words), nothing newly accepted. Fixpt's, none
filed before:
1. **Entry 49, second half: a `.fasl` that depends on whether its
   dependencies' `.fasl`s were current.** After edits to kit, Heist's
   compile without `--force` left vault "`main` runs as cellular code"
   and four tests timing out; `--force` twice, the sources the same, all
   pass. A stale build taken without a word is a correctness matter.
   **Settled (2026-12-03): §331's fault, fixed, not the `.fasl`s.** On
   copies of kit, front and vault, `vault.fx -- --outline` of an empty
   world: on b92fccc7 (built from `git archive` in scratch) `main` runs
   as cellular code ("`main` makes a closure of `main/serve@33657` has
   no register code", Heist's words) every way: every `.fasl` fresh,
   kit's alone made again after a change (front's then stale, loaded
   from source), front's made while kit's were stale, and with no
   `.fasl` at all (`FIXPT_NO_FASL`). On 4372677f, no note in any of the
   four, and each stale `.fasl` is said and its source loaded. So
   freshness never mattered; it was entry 48's fault (§331, b7396c3a),
   met in a bigger program. Nothing to do.
2. **Entry 30: a module file loaded at phase 0, refused at phase 1**
   when a macro of a file it imports names a standard procedure (`null?`
   "is neither a value the file defines nor a standard binding"). Every
   Heist module file imports `kit/macros.fx`, so none loads at phase 1.
   Repro `heist/docs/fx26-surprises/phase1-macro/`. **Done (2026-12-03).**
   Phase 1's front end (`Phase1::build_at`, the namespace made now or
   ahead for the image) was never told the standard names
   (`standard-names!`), as a stage session's is (`sessions26::E_NAMES`),
   so its expander took no name for standard. Now told, from one list
   made once (`syn::standard_names`: every checker's standard environment
   is the same). The list was also handed to the parser through a
   thread-local set for the next text and taken by it; now every text is
   told it, and nothing is set. Test `procedural/for-syntax-load-macro.fx`.
   Heist's own use (alibi's reader run by a transformer) now meets the
   next rule, as the entry foresaw: a transformer writes no state.
3. **Entry 43: a bundle of modules through a file with parameters**:
   typed, then "`high` gives no value `all`" at its first use. Repro
   `heist/docs/survey-fx26-features/ratfink/mods/main2.fx`. **Done
   (2026-12-03).** The Rust expander noted a template's or a path's
   `with` (`Macros::projections`, and `with_uses`) by its `Span`; a module
   file with parameters is read on the side, its spans file 0's as the
   program's are, so `e.fx`'s `high::all` and `main2.fx`'s `m-e::four`,
   both at characters 132 to 141, were one key, and the file's overwrote
   the program's. Now keyed by the expander's place (`At`, its text's base
   and all), and moved to the `with` as it is parsed
   (`WithTables::projected`, `macro_uses`, by `ExpId`); the FX-26
   expander's were by place already. Test `modules/side-text-paths.fx`
   (refused on b92fccc7). `mods/v5`'s refusal, an `include` of a module the
   file defines, is the rule the entry says, not this.
   Found on the way: the program runners did not see a regression of the
   Rust checker's projection refusal (`modules/colons-missing.fx` passed
   while `fixpt eval` let it through): the FX-26 checker's refusal
   matched. Not looked at further.
4. **Entry 50: an effect named through a module parameter** is left a
   variable in another file's type. Repro
   `heist/docs/fx26-surprises/effect-alias-through-parameter/user.fx`
   (`fixpt check --module`). **Done (2026-12-03).** A description is read
   without its kind known (`parse_d`); a module's effect name came as a
   type, `(select %include ef)`, or resolved, a function of no parameters
   to the effect, and where a parameter of kind effect took it, it fitted
   no kind: `holder`'s `e` left unbound, a `proj` refused. Now taken as
   the effect wherever a binder of kind effect takes it:
   `Checker::d_as_kind` (in `apply_fun`, `proj`, `load-moduleof`'s
   `type_made`), `k-desc-as-kind` in `k-apply-fun` and `k-proj-effect` in
   `k-proj-map`. A select read so is resolved as an effect, refused unless
   the module gives one. The cell verifier instantiates a `proj` itself,
   from its descriptions as written, where a module file's `%include`
   no longer resolves them: the checker now keeps them as it took them
   (`NodeFacts::proj_args`, a member's too), which the compiler gives
   `%proj` (`Fact::ProjArgs`); the verifier's maps take each by its
   binder's kind too. Test `modules/effect-through-parameter.fx` (a
   type's parameter and a `proj`'s; refused on b92fccc7; every word
   verified).
5. **Entry 37: a macro imported without a mark its patterns use** is
   taken and matches nothing, at run time. With §323.
6. **Entry 51: `flatarrayof` is slower than `(arrayof int)`.** Heist's
   loop (50,000,000 writes and reads, best of three, start included):
   `(arrayof int)` 0.38 s, `flatarrayof i32` 0.48, `i64` 0.53,
   `blobref-index` 0.64 (4 KB; at 16 MB 0.43, 0.49, 0.55, 0.66). It is
   what the entry asks for, missed by Heist; it should be at an array's
   cost. Scratch `flat51/`. **Cause (2026-12-03):** every access works
   out the element type at run time (`native-direct-x64-flat.fx`,
   `df-flat-element`, `df-flat-ref`, `df-store-by`): the layout read,
   three compares to size the bounds check, then up to five more to
   choose the load or store. At a site whose type says the element (most),
   one load would do. Wants the compilers to give the native code the
   element type at the site (a primitive per type, or an operand), in
   every machine: a design, to discuss. **Done (2026-12-03; the user's:
   "try an extra operand"; reads 30% of the gap, writes 70%, and a write's
   four operands fit no form: "We can live with a four operand
   dispatcher").** A register-code operation `prim4imm` (`RESULT := p(RESULT,
   x, REGj, REGk)`), and two primitives, last: `%fx26-flatarray-ref-at`
   (array, layout, index; by `prim3imm`) and `%fx26-flatarray-set-at!`
   (array, layout, index, value; by `prim4imm`), the layout a hint to the
   runtime. Both checkers note the layout of a read or write whose element
   is an integer known at the call (`note_flat_at`, `k-note-flat-at`,
   `Datum::Layout` at the call; `f64` and `f32` keep their raw path); both
   register-code compilers give it (`r_prim4`, `r-prim4`, `r-flat-at?`).
   Natively, one compare of the array's layout against the constant, the
   bounds by its width, the access (`flat_element_at`, `flat_ref_at`,
   `flat_set_at`, and FX-26's `df-`/`adf-` copies, the same bytes, pieces
   compared by the oracles); the cellular convention's backends call it
   out with no collection (`pure_call4`, `rg-pure-call4`, `ar-pure-call4`).
   Heist's loop, native: reads 0.230 s (array 0.252), writes 0.289 (0.301),
   both 0.336 (0.349; before, 0.48). `i64` 0.420: its conversions, not
   looked at. Test `native/flat-int-layouts.fx` (every layout, a bignum
   past a fixnum each way, every machine). arm64 not run here: its pieces
   compared byte for byte with Rust's on x86_64 only.
   **`i64` (2026-12-03; the user's: "Look into the i64 stuff"):** each
   iteration boxed and unboxed the same number twice over (`int->i64`'s
   raw value boxed for the write, which unboxed it; the read's boxed
   element unboxed by `i64->int`, which boxed it again). An `i64` or `u64`
   element read by its layout is now raw, and one written so taken raw
   where it is raw already (`flat_ref_raw`, `flat_set_raw`, and
   `native-reps.fx`'s `nr-` copies; the slow ways unbox the primitive's
   value, or box a copy for it): 0.420 s to 0.34 (`i32` 0.33). The
   piece oracles compare the raw forms too; the test copies elements raw
   and passes them boxed, and reads and writes past the end raw.
7. **Entry 46: docs.** `fx26.md` says `par`'s branches "may run at
   once"; it should say that Fixpt's runtime runs them as tasks of one
   scheduler on one thread, so no speedup is to be had here. **Done**
   (2467fea8).
Said back to Heist (for their file, not written there): 41's gap is its
hash's locality (§325), 51 has `flatarrayof`, 46 is one thread, 26's and
39's "Stands" contradict their fixes.

## 336. Raw bytes in an arena: `rmake-bytevector`, and a place's end that waits for the kernel (the user's, 2026-12-04: "make a todo to add A")

A `letrena` place never moves (its chunks are roots, never copied), so a
bytevector made in one would hold still for as long as the place lives:
a buffer a syscall or an asynchronous read may hold, and raw bytes the
collector never reads. Not yet: `rmake-bytevector` (`fx26.md`,
"Bytevectors": "Not yet: a bytevector in a place"), nor a flat array in a
place. For a buffer the kernel holds (io_uring), a place's end, however
the body ends, must first cancel each operation still pending on it and
wait for the kernel to say so, or the kernel writes into chunks given
back. The region checking keeps an operation's handle in the body, but
not the body from ending while one is in flight. Chosen instead for now
(the user's, the same day): buffers outside the heap's copying spaces,
freed by the collector, a pending operation a root of its buffer (B);
this is A, for later. **B done (2026-12-04):** `make-pinned-bytevector`,
a bytevector laid out as any is, in a run of the reaps' chunks of its own
(`Heap::make_pinned_bytevector`, `Regions::pinned`), marked where it is
by a full collection as a reap's large object is and given back when not
reached; a weak reference into a large object's run not reached is now
cleared (a reap's too, which was kept dangling). No pending operation
roots one yet: there is no asynchronous I/O to hold one.

## 337. Data at the speed of its bytes: kayak's `docs/requests/fixpt-fast-data.md` (drafted 2026-12-04, not yet sent), and a `mapping` read from a file (the user's, 2026-12-04)

Kayak's six, from its incremental compiler's database (an edit of one
procedure in a program of 1000 costs 362 ms, half of it reading a 4.4 MB
shard whole as text and parsing it): multi-byte integers in bytes,
`mmap-file`, a stable fingerprint, `append-file`/`rename-file`/
`delete-file`/`make-directory`, a binary encoding of data, and later a
local socket. The user's decisions so far, and the order:

1. **Multi-byte integers.** R7RS-large took R6RS's library unchanged
   (SRFI 281), so R6RS's form: `(bytevector-u32-ref bv k (endianness
   little))`, `s`/`u` 16, 32, 64, `-set!`, and `bytes-…-ref` of a view;
   the endianness a constant the compilers see, one load (and a swap for
   `big`), in line in every backend; a non-constant one calls out. Results
   `int`: a `u64` past a fixnum a bignum, the fast path raw with the
   fixnum test of `i64` (e30af6fc). Not R6RS's aligned `-native-` forms,
   until asked. Kayak's names took no endianness: not those.
   **Done (2026-12-04).** The endianness the symbol `little` or `big`, as
   R6RS's `(endianness little)` gives it; that form itself is not FX-26's
   (no prelude of macros every program sees, §93), so a misspelled one
   fails the run, not the check. Eighteen standard names, each its own
   runtime primitive, and three the compilers give where the endianness is
   a quoted symbol (`%fx26-bytevector-int-ref-at`, `%fx26-bytes-int-ref-at`
   by `prim3imm`, `%fx26-bytevector-int-set-at!` by `prim4imm`; the code
   `byte_int::of_name`'s, `r-byte-int-at?`), in line in all four native
   backends (`byte_int_read`, `byte_int_set`; FX-26's `df-`/`adf-` copies,
   the same bytes, every code and register compared by the piece oracles;
   `bswap` and `rev` added to both encoders and the disassemblers). The
   evaluator's in FX-26 (`eval-bloblets.fx`, `ev-byte-ints!`). Measured
   (4 MB, 50 passes, an 8-byte little-endian integer at each 8 bytes, its
   low byte summed): `bytevector-s64-ref` 0.17 s, eight `bytevector-u8-ref`s
   and seven shifts 0.74 (FX-26's compiler 0.18 and 0.80; start 0.03).
2. **`mmap-file`** (named `map-file` until 2026-12-04, the user's: `mmap-`
   so that it is not read as `map` over a file; kayak's draft request
   says `map-file`, to be told): `(subr (io fs-read) (string) (sumof (data bytes)
   (failed io-error)))`, frozen `bytes` over a read-only private mapping,
   nothing read until touched. On §336's pinned runs: the file mapped over
   a run's chunks (page-aligned), the header in the word before its first
   byte, so a genuine frozen bytevector and every view operation takes
   it; unmapped when a full collection does not reach it; a dump copies
   it. At most 4 GiB (the header's B). A small file may be read instead.
   **Soundness (the user's, 2026-12-04):** a file written in place while
   mapped gives unspecified values, never undefined behavior: the length
   is the header's, fixed when mapped, so every bounds check holds;
   `SIGBUS` from a truncated file fails the run with a message; no
   operation trusts an earlier read (`bytes-as-utf8`'s validation once,
   each later decode still checked byte by byte: an audit of the `bytes`
   and `utf8` paths, Rust's and machine code's, is part of this). At the
   Rust level, the runtime reaches the heap by slices (`mem.words()`), and
   memory changed under a shared reference is outside Rust's model (why
   `memmap2`'s map is `unsafe`): **option 1, chosen**: documented and
   confined, Rust reading a mapped object's bytes only by loads whose
   values it does not trust, as Rust's users of `mmap` do. **Option 2, the
   formal one, not done**: `fixpt-memmgmt`'s `Words` giving heap memory by
   raw pointers or `UnsafeCell`, mapped bytes read by relaxed atomic loads
   (plain loads on both machines): every heap accessor changed.
   **Done (2026-12-04).** `Heap::map_bytes`: a pinned run whose first
   chunk ends in the header and length, the file mapped from the next
   (`Words::map_from`, read-only), a filler at the run's start; given
   back, the run anonymous memory again (`Words::map_anonymous`).
   `fixpt_memmgmt::bus`: a `SIGBUS` in a watched range writes the message
   and `_exit(70)`s, anything else its default. `world::map_regular_file`
   opens as `read-file` does (`O_NONBLOCK`, a regular file only); under
   64 KiB, read. The evaluator reads. The audit: every in-line read of
   `bytes` and `utf8` checks its bounds against the length in the header
   or slice, never against what an earlier read found (`view_span`,
   `utf8_span`, `byte_int_at`); the Rust primitives copy or index with
   `bytevector_ref`, bounds-checked. Found by it: `heap/utf8.rs` trusted
   `bytes-as-utf8`'s one validation, a sequence's continuation bytes sliced
   past the end and an invalid one `expect`ed, which would panic (no
   undefined behavior: no unchecked conversion anywhere); now a sequence
   cut short is no character and an invalid one U+FFFD (`utf8_char_at`,
   `utf8_string`, `utf8_substring`, lossy).
   4.4 MB, ten integers read: 0.04 s with the start, `read-file` 0.08.
   **`full`, and a file the system will not map (the user's, 2026-12-04:
   "return failed, but does the signal indicate *why*?";
   items 1-3 approved, `io-error` not widened yet).** The area of 16 GiB
   that mapped files share with pinned bytevectors and reaps used to
   panic when full; now `mmap-file` (and `mmap-mapping-file`) runs a full
   collection, which gives back the runs of mapped files not reached, and
   tries once more; still no room, the new arm `(full unit)`: what fills
   the area is the program's, its way out its own (let go of other
   mapped files, read in parts). So both primitives are `Reenters`
   (`mmap-mapping-file` roots its description across the collection).
   `Heap::map_bytes` says `MapBytes::{Mapped, Unmappable, Full}`;
   `pinned_object` gives none where full (`make_pinned_bytevector` still
   panics, as the area's other users do: an out-of-memory question of its
   own). A file the kernel will not map (`ENODEV`, as sysfs; `ENOMEM`;
   too many mappings) is read whole instead, the same bytes, so `failed`
   is only the opening's or the read's (`world::FileBytes`); the watched
   ranges' table full was already read instead, in the ordinary heap,
   never this area. The evaluator reads, never `full`. Tests:
   `mmap_file.rs` (sysfs's file read on every machine; seven 2 GiB sparse
   files held, then `full`, then one mapped once let go, on every machine
   that maps). Not done: `io-error`'s kinds (`no-memory`,
   `too-many-open`, `unsupported`), for every operation.
3. **A binary encoding of data**: `(data->bytes x)` of frozen data,
   `(bytes->data T b)` a form giving `T`'s value or `(sum bad k)`.
   Typed (kc's values are its own datatypes), specified, versioned, no
   addresses: the same value the same bytes everywhere. Its plan made from
   `T`'s description when compiled, as §325's `eqv?` plan is
   (`docs/research/key-descriptions.md`). Sharing: whether two equal
   immutable values are one object is unspecified, so the bytes may not
   depend on it: **a part equal in structure to an earlier one is written
   as a reference back to it, found by hashing** (the user's, 2026-12-04),
   canonical, one hash a node. Decoding checks everything (the bytes come
   from outside); a header with the version and a fingerprint of `T`'s
   description, so the wrong type is refused, not misread; strings
   decoded from mapped bytes are slices of them. Not `.fasl` images of a
   value: those carry relocations and one build's layout.
   **Decided (the user's, 2026-12-04: "Okay we can do that for now"):**
   the description's one code for every atom compared by value (`1`)
   split by kind for the encoding (`int`, `f64`, `char`, `bool`, `unit`,
   `symbol`, `keyword`), so that decoding gives the type's kind, never
   another's, and tables hash as before; a reference back only for a part
   larger than an atom; a header of the version and the fingerprint of
   `T`'s description; **cyclic data refused, `bad`, for now** ("We will
   need/want to do cycles eventually but it can wait for later version"):
   a later version of the format encodes cycles, canonically.
   **And (the user's, 2026-12-04: "Everything you said sounds good"):**
   the type named in both forms, `(data->bytes T x)` and `(bytes->data T
   b)` (not inferred as `eqv?`'s is: a writer's type chosen silently, a
   `(listof u8)` where the reader names `(listof int)`, would be refused
   by the fingerprint; kayak, whose draft infers it, to be told); the
   header's fingerprint of the encoding's shape, every integer type one
   "integer", each value's range checked against the reader's `T` as it
   is decoded (300 where `T` says `u8` is `bad`); a symbol or keyword
   referable as a string is (interned: found by its address; decoded,
   interned once), not only parts larger than an atom; a sum's tag
   written as its arm's number. `data->bytes` gives `(sumof (data
   bytevector) (cyclic unit))`, a cycle found as it walks (a part reached
   again while it is written); a reference to a part still being decoded
   is `bad`, so decoding never makes a cycle. A reference read where the
   reader's type differs from where its part was is checked against that
   type too, each (part, type) once.
   **Done (2026-12-04).** `fixpt_runtime::data` (`Plan`, `encode`,
   `decode`; `%fx26-data->bytes`, `%fx26-bytes->data`); both checkers'
   data descriptions (`keys.rs`'s `Walk::data`, `check-test-facts.fx`'s
   `k-key-data?`, `k-data-made`, `k-key-kinds`), both parsers; the
   evaluator's own in FX-26 (`eval-data.fx`, given to `eval-bloblets.fx`
   by the conductor). Found as it was made: a product's fields must be
   labeled in the description (the evaluator's products are, and the
   shape should say them); FX-26's unit is the symbol `#u` in compiled
   code, so an atom fits by its tag, not its value, and that symbol is
   never referred to; an abstract type is refused (bytes would make a
   value its operations never made). The format in `fx26.md` ("Data as
   bytes"). 20,000 of kayak's items written and read back in 0.27 s,
   about 1.3 µs a part. **Later:** cycles (a version 2); the first pass's
   hashing (most of the time; the maps are `fixpt_hash`'s SipHash) and
   the plan made once per type, not per call; a decoded string or `utf8`
   a slice of the bytes when they are frozen (mapped); in the evaluator,
   the symbol `#u` and unit are two values, in compiled code one, so bytes
   made by hand can read differently there in one corner (a part referred
   to whose unit field is read as a symbol elsewhere): the representations'
   difference, not the format's.
4. **A stable hash and fingerprint**: §325's 32-bit hash of a frozen key's
   structure pinned down, the same on every machine, run and version, its
   algorithm named in `fx26.md`, so that a file may keep it; and kayak's
   `bytes-fingerprint`, `utf8-fingerprint`, `string-fingerprint` (64 bits;
   FNV-1a 64 is what kayak writes now; XXH3-64 or SipHash-1-3 are
   alternatives; the string's of its UTF-8, so the two agree).
   **Done (2026-12-04), FNV-1a 64** (the user's, "we can do that for
   now", of the proposal): `%fx26-bytes-fingerprint`, `-utf8-`,
   `-string-` (the bytes in place, `Heap::bytes_text`; a string's UTF-8
   made a character at a time, nothing copied), each an `i64`, which is an
   `int` (kayak folds with `i64-xor`); the evaluator's in
   `eval-bloblets.fx`. Test `fixpt-cli/tests/fingerprints.rs`, against
   Python's. Measured, native code: 1.1 ns a byte; a call 0.53 µs at
   first, nearly all of it the `i64` result boxed and unboxed through
   `BigInt` (`exact_out`, `low_64_bits`); now one or two limbs directly
   (`num::store_i128`, `bignum_i128`, `bignum_low_64`, every `i64` and
   `u64` boxed or unboxed by native code faster too; `tests/small_bignums.rs`
   agrees with `BigInt` at each edge): 0.15 µs, the general call-out and
   the box. **Later:** the loop in line in native code, its result raw.
   §325's table hash fixed as it was: specified in `fx26.md` ("The hash of
   a key", its representation's words written out: a character `(c << 8)
   | 0x43`), held to by `fixpt-runtime/tests/table_hash.rs`, values
   computed in Python from that text. Not stable, said: a part compared by
   identity, a gensym.
5. **A `mapping` whose table lives in a file** (the user's, 2026-12-04:
   "this is what I want"): `(mapping->file m path)` writes a table of
   frozen keys and values; `(mmap-mapping-file path)` maps it and reads
   nothing, a read-only `mapping`; a lookup hashes the key (4), probes the
   table in the mapped pages, and decodes only the entry it finds (3).
   `mapping-ref` and its kin take it; a write is refused by its type. A
   header with the format's version and a fingerprint of the key and
   value types. The file format is a design of its own: open addressing
   with the kept hash beside each slot, as §325's index has it.
   Named `mmap-mapping-file` since 2026-12-04 (the user's, with
   `mmap-file`). **Done (2026-12-04).** `(mapping->file K V m path)`,
   `(mmap-mapping-file K V path)`, the mapping at `const`; the file in
   `fx26.md` ("A mapping's file"); `fixpt_runtime::mapfile`, a heap kind
   of its own (`mapped-table`) whose reads the mapping primitives
   dispatch to, its writes refused by its type (and the runtime). A key
   found by its data bytes (canonical, so no decoding to compare), the
   index's hash FNV-1a 64's low 32 bits of them; not §325's hash, which
   needs no bytes but would need the key decoded to compare. Both
   checkers make the operand `(7 k v)`; both parsers' description forms
   one clause now (`desc-form-*`, `identity-of` among them). The
   evaluator reads the file whole (`eval-data.fx`), writing the same
   bytes. Found as it was made: compiling the description at each lookup
   was 5.9 µs of it; `data::PlanCache` (the runtime's, kept while the
   heap's count of moves is unchanged) made it 0.5 µs. **Later:** a
   lookup's key written without the first pass's hashing (a key is small);
   a value decoded as slices of the mapped bytes; walks through the cache.
6. Kayak's file operations: `append-file` (`O_APPEND`, one write, not
   flushed), `rename-file` (POSIX's, atomic), `delete-file` (`gone` if
   absent), `make-directory` (`exists`). Small. **Done (2026-12-04):**
   `world::append_file` (the file made if none), `rename_file`,
   `delete_file`, `make_directory` (`exists` only for a directory there;
   a file in the way is `already-exists`, failed); the evaluator's in
   `eval-bloblets.fx` (`ev-files!`). Test `fixpt-cli/tests/file_ops.rs`.
7. Later, kayak's own item 6: Unix-domain sockets, after it measures a
   resident `kc serve`. With asynchronous I/O: waiting for readiness
   (epoll, kqueue) as `pselect` arms first; io_uring a Linux-only fast
   path under one completion-shaped interface (the user's: Linux-only is
   fine), its buffers §336's pinned bytevectors, a pending operation a
   root of its buffer.
   **Decided (the user's, 2026-12-04):** "jump straight to io_uring":
   completion-shaped, io_uring on Linux written ourselves in
   `fixpt-memmgmt` on `libc`'s system calls (no crate), `poll` the
   fallback (the Mac, a Linux with io_uring off), kqueue later. A new
   effect, `(io socket)`. Operations: `listen-local`, `connect-local`,
   `accept`, `socket-read` (what comes, at most `n`), `socket-read-exactly`,
   `socket-write` (all, copied into a pinned buffer), `socket-close`,
   `listener-close`; reads given as frozen `bytes`; no `SIGPIPE`; a
   waiting operation waits its task alone; `pselect` arms for `accept` and
   `socket-read`. Opaque handles, `socket` and `listener`, not numbers.
   **Reclaiming (the user's: "an explicit operation we still have to call
   from time to time ... all we need then is to tell when the other
   object was collected"):** a weak reference to each handle in the
   runtime's table of descriptors (`make-weak-pair`'s), `(sockets-reclaim!)`
   closing those whose handle a collection found unreachable; also run by
   `listen-local`, `connect-local` and `accept` when the table has doubled
   since. No finalizer. A read or accept completed is kept in its socket's
   slot until taken, so a `pselect` arm not chosen loses nothing; a socket
   reclaimed with an operation in flight has it cancelled, its completion
   waited for, before its descriptor is closed and its buffer let go.
   Stages: (1) the rings and the fallback in `fixpt-memmgmt`; (2) the
   runtime's sockets and the scheduler's wait (completions on an eventfd
   it polls with its wake pipe); (3) both front ends, the events, the
   evaluator; (4) tests on every machine, `fx26.md`.
   **Done (2026-12-04).** (1) `fixpt_memmgmt::aio` (e99906f1): its buffers
   its own (a read copied out once), not the program's pinned bytevectors:
   no `unsafe` outside it, and nothing the kernel writes is the program's.
   (2)-(4) `fixpt_runtime::sockets`, in `World`; `%sched` 59-61 and the
   idle wait (`World::wait_any`, the ring's eventfd or `poll`'s descriptors
   beside the wake pipe and the standard input); generative types 27 and
   28; `(io socket)`, kind 16; `socket-read` and `accept` arms in both
   parsers, their events in `processes.fx`; the evaluator's handles in
   `o-socket`, `o-listener` (`ev-sched-socket`). As built: a direct call
   waits as `read-byte` does (every task), an arm its task alone, the
   language's way; `socket-read` takes no count (an arm's wait has one
   operand), at most 64 KiB, and `socket-read-exactly`; `connect-local`
   synchronous. **Later:** a write arm; zero-copy into pinned
   bytevectors (a lending of heap memory to the kernel); epoll and kqueue;
   TCP; fewer `dup`s (each operation takes its own descriptor).

## 338. Affine types: what owns a value used once (research; the user's, 2026-12-04, asked whether io_uring motivates them)

io_uring's buffer is the kernel's while an operation is in flight. With
§336's pinned buffers, a pending operation rooting its buffer and the
effects ordering the wait (`(write r)`), nothing is unsafe without
ownership: a race on a buffer in flight leaves its bytes unspecified.
Rust's io_uring libraries learned that lending a borrowed buffer is
unsound under cancellation and pass the buffer in and back
(tokio-uring, monoio), the shape an affine type would check; Fixpt's
interface should have that shape even unchecked. A run-time "lent" bit
would cost every in-line access. Affine types in both checkers (inference,
`poly`, closures capturing one, macros) are worth it only for more than
this: a descriptor closed once; process numbers, bare `int`s now; a
mapping unmapped early; one-shot continuations (`make-one-shot`, checked
at run time). Not a precondition for any of §337.

## 339. Caches on disk: a mapping's store, and what language servers and incremental compilers need of it (the user's, 2026-12-07: first customers "language servers and incremental compilers (think salsa) that want to store cache information on disk")

Their caches: looked up by key, each result checked against its inputs'
fingerprints; thrown away rather than ever wrong; mostly the same from one
session to the next; perhaps shared by a language server and a build; of
another shape after an upgrade. In the order agreed:

1. **A mapping's store.** **Done (2026-12-07; the user's: "Go ahead").**
   `(mmap-mapping-store K V dir)`, `(mapping-store-add! K V dir changes
   removed)`, `(mapping-store-merge! K V dir)`, in both front ends and the
   evaluator (`fx26.md`, "A mapping's store"). A directory of mapping
   files, newest first, named by a `MANIFEST` that a rename replaces;
   a removal a value of no bytes (no data's bytes are empty, so a mapping's
   file is unchanged and `mmap-mapping-file` passes one by); the count kept
   in the manifest, an add asking the layers' indexes; a merge streams its
   layer from the mapped layers (`world::replace_file_with`), the merged
   entries never held whole, and reads the layers outside the heap
   (`world::FileBytes`), so it is never `full`. A mapped table holds its
   layers in its own fields (`mapfile::table`), a walk's place a layer's
   number and an offset. Cleaning a cache without a callback: removals
   added, then a merge. `fixpt_runtime::mapstore`, `eval-data.fx`'s
   `ed-store-*`; tests `fixpt-cli/tests/mapping_store.rs`.
2. **Writers at once: transactions, optimistic.** **Done (2026-12-07;
   the user's: "Maybe add transactions as a thing?", then "Go ahead" to the
   optimistic version).** A snapshot remembers its directory and version;
   `(mapping-store-commit! K V snapshot changes removed)` publishes only if
   the store has not moved, else `conflict`; `add!` publishes on the store
   as it is; a merge replaces only the layers it read, layers published
   since kept above. Each publishing under `LOCK` (std's `File::lock`),
   held by the runtime alone, no program's code under it: the layer written
   beside the store first, then, locked, the version checked, the layer
   named for the next number, the count found, the manifest replaced, the
   unnamed layers removed. Lock-free first proposed (a manifest per
   version, `link` refusing a taken name), dropped: once old manifests are
   removed a slow writer can make one again and its commit is lost while
   reported done. The evaluator written in FX-26 makes its layers' bytes
   and publishes them through `%mapping-store-publish!` (checked whole:
   `mapfile::check_whole`), so it takes the same lock. Tests in
   `mapping_store.rs`: commits, conflicts, published bytes on every
   machine; four writers, a merger and a reader in processes of their own.
3. **128-bit fingerprints** for keys made of content's: a 64-bit FNV-1a
   collision is a wrong compilation (rustc's are 128-bit). The table's
   hash stays as it is. Deferred until a customer keys a cache by a
   fingerprint (the user's, 2026-12-07: "a pure documentation fix sounds
   good for now"): `fx26.md`'s store section says how to make a collision
   a miss meanwhile (the input's length and a second check in the value).
4. **Past 4 GiB a file, and outside the 16 GiB area**: 64-bit offsets (a
   version 2), and a table holding its mapping outside the heap, when a
   customer needs it.

Not wanted for these customers (the user's, 2026-12-07, agreed): a log for
crash safety (a crash loses only cache, and a store is never half-written),
writes spilling from memory, order and ranges, secondary indexes, columns.
Later if asked: merging some layers, Bloom filters per layer, a version key
of the program's own (meanwhile in the path or the key, said in `fx26.md`).

## 340. Sums and products in a place: `#:at`, and `placing-in` (the user's, 2026-12-08: "Let's see if you can drive this, but maybe leave out the placed data type part")

To use places and arenas for data a program defines: a sum's or product's
type had no region, so it was the heap's, always.

1. **A region on `sumof` and `productof`.** **Done (2026-12-08).**
   `(sumof … #:at R)`, `(productof … #:at R)`, `(tupleof … #:at R)`, `R`
   frozen data's, `acyclic` (the heap's) left out. Covariant as frozen
   data is; a place's data kept in it as `letrena`'s escape check and
   masking keep a list's; `extract` and `tagcase` read the region; joins,
   meets, `oneof`, `allof`, substitution, unification and reps
   carry it. Both checkers (`fx26.md`, "Sums and products in a place").
2. **`(rdata p e)`** (2026-12-08), a sum or product made and then copied
   into the place: replaced by (3), at the user's word ("I want you to
   resolve the rdata copies problem"; "How SHOULD we avoid intermediate
   copies?").
3. **`(placing-in p e)`: built in place, never copied.** **Done
   (2026-12-08).** The user's name for it. Decided with the user: no change
   to the calling convention, since a sum or product is always boxed, so
   what was copied was not a return value but the object, which is built
   where it is constructed: the place goes to each construction, and to a
   procedure that builds data as an argument (`(place r)`), region
   polymorphism as the ML Kit has it. Lexical, not dynamic: the
   constructions written in `e`'s values, through `if`, `let`, `begin`,
   `tagcase`, `the`, and in their fields, unless a field's type is the
   heap's. A value it does not build refused (no `rcopy`: "Why would you
   ever use rcopy when rdata is available?"). Both parsers, both checkers,
   every back end: `%region-make-frozen`, `Datum::InHeap`. Tests:
   `run/placing-in.fx` on every machine, `regions/placing-in-*.fx`, the
   parsers' trees and refusals alike, register code's heap untouched
   (`register_code.rs`).
4. **`define-datatype`'s own `#:at`** (left out, at the user's word):
   `(define-datatype (t (r place)) … #:at (acyclic r))`, its constructors
   taking the place. Sugar for (1) and (3). Meanwhile a procedural macro
   does it (the user's, 2026-12-08: "maybe with our own new procedural
   macro"): `procedural/placed-datatype.fx`.
5. ~~**Native code's `%region-make-frozen` in line**~~ — done
   2026-12-08 (the user's: "Inline native allocation"): in the region's
   current chunk as `rcons`'s, else the call-out, in all eight generators
   of machine code (register code's `region-frozen`, Rust's and FX-26's,
   x86_64 and arm64; the direct ones', `%make-frozen`'s with the region's
   slot). Measured first: a 100-cell list in a fresh arena, 200 000 times,
   2.4 s against 0.20 s in the heap (the call-out, `make_frozen` and
   `set_bloblet_slot` the profile's top); after, 0.23–0.24 s on each of
   the four x86_64 machines of register code (the rest a fresh chunk each
   round). `programs/native/region-made.fx` under collections
   (`tests/direct.rs`). A product of more than six fields still calls out
   (eight operands at most, as `%region-closure`'s).
6. ~~**A minor collection scans a region's chunk only past how far the last
   one did**~~ — done 2026-12-08 (the user's: "Go ahead", to the design
   of a mark per chunk). Measured first (`arena-bench`, against main with
   a no-op `placing-in` macro): a phase's 250 000-cell list kept across
   minor collections, an arena's copied 4.3 M words against the heap's
   34.4 M, one major collection against five, but its minor collections
   174 ms against 112 ms, each scanning every live arena whole. Now each
   chunk and large object of a live region keeps how far a minor
   collection scanned it (`Regions::scanned`, dropped whenever a chunk is
   handed out): below it, only the dirty cards (the region areas are the
   old space's generation, so every machine's write barrier marks them;
   building an object needs none, being past the mark); past it, scanned
   whole and the crossing map told. Sound as the old space is: a minor
   collection leaves nothing referring into the nursery, and only a
   barriered store makes one again. After: the arena's minor collections
   62 ms, the program 0.43 s against the heap's 0.55 s. Checked: the
   verifier (`FIXPT_VERIFY_BARRIER`) covers the scanned part; the 54
   region programs on all twelve machines with it, a minor collection
   every 1000 safepoints and a major every 5000, the same as plain (one,
   `bench/lists-region.fx` on the evaluator, past 600 s); two heap tests
   (`tests/nursery.rs`), one failing with the dirty cards unscanned.
7. ~~**A region constant's place, `(place-of @c)`**~~ — done 2026-12-08
   (Kayak's request, `kayak/docs/requests/fixpt-constant-places.md`,
   drafted on 5a102d2d; the user's: "Go ahead and start"). A constant is
   a place; `(place-of @c)` its value, `((proj %place-of @c))`, the heap's
   at run time (`#f`, `%fx26-heap-place`); `(placing-in @c e)` short for
   it; frozen data built there the heap's `acyclic`, mutable data at
   `@c`. A place binder nothing solves is the heap (but a `data`
   binder's), since `(acyclic p)` against the heap's data no longer
   solves `p`: an argument's `(place @c)` may (`docs/fx26.md`, "A region
   constant's place"). Answers to Kayak's questions: the name
   `place-of`; frozen data the heap's `acyclic`; `rcons` told `acyclic`
   makes a frozen list there; no declaration of a constant. Not done,
   at the user's word ("heap dumping is probably more important"): a
   reap per constant that never ends, as Fixpt's own space for one. A
   dump makes an image with no region live (`Heap::image_parts_at`), and
   a constant's place may be kept in data, so its handle must stay its
   own across a dump: the reap's data moved into the old space as the
   dump is made, its slot reserved, and the image recording which, so a
   heap loaded reserves them again. Worth it only if measured to pay
   (kc's database, Kayak's C758 census).
8. ~~**`placing-in` building pairs**~~ — done 2026-12-08 (the user's:
   "Okay let's give it a shot", to a pair placed where its type is the
   place's). A plain `cons` in the positions a sum is placed in is built
   in the place where its region, solved as anywhere, is the place's, or
   nothing said (synthesised: `(acyclic p)`); else in the heap
   (`Datum::InHeap`). Compiled as `%region-cons`, verified as `rcons`
   (`docs/fx26.md`, "Pairs in a place"). For a constant, the heap still:
   pretenuring a constant's data is item 7's reap.

## 341. No reserved words: the kernel's forms as bindings (the user's, 2026-12-08: "this is a silly property for a modern lisp", and "Yes" to this plan)

Scheme has no keywords: a program may bind any name locally, and the
other modules that use that name are undisturbed. FX-26 reserves 135
(`top::KEYWORDS`; `macros-kernel.fx`'s `reserved-words`), and Kayak keeps
meeting words of Fixpt's it wanted for its own. Folds in §58 (`sum`, and
the survey of which words could move to standard bindings) and brings
the kernel's forms under §295's and §296's rules for macros.

**Found (2026-12-08), both checkers agreeing:** a local binder of a
kernel word is accepted and then ignored at a head:
`(let ((if (lambda ((a int) (b int) (c int)) a))) (if 1 2 3))` is still
the special form ("an `if` test must be a bool"), `tagcase` likewise; `(let
((sum f)) (sum 4))` is refused as a malformed injection. A macro's name
(`when`) and a standard procedure's (`get`, `list`) are shadowed already
(§295), and `(define product 3) product` is a variable.

**The 135, by kind:** about 40 kernel forms (`lambda`, `if`, `let`,
`tagcase`, `sum`, `product`, `placing-in`, `letrena`, `quote`, …); about
30 words only of descriptions (`pure`, `read`, `write`, `alloc`, `type`,
`region`, `listof`, `acyclic`, …); about 50 operations that are forms for
their typing (`send`, `self`, `receive`, `select`, `extract`, `icell-get`,
`eqv?`, `data->bytes`, the `bloblet-*`, `blobref-*` and `mapping-*`
families, …); words only inside another form (`else`, `=>`).

**No special case for the builtins** (the user's: a solution for `(with
m (if a b c))` must cover `(with m2 (form-from-m2 a b c))` as well): a
kernel form is a binding as a macro is, and every rule for a macro's name
holds of it. Steps, each in both front ends and the evaluator:
1. A local binder of a kernel word shadows it, as §295 made a macro's
   name shadowed: the hole above closed.
2. The kernel's forms as `#%fx`'s exports, in scope by default, as
   standard references already are (`(with #%fx symbol->keyword)`): a head
   is `if`'s form where it refers to `#%fx`'s `if`, decided by its
   binding, never by its spelling (each dispatch on a name's string in
   `parse.rs`, `parser-exps.fx`, the expanders' walks). A template's `if`
   is the kernel's wherever the macro is used, by hygiene (to be checked
   of a program's macros, as `macros.md` says of the built-in ones). A
   file's top level its own scope, so a `(define if …)` there reaches no
   other file (§294 found a file's macros reaching the session's).
3. A description's words read by name only where a description is
   expected, so `read` or `type` may be a program's variable; the forms
   for their typing made standard bindings one at a time where a type
   says them, else primitive forms reached through `#%fx`, shadowable
   either way.
4. `with` as for a macro's name today: a head means what it means
   outside, and the checker refuses where the module gives a value of
   that name ("`if` is the kernel's form here, and `m` gives a value of
   that name").
5. Later, with the rest of §295 and §296's step 2: the expander knows
   what a `with` binds (the names it lists, or a `moduleof` it can read),
   so a module may give syntax, its own `if` among it, and step 4's
   refusal stays only where it cannot know.

Steps 1 to 4 are Kayak's need: a name bound locally or defined in its
own module meets nothing of Fixpt's.

Built (2026-12-08), step 1, both front ends (`docs/fx26.md`, "A kernel's
word bound"): the program's walk reads a list a kernel's word heads by its
scope, as §295 reads a macro's (`Scoped::words`, `scoped-words`), for the
words a form writes twice at least (a binder and a head are two places,
so no form that binds one and heads a list with it is missed; most forms
have none and are not walked); a list that fits not its form's signature
read as an application until its scope says. Each list so read is written
`(%app word e …)` before the form is parsed (`top_syn`,
`kernel_heads_written`; `written-top`, `kernel-heads-written`), which
both parsers read as an application. A head is the program's where it has
no expansion and is at a text's place (`program_wrote`, `program-wrote?`):
a form the Rust expander made reaches the front end written in FX-26 with
a template's parts at provenance ids, expansion 0, which read the template's
`if` as the program's until this said so. Module items too. Measured
before choosing the twice-written gate: aligning every form costs about a
tenth of the Rust checker's time over the macro-free test programs.
Choices made unasked: `CLAUDE_CHOICES.md`. Test: `run/kernel-words-bound.fx`
(the same on all twelve machines), three same-trees cases.
Fixed (2026-12-21, Kayak's request `fixpt-load-input-kernel-shadow.md`):
a `load-input` file's one expression is walked too, as the item `(define
input e)` (`parse_load_file`), and the FX-26 front end walks a loaded
file whose items bind and head a list with a word (`any-scoped-words?`),
not only one whose items define one; Fixpt's own files' `or` (a walk's
reading) renamed `rd`, and the native compilers' `cond` `cc`. Tests:
`modules/kernel-bound-files.fx`, `modules/kernel-bound-input-refused.fx`.

Built (2026-12-08), step 2's top-level part, both front ends: a word a
top level defines (`define`, `define*`, `define-rec`, a syscall) is bound
for the forms after it as a binder around them is: a program's or a
session's globals (`top_syn`, `global_type`; `written-top`,
`global-now?`), a module file's items (`items_heads_written` for every
file; `own-headed` in `own-each`, and `words-headed` for a file of no
macro of its own, if an item defines such a word). Kayak's case: a
module file's `(define send …)` then `(send x x)`, before the kernel's
`send` form. Left of step 2: the forms reached again as `#%fx`'s where a
word is so defined; names an `import` or `include` defines (with steps 4
and 5). Every walk of a form is told the words its top level defines
(`Withs::top_words`, `top-words`), the expander's too: the Rust one,
which expands a program before checking it, from the forms read before
(`top_words_of`). Test: `modules/kernel-words-defined.fx` with
`module-files/kernel-words.fx`, the same on all twelve machines.

Step 2's questions, answered (the user's, 2026-12-09):
- The way back is a path, `#%fx::if`, which the reader learns (today
  `#%fx` is read only inside `with`). Built (2026-12-09), both front
  ends: `docs/fx26.md`, "A kernel's word bound"; `run/kernel-fx-paths.fx`. An expander rewrites such a head to
  an internal form no binder can shadow; the parsers keep dispatching on
  names behind it. (`#%fx-if`, a core name of its own, was the other
  option: considered and not taken, since a path is how any module's
  syntax will be reached in step 5.)
- A template may bind a kernel word; hygiene renames the binder. Built
  (2026-12-09), both front ends: a template's value binder may be a
  kernel's word, and the template may name it as a variable; where a
  part could be either, a form's word read by name is preferred, as in a
  program. A template that binds `w` and also writes `(w …)` (or a clause
  read by `w`) is refused where the macro is defined, its heads being read
  by spelling ("rename the binder"). Tests:
  `run/kernel-template-binders.fx`, `macros/template-binds-word-head.fx`.
- Trailmarks and macros' names bindable everywhere (the user's,
  2026-12-10: "Weird: you're letting people rebind lambda and macro names,
  but not trail markers? That sounds like an artificial limitation", and
  "Yes make trailmarks and macro names bindable everywhere"). Built, both
  front ends: a trailmark the program writes in a use, under a binder of
  its name around the use, is a variable there, no trailmark nor form's
  word, in the use's alignment and its clauses' matching
  (`Withs::use_bound`, `shadowed`; `use-bound`, `shadowed?`), a
  template's the trailmark still (hygiene); so `(twice else)` under a
  binder of `else` too. A use's binder may be a trailmark; a template's
  value binder a trailmark or a macro's name, under the same refusal as a
  kernel's word; where a union's members are told apart, a trailmark is
  only a trailmark (`fits_strictly`, `strictly-fitting`). A description's
  binder of either still refused (step 3). Tests:
  `run/kernel-marks-bound.fx`, `macros/template-binds-macro-head.fx`.
- An `include`d file's definitions shadow the including file's later
  forms, as Scheme's `include` pastes text. So it was already (an
  include's names are globals): `modules/kernel-words-included.fx`.
- A file's top level its own scope: checked, and tested, that a kernel
  word one file defines leaves another file of the same call unchanged.
  So it was already: `modules/kernel-words-files.fx`, which found the
  FX-26 side's loads scan loading the scheduler for a shadowed `(send …)`,
  each file after numbered one more than the Rust side numbers it: the
  scan now reads forms as the checkers do (`kernel_heads_aside`). (`fixpt run a.fx
  b.fx` runs both in one session, a REPL's, where `b.fx` sees `a.fx`'s
  `if` as it sees its other definitions.)
- At the REPL, a definition that shadows a kernel word says so in a
  line; in a file, nothing. Built (2026-12-09): `fixpt-cli`'s
  `shadowing_said`; `tests/repl_kernel_words.rs`.
- `else` and `=>` become bindings `#%fx` exports, as R6RS's auxiliary
  syntax: `(let ((else #f)) (cond (else 1)))` tests the variable. Built
  (2026-12-09), `else`, both front ends: a list a form reads by a word
  that a binder around binds or the top level defines (`(else e …)`) is
  read by its scope, a clause of another shape there, `((begin else) e
  …)`, or refused where it has none (`case`'s); `#%fx::else` the form's
  (`Scoped::clauses`, `words_at`; `union-fit`, `literal-at!`, new
  `macros-words.fx` and `macros-params.fx`, moved from `macros-nodes.fx`).
  `=>` needs nothing: no `cond` here reads it, and a kind's `(=> …)` is a
  description's (step 3). Tests: `run/kernel-else-bound.fx`,
  `macros/else-bound-case.fx`, `macros/else-bound-cond.fx`.
- A definition only counts where the program wrote its name; one a
  template wrote is renamed by hygiene and shadows nothing.
- Step 3 (the user's, 2026-12-10: "You can do all of them. I see no
  reason to go half-hearted here", and "Why wouldn't you convert them to
  standard procedures if you can?"): survey of the ~55 operations that are
  forms for their typing, `CLAUDE_CHOICES.md` 40. Built:
  `blobref-owner`, `blobref-offset` standard procedures
  (`bloblet/blobref-procedures.fx`); `send`, `receive`, `self`,
  `icell-get`, `icell-put!` the scheduler's members, and `mapping-update!`,
  `session-commit!` those of a new file built in, `fx26:prelude.fx`
  (`run/standard-procedures.fx`): a standard name whose value a file built
  in gives (`check::MODULE_BINDINGS`; `module-bound?`, `module-file`), a
  free reference to it written `(with #%fx n)` by the last rewrite (the
  walk finds it free), which both parsers read as that file's load, once,
  and its member, typed as its `%processes:` or `%prelude:` standard
  binding (`library_type`, `k-library-type`). The loads' scans read forms
  so too, a session's handed ones with its globals (`loads_scanned`).
- A macro named as a kernel's word (`(define-syntax if …)`), refused
  before: it shadows the form for the forms after it, as a definition
  does, a template written after it its use too, `#%fx::if` the form;
  refused where a macro defined before writes the word in its template,
  there the kernel's, which the macro would change (`Macros::define_in`,
  `macro-name-said`). A macro's use that fits not its signature is an
  application until its scope says, as a kernel's word's (`macro_misfits`,
  `misfit?`), and one named as a kernel's word read as an application is
  written `(%app …)`. Tests: `macros/kernel-word-macro.fx`,
  `macros/kernel-word-macro-template.fx`.
- Step 4, built (2026-12-10), both front ends: a list a kernel's word
  heads, the program's, in a `with`'s body is the form, as outside it,
  and refused where the module gives a value of that name: "`if` is the
  kernel's form here, as outside this `with`, and `lib` gives a value of
  that name, which this `with` would seem to call: `(lib::if …)` calls
  it". The expander notes such heads as it notes a macro's (`expand_at`,
  `expand-at`; its walk now runs on a form of such a `with`,
  `with_kernel_heads`, `with-kernel-heads?`), and the check of a `with`
  refuses them as it does a macro (`Checker::synth_with`, `k-macro-clash`).
  Tests: `modules/with-kernel-word.fx`, `modules/kernel-word-path.fx`.
- The kernel's words as real entries of the standard environment (one
  table with the macros' names, a word a form reads resolved by entry,
  `(define-syntax my-else #%fx::else)`): asked for, then put off to step 5
  (the user's, 2026-12-09, "Yes" to: almost all a standard-library
  reading promises works already, the bound word a variable, a template's
  the form's, `#%fx::w` its qualified name; entries are what step 5's
  modules that give syntax need).

Step 5, in three parts (the user's, 2026-12-09: "I don't think we need to
keep deferring, unless there's a design blocker"; and "Yes" to shapes as
the specification expansion follows, a definition's shape settled before
the forms after it are read): A, a `with` of known shape binds as a `let`
does; B, the kernel's words as entries; C, modules that give syntax.

Built (2026-12-09), A, both front ends: a walk reads what each module
opened around a list gives (`Aligner::modules_given`, the shapes' walk's
`Shaper` on the walk's own nodes; FX-26's `modules-given!`, by the place
of the module's expression, `given-places`, read by `bound-in?`), and a
name it gives binds a list's head as a binder there would: a kernel's
word, a macro's name, a trailmark, `else`. On where a program's top-level
form is read (`Withs::given`, the shapes of the globals it writes as the
checker has them, `Checker::given_globals`; `given-for!`), and for a
module file's items (`items_given_begun`, `file-given-begun!`, of the
items before, none of the program's but the files it loaded,
`shared-only`). A program is expanded before it is checked, so its forms
before the one expanded are shaped ahead (`Macros::shaped_ahead`,
`Known::ahead`), lazily, where a macro's name heads a list in a body
(`opens_macro_heads`); FX-26 reads a form at a time and needs none. A
macro's name read so is written `(%app name …)` (`Part::App`, `pt-app`).
Step 4's refusal stays where the shape is not known. Fixed on the way: a
module file's items, the shapes of what they open written in already
(`#:relied`), were not walked at all by the kernel's words' rewrite, so a
local binder of `if` in a module file's `with` body was not read either
(`relied_of`/`relied_put`, `relied-of`/`relied-put`); the check that a
file's macro is not used before its definition read a `#:relied` record's
names as uses, and a list read as an application as one
(`without_own_macros`, `parser.fx`'s `unrelied`); FX-26's module files
were read before the shaper was given the loads' files (`parse-program`).
`alpha_renamed` writes a template's kernel's word in a `with`'s body
`#%fx::w`, as text must. Cost: Kayak's stage 0 (`bce2244`, today's
Fixpt refusing it at its form 29691 before and after) 11.7 s to 12.1 s;
FX-26's extra walk only where a module whose name is not provably free,
or whose shape gives a head, is opened (`given-needed?`).

Built (2026-12-09), B, both front ends: an alias, `(define-syntax new
old)`, binds `new` to the entry `old` is bound to where it is defined, one
entry, not a copy: a macro's (a procedural one's procedure too, FX-26's
`alias-defined!`), a trailmark's or a syntax type's, or a kernel's form's
(`#%fx::if`, or `if` nothing the top level defines binds), an entry of its
own of the form's signature whose use is `(#%fx::if …)` (`Macro::kernel`,
`define_alias`, `expand_use`; FX-26's `define-alias`, `alias-use`, the
entry's one binder `#%fx::if`, `alias-word`). A word a kernel's form reads,
`else`, is matched by its spelling or by its binding to the standard
trailmark (`literal_named`, `lit-named?`): an alias of `else` is `else` in
`cond` and `case`, in a macro's `#:trailmarks (else)` (matched before a
kernel's word by spelling now, `matches`, `matched`), read by its scope as
`else` is (`words_of`, `std-alias?`), written `else` for the parsers, or
`#%fx::else` in the Rust expander's output (`Part::Word`), which FX-26
parses on `fixpt run`; FX-26's walk instance handed the expander's
trailmarks (`marks-given!`). Refused: an alias of a value or of nothing,
of a kernel's word no signature describes, in a `define-syntax-rec`.
Not yet: `tagcase`'s `else` by an alias (a tag in the program's walk, as a
`product`'s field's name is). Tests: `macros/alias-kernel-form.fx`,
`macros/alias-else.fx`, `macros/alias-macro.fx`, `macros/alias-unbound.fx`,
`macros/alias-no-form.fx`, `macros/alias-rec.fx`,
`fixpt-cli`'s `import-with-syntax/main-alias.fx`.

Built (2026-12-09), C's first piece, both front ends: a module file's
macros are members of its module's shape (`Shape::Module`'s `macros`,
`sh-module`'s third field), each its name and the name the expander has
it by, `%syntax:key:name`, read from the `define-syntax`es the file shows
(`Checker::file_macros_shaped`, `Macros::file_macros_given`;
`file-macro-members`), and defined by those names once a form opens its
module (the Rust driver as the file is shaped; FX-26's
`given-macros-defined!`). A walk reads a list whose head a module opened
around it gives as a macro, nothing nearer binding the name, as that
macro's use (`heads_bound`, `Scoped::given_uses`, `Part::Use`'s third;
`given-at`, `given-macro`, `scoped-given`), and the macros so given
reach what a use expands to (`Withs::given_around`; `given-around`). A
file's macro's template-written kernel heads are the kernel's forms
(`kernel_heads_fixed`, `kernel-heads-fixed`). A top-level `(include lib)`
of such a load brings the macros by name, as `import-with-syntax` does.
A Rust program is expanded before it is checked, so a file is shaped as
the form that loads it is expanded. Fixed on the way: the Rust shaper read
`(if …)` by spelling where the walk had read it as a macro's use, and
panicked (`exp_found`'s parts). FX-26: the expander's pure helpers moved
to `macros-words.fx` to keep files in their limits. Not yet: `define-syntax`
in `module` forms; a parameter's or an instance's macros; a message for a
macro of a module known only at run time (now "unbound variable");
re-exported and use-made macros as members. The Rust driver hands the
FX-26 front end a loaded file's forms where a text that opens a module
loads a file of macros (`supply_loaded_in`), as for `import-with-syntax`.
Choices 63 to 72. Tests:
`modules/with-gives-macros.fx`, `top-include/include-gives-macros.fx`,
`modules/with-macros-file.fx`, with `module-files/gives-macros.fx` and
`module-files/with-macros-items.fx`.

Built (2026-12-10), C's second piece, both front ends: a program's
top-level `(define m (module item …))` may define macros among its items
(`Macros::module_syntax_defined`; `module-syntax-defined!`). Each is
defined twice, under names no program writes: `%syntax:mK.in:x` for the
module's items, its template's names as written there
(`DefEnv::ModuleInside`, kind 5, the module's item no captor where
nothing nearer binds it), and `%syntax:mK:x` for where the module is
opened, its module's values `(with m x)`, a binder at the use of `m`
renamed (`DefEnv::Module`, kind 4), a hidden value or a description of
the module's refused; a template's use of another of the module's
macros that one by the same place's name (`Withs::module_internal`;
`module-internal`). The items are expanded with the inside names around
them (`given_around`), the `define-syntax`es first made `(%module-syntax
x made)`, which bind no name; after, each made the outside name, which
the shapes read into `m`'s members (`Shaper::module`; `module-shape`) and
the parsers pass over, none for a hidden one. A top-level `(include m)`
brings them by their names (`Macros::module_macros_included`;
`include-macros`, `macros-included!`). The hygiene's walk looks past a
module opened whose shape is known and gives no value of the name
(`modules_given_at`; `captor-from`, `known-at?`), as a `with` of `m` is
around every use outside it. A module's item that includes a module
opens it for the items after it, for the shapes read ahead
(`opens_macro_heads`). FX-26: what a use of a module's macro expands to
is read with the macros around the form too (`uses-of`), as Rust's is;
a top-level module's macro's template writing a kernel's word refuses a
later macro of that name, as Rust does (`writer-of`, by the clauses'
kind); the hygiene moved to `macros-hygiene.fx`. Error traces name a
module's or file's macro by its own name (`macro_shown`). Not yet: a
`module`'s `define-syntax` elsewhere; procedural macros, aliases,
trailmarks, syntax types and typed parts among a module's macros; a
captor inside the module (refused as for any macro there); a module
that includes `m` re-giving `m`'s macros. Choices 73 to 80. Tests:
`modules/module-gives-macros.fx` (22 22 60 40 5 22 26 20 11 21),
`top-include/module-macro-include.fx` (22 46),
`macros/module-macro-hidden.fx`, `macros/module-macro-nested.fx`,
`macros/module-macro-value.fx`, `macros/module-macro-captor.fx`,
`macros/module-macro-writes-if.fx`.

Found on the way, not this piece's (2026-12-10): a lambda whose whole
body is a macro's use is named in its compiled word by its body's place,
which the two front ends write apart (Rust the template's place,
`lambda@42`; FX-26 its expansion's, `lambda@1126899:906843238`), so
`rust_compiler`'s comparisons differ on it; no program those compare had
one. `(define-syntax twice (syntax-rules ((_ e) (* 2 e)))) (define f
(lambda ((x int)) (twice x)))` shows it.

Decided (the user's, 2026-12-10, "Okay. Sounds good."), C's rest: a
module's macro is Bawden's, a static expander and a run-time frame, the
module value. A use is expanded once for each place the module is opened,
its template's names compiled as slots reached through the path the use
came by, `(with P k)`, a binder at the use of `P`'s base renamed; the
instance is whichever module `P` holds when it runs (a module made by a
`lambda`, a parameter's, an instance's). What a template names that `P`
gives no program, a local bound around the module, a hidden value, a
sealing conversion, the module carries as slots only templates name, the
names its templates refer to (closure conversion of the macros' free
names, the hidden ones' types the existential's, `P..t` outside); `hide`
hides from programs, not from the module's own macros. Not yet designed:
the slots in the module's run-time product and layout, and whether the
top-level case moves to paths too. Also not yet: aliases, trailmarks,
syntax types and typed parts among a module's macros (the same two
definitions); a module that includes `m` re-giving `m`'s macros (choice
77 says no; a policy call); a captor inside the module (renamed, as one of
`m` outside is). Procedural macros: their transformers see phase 1 alone
already, so what is open is what `rename` may name, not known before a
use. Decided (the user's, 2026-12-10, "Yes I think I'm okay with this"):
first, a module's procedural macro renames to the module's exported
items, globals and the kernel's words, a rename of a hidden item or of a
local around the module refused where the use is expanded; later, if
wanted, the hidden names it reaches declared (`#:reaches (helper z)`,
Bawden's: what expansion depends on is declared), slots for those alone.
Every hidden name and every local in scope carried was not taken (a cost
grown silently). The user foresees a complaint that the first stage
keeps a module's procedural macros from expanding to its hidden helpers,
so from enforcing its abstractions: the declared names answer it.

Built (2026-12-10), C's rest, step 1, both front ends: a top-level
module's trailmarks, syntax types and aliases, each one binding inside
and out (a trailmark's or a syntax type's under both names the expander
has; an alias of the module's macro that one's outside); a template's
trailmark of the module's by the name the place has it by (as a file's);
an alias of the module's value, or of its macro defined after it,
refused. A module file's trailmark, brought by `with` and a top-level
`include`, which the first piece left out: a name the program wrote in a
use is matched by what a module opened around the use gives
(`Withs::use_given`, `mark_at`; `use-given`, `use-named`). Every binder
between a use and what its template's name means renamed, not only the
nearest: a lambda's `k` under a `let`'s let it capture (6 for 24); and a
`with` of unknown shape beyond the nearest binder now refused, which
would capture once that binder is renamed. A binder refused inside a
`module` only where it is an item of one, what the module gives
(`module_item_named`, `module-item-named?`). Not yet: typed parts, left
refused (below); procedural macros (decided above).

Built (2026-12-10), C's rest, step 2, both front ends: a `module` the
program writes anywhere may define macros (a `let`'s, a `lambda`'s
body, another module's item), each defined twice, `%syntax:mK.J.in:x`
and `%syntax:mK.J:x` (`Macros::modules_syntax_nested`;
`macros-modules.fx`'s `nested-syntax-defined!`, a new file, the module
section moved there from `macros-imports.fx`), in force in its items by
their scope (`Withs::module_scopes`, `Aligner::heads_bound`'s
`bound_within`; `module-scopes`, `given-macro-at`, `bound-within?`). Where
the module is opened, its template's values are reached through the
path the use came by, `(with P k)` (`hygiene::Opened`, `DefEnv::Module`'s
`opened`, filled as an expansion begins from `Withs::openings`, the
innermost use of a macro of the same module's tag; `opened-filled`,
`def-more`, `openings`), each binder of `P`'s first name between the use
and the `with` renamed; a top-level module's too, the global `name` left
for a top-level `include`'s uses. The shapes read a module's
`(%module-syntax x inside)` as the outside name (`module_outside`;
`outside-of`). What is bound around the module (its walk's, a probe
item put last in its items, `(define %module-probe %module-around)`) is
refused in a template used outside it, any name if a `with` or
`include` is around it: the frame's slots, step 3. Not yet: a module
opened by an expression no name holds, when its template names a value
(refused); a `with` of `o::m`, whose shape the walk does not read; a
module a macro makes, or a module file's. Choices 86 to 90. Tests:
`modules/module-macros-paths.fx`, `macros/module-macro-nested.fx` (now
26), `macros/module-macro-around.fx`, `-around-with.fx`,
`-around-macro.fx`, `-unnamed.fx`.

Decided (the user's, 2026-12-10, "I think we can go with nested"), step
3: the frame a module file has (§300), one shown item of its own name,
`%frame:mK.J`, a module of the values its macros' text names that it
hides or that are bound around it, not flat members.

Built (2026-12-10), C's rest, step 3, both front ends: a module's frame,
`(define %frame:mK.J (let ((%fr:x x) …) (module (define x %fr:x) …)))`,
put last in its items (`module_frame`, `ModuleSyntax::frame`; FX-26
`frame-held`, `frame-item`), unless every macro is hidden; a template's
value it holds is `(with (with P %frame:mK.J) x)` where the module is
opened, `(with (with m %frame:mK) x)` through a top-level `include`
(`DefEnv::Module`'s `frame`; `def-more`'s fifth and sixth,
`framed-by`). A hidden abstract type a frame's type mentions is kept
unnamed, `(abs %hidden:t type)`, as the decided direction says
(`Checker::hiding`; `k-abs-kept`). Found and fixed on the way, of step 2:
in a module's items a template's name kept the outermost binder of it,
so a `lambda`'s parameter around the module was renamed away and an item
of a parameter's name refused; now the binder it means where the macro
is defined (`inside_meant`, `own_item`; `meant-from`, `own-item?`). Not
yet: descriptions hidden or bound around the module (the files' `%ft:`
aliases would carry them); names a `with` of known shape around the
module gives (FX-26 has the shapes only after the macros are defined: a
reordering); question 3 of the note, a module opened by an expression no
name holds bound to a name of its own. Choices 91 to 95. Tests:
`macros/module-macro-frame.fx` (116 122 22 1 8 30 30 5 4),
`top-include/include-module-frame.fx` (9 9 19), `macros/module-macro-hidden.fx`
(now 22 22), `macros/module-macro-around.fx` (now 3 3).

Built (2026-12-10; the user's, "Known shape with reordering"), both front
ends: a value a `with`, `extend` or `include` of known shape around the
module gives is bound around it, so its frame holds it
(`Aligner::modules_members_at`; FX-26's `given-places` filled before the
module's macros are defined, from the form with its modules probed,
`modules-probed`, `probe-given!`, handed to the expander by
`given-taken!`, its descriptions too). Not a reordering of FX-26's
hand-over after all: the shapes of the forms before are known there; the
expander had only not asked. The Rust driver shapes the forms before
ahead for a module that defines macros in what one opens
(`opens_macro_heads`). Fixed on the way: in a module's items, the captor
walk stopped refusing a `with` beyond the binder a name means (`every`'s
`keep`; `captors-from`'s). Still refused: a description or a macro such a
module gives; a module of no known shape around (an element of a list's);
in its items, a template's name that a `with` there gives with a binder
beyond it. Choices 96 to 98. Tests: `macros/module-macro-with-known.fx`
(7 9 13 7 3 6 5 5), `macros/module-macro-with-desc.fx`;
`macros/module-macro-around-with.fx` now of a list's element.

Built (2026-12-11; question 3, the user's: "Okay seems like a sensible
desugaring"), both front ends: `(with E body …)`, `E` no name or path, is
`(let ((%opened:start.end E)) (with %opened:start.end body …))`, as a
path's `with` is a `let` of `%with:path` (`parse_with_form`;
`with-module`), the binding's abstract types named `opened:start.end..t`
and kept in its scope (`name_module`; `k-binding-shown`). In its body
`#%opened`, which no program's text writes, is the innermost such
`with`'s module: a module's macro reaches its module by it
(`Made::Opened`; `alias-written`), the shapes' walk reads it as that
module (`Res::Opened`, `with_opened`; `with-opened?`). A first try named
the reference by the place too, which the records' test caught: a form
written out and read again has other places. `with` had taken a name or a
path alone since M1. Found and fixed on the way: a binding of a `%` name
kept no names for its abstract types, so without `opened:` the escape
went unchecked (`(with (mk 3) z)` was `3 : t`). Refused: a macro's use
where a `with` of another expression is nearer than its module's. Choices
99 to 101. Tests: `macros/module-macro-unnamed.fx` now 8,
`macros/module-macro-unnamed-nested.fx`, `modules/with-expression.fx` (3 3
3 116 7), `with-expression-escape.fx`, `with-expression-instances.fx`;
`parser.rs`'s `module_parse_errors_agree` a `|#%opened|` with none around.

Built (2026-12-11; the user's, "Okay do descriptions in the frame"), both
front ends: a template's description of the module's, where the module is
opened, `(select P t)` if it shows it; one it hides, or one bound around
it, through its frame, which holds it by an alias, `%ft:t`, as a file's
frame does (§300), `(select (with P frame) %ft:t)`, its kind read from
its definition or a `plambda`'s `(t type)` or `(e effect)`
(`desc_alias_item`, `around_desc_def`, `Made::Select`; `desc-alias-item`,
`desc-def-at`, `desc-member?`, `def-more`'s seventh and eighth). Both
checkers read `#%opened` in a `select` (`selected_module`; FX-26's
`k-opened-stack`, as its checker reads types itself). Found and fixed on
the way: a generative type's conversions were no values of the module's
to the expander, so a template's `down-g` was the top level's of that
name (999 for 5); now hidden values, held by the frame; and a type form's
kernel word by its path, `(#%fx::subr …)`, `(#%fx::select (#%fx::with m
x) t)`, as the scopes' test's renaming writes a template's in a `with`'s
body (any module macro's type under a `with`, since §341, 5), was no type
to either checker, nor such a path to the expander (`type_word_plain`;
`k-type-word`; `modules/kernel-type-words.fx`, (7 1 3)). Still refused: a
description a module of known shape around gives (its kind unknown to the
expander); a place or a region bound around, or a name whose innermost
binder around is one. Found, filed: §345, a verifier's gap. Choices 102
to 105. Tests:
`macros/module-macro-descs.fx` (1 2 3 4 5 8 7 14 9),
`module-macro-descs-around.fx` (4 9 6 6), `module-macro-conversions.fx`
(5), `module-macro-desc-place.fx`, `module-macro-desc-shadowed.fx`,
`module-macro-desc-escape.fx`.

Built (2026-12-11; the user's, "Yes I think the identifiers in this case
should carry the kinds"), both front ends: a description a module of known
shape opened around the module gives, through its frame too, of the kind
the shape carries: each description of a module's shape now has its kind
where it is known (`shapes::DescKind`, `Shape::Module`'s `descs`' third;
`members`' third in FX-26, a definition of no body, `(define-type t)`,
`(define-effect e)`, `(define-type (f (p k) …))`), read as the frame's
alias reads it, from the binder's definition or `plambda` parameter
(`Shaper::binder_kind`; `macros-tree.fx`'s `binder-kind`) or a
`moduleof`'s `(abs t k)`, `(abs (f (p k) …) k)`; not a `(desc t T)`'s, a
`modnames`' `(abs t)`, nor what the checker gives the shape of from a type
(FX-26's has no effect variable's kind apart from a type's), which stay
refused. The innermost binder decides, a `with`'s over a `plambda`'s, as
the frame's resolution does (before, a `plambda`'s kind was taken where a
`with` nearer gave the name). Two shapes of one module's names are the
same only of the same kinds. FX-26: the shapes' equality moved to
`macros-tree.fx` with the kinds, for room. Choices 106 to 108. Tests:
`macros/module-macro-with-desc.fx` now (1 2 3 4 6),
`module-macro-with-desc-unknown.fx`.

Built (2026-12-12; the user's, "You can do it next, that's fine"), both
front ends: the kinds in a shape the checker makes from a type too, so a
staged module macro names the stage module's descriptions
(`%stage-type`'s shape): an abstract component's kind from its variable's
(Rust `abs_kind`; FX-26 `k-abs-kind`), a constructor's parameters named
`%p0`, `%p1`, … (none for a region, a place, a size or a convention, which
no abstract component is yet: both checkers refuse one); a
defined description's from its `Lam`, its own parameters, an effect if
its body is one, else a type of none (`desc_kind`; `k-desc-kind`). (The
paragraph before's "FX-26's has no effect variable's kind apart from a
type's" was wrong: no abstract component is an effect in either checker.)
On every staging machine, `fx-ast-eval` too since its stage is checked by
a front end of its own (§346). Choices 117 to 119. Test:
`programs/stage/module-macro-kinds.fx` (41 3 4 5 7 8 9).

Found (2026-12-10), not fixed: `(select m (listof t))`, of any module (a
`module`, a file's load, a `let`'s), is refused "`(select m t)`: `m` is
not bound here", where `(select m t)` is read; a typed part of a
module's macro would want it, its contract `(select m T)`.

## 342. A program that starts with no kernel words (the user's, 2026-12-09: "Yes this all sounds fine", to recording it)

R6RS's library starts from what it imports, `(import (only (rnrs) …))`;
Racket's module from its language. Here a program could say it starts
with none of `#%fx`'s words, or only those it names, so a client's own
keyword set meets nothing of Fixpt's at all, not only where it binds the
word (§341). Needs §341's step 2 (the forms as `#%fx`'s exports) first;
then an implicit prelude a file may opt out of. Not designed: what a file
of no prelude writes to reach `define` itself, and how module files and
the REPL say it.

## 343. The register compilers differ on a type test of a quoted list's part (found 2026-12-09, testing §341)

`every_test_program_has_the_same_register_code` fails for
`(define* f (subr spin (int) (listof int acyclic)) (lambda (n) (list (if
(symbol? (car '(a))) 1 0))))`: the FX-26 register compiler's word has 40
fields, the Rust one's 38; `(null? (car '(())))` 41 and 28, `(pair? (car
'((a))))`, `(symbol? (car '(1)))` and `(equal? (car '(x)) 'x)` as
`symbol?`'s. `(symbol? 'a)`,
`(symbol? (car (list 'a)))` and `(car '(1))` alone agree, and so do the
words without register code (`every_test_program_compiles_the_same`). So
a test of a constant's part where a branch is: likely one compiler folds
it and the other does not. Not looked into; no test program had one.

**Done (2026-12-12; the user's, "address all actual bug in FX26"):** the
Rust register compiler took a quoted datum for its value in the heap
(`r_const`'s `quote_at`), whose `car` and `cdr` fold, so `(symbol? (car
'(a)))` tested the constant `a`, and `(null? (car '(())))` was decided
outright; the one written in FX-26 took a quoted datum for an opaque cell
(`rc-data`), and folded neither. Now a quoted constant is known as its
cell, emitted as before (interned, or its `eqv?` plan), and as what it is
made of, constants, which `car` and `cdr` fold (`regcode-types.fx`'s
`rc-quoted`; `regcode.fx`'s `r-quoted-shape`, `r-unquoted`). Test:
`datum/quoted-part-test.fx` ((1 0 0 1); `rust_compiler.rs`'s
`every_test_program_has_the_same_register_code`, 113 fields and 94
before).

## 344. Regions and places, `plambda` and `lambda`, beside how types reach values (`eqv?` and such) (the user's, 2026-12-10: "double check the design of region vs place when it comes to plambda vs lambda, and compare it to how types are reflected into the value space for things like eqv? and such (I think)")

To review, not yet looked at. A region is a description, erased at run
time; a place (`(place p)`) is its value, which code that allocates there
is given: a `plambda` binds a region over its body and is instantiated
by `proj`, and a `(p place)` parameter or `(rlambda …)` carries the place
as a value (`placing-in`, `rcons`, `place-of`, §340). Types reach values
by another road: `eqv?`, `identity-of`, `data->bytes`, the mapping stores
and `reify-*` are forms because the checker writes a description of the
type into the call (keys.rs, `Datum`), which erased polymorphic code
cannot supply, so none of them is first-class (`CLAUDE_CHOICES.md` 40);
`eqv-by?` takes the evidence, `(identity k)`, as a value instead.

Questions: whether the two should be one design, a description's value
passed as evidence where code needs it at run time (a place for a region,
an identity or a rep for a type), so that `eqv?` and the others could be
standard procedures taking it implicitly as a place is, or explicitly as
`eqv-by?` does; whether `plambda` over a region and a place parameter are
both needed, or one is the other's elaboration; what instantiating at a
region variable does where a place is wanted; and what §341's step 3 left
as forms that such evidence would free.

## 345. The typed cells' verifier: a module a call makes, its frame keeping a hidden abstract type, in a global's item (found 2026-12-11, testing §341)

`macros/module-macro-frame-global.fx`: `mk` makes a module that hides a
generative type `g` and a value and a function over it, which its shown
macro names, so its frame holds them and its type keeps `g` unnamed, `(abs
%hidden:g type)` (choice 93). `(define n (module (define inner (mk 9))))`
runs and both checkers accept it, but the verifier's `program` word fails:
the stored module's type, as the verifier makes it, has the hidden type
manifest, `(desc %hidden:g g)`, which it does not find within the
checker's `(abs %hidden:g type)`. With `g` shown (`(abs g type)`), or `n`
bound by a `let`, or `(define n (mk 9))`, every word verifies; so does the
same frame written by hand. Since the frames (fb69f33c); found by §341's
descriptions' test, which reaches the module through a `let` instead.
Listed in `typed_cells.rs`'s `KNOWN_GAPS` until fixed.

**Done (2026-12-13; the user's, "address all actual bug in FX26"):** the
verifier packed a module's value at an abstract type only at the module
itself (`packed_at_witnesses`), and took a type the value's module type has
of that name, manifest, as needing no witness, which plain subtyping then
refused. Now each of a module type's values that is a module is packed
too, at what the value of that name has, and a manifest type of the name
is the witness itself (`typed_cells.rs`); the subtyping after checks the
rest, so a witness found wrongly can only refuse. `KNOWN_GAPS` is empty;
`macros/module-macro-frame-global.fx` verified.

## 346. Sessions on the evaluator: checked by one front end, run as another parses them (found 2026-12-12; the user's, "should we consider a rewrite or refactor of the fx-ast-eval machine?")

On `fx-ast-eval` a session's step is checked by the checker written in
Rust (`sessions.rs`, "evaluated"), which hands back its forms as text; the
evaluator parses them again with the program's front end's parser and no
checker behind it, and runs that parse with no facts of it
(`eval-core.fx`'s `ev-session-tops`). One text expanded twice, by two
front ends, the one checked and the other run: what expansion takes from
the checker (a module macro's shapes) and what running takes from it (a
module reshaped by `extend` or `include`, a blobref's layout, an
`identity-of`'s description) may differ or be missing. `stage` had the
same seam and was moved onto a front end of its own (2026-12-12:
`conductor.fx`'s `stage-runs`, choice 109). The compilers' machines check
a session's steps with an FX-26 front end of the session's own
(`sessions26.rs`, `session-step-of`); the evaluator's should run what that
checks, its facts with it, as staged code now does. Then `fx-ast-eval`
runs on FX-26 alone, as `rs-scheme-vm` does on Rust.
**Done (2026-12-12; the user's, "And after this, do §346"):** the
session's own front end (the one the compilers' machines check with)
checks each step on `fx-ast-eval` too, and keeps what each step it keeps
and does not compile runs (`checked-tops`) with what its checker found
(`eval-sessions.fx`'s `eval-keep!`); the evaluator takes them and runs
them in the session's globals as `run-checked-more` runs a form's
(`eval-core.fx`'s `ev-session-ran`, `ev-runs-in`), a commit's when the
program calls `go`. `%session-eval-check` and `%session-eval-ready` give
back only the session's number (`(sum run n)`); the program's front end
holds each session's front end by number (`eval-session!`, given it by
`sessions26.rs` when it makes it) and tells it, before each step, how far
it has numbered trees (`eval-session-sync!`), so that no fact of one is
taken for the other's, as `stage`'s front end does. Gone: the texts the
evaluator read and parsed again (the seeds, the commit's re-run texts by
name, a session's syntax read before each), the evaluator's loads for
them (`%fx26-session-eval-loads`, the session's fields for it), and the
Rust checker's evaluated mode (`sessions.rs`): `fx-ast-eval` keeps
sessions on FX-26 alone, and refuses them where its front end is not
compiled. Test: `stage/session-checked-facts.fx` (a module macro, `extend`
in an expression and in a definition committed, used after: on the
evaluator "unbound variable `a`" before; 41 321 defined 321 41 on every
staging machine). docs/fx26.md; CLAUDE_CHOICES.md 135 to 138.

## 347. A runtime declares its own write barrier: the convention's `barrier` clause says only "cards" (high priority; Kayak's request, `docs/requests/fixpt-runtime-chosen-barrier.md` on their `main`, C815, 2026-12-12; the user's, 2026-12-12: "add this as a new high priority todo")

**High priority** (the user's). The native convention's `barrier` clause
(`docs/research/declared-conventions.md`, "barrier") states one
mechanism, Fixpt's own: after a store of a value into a heap object, mark
the byte for its card, `(barrier (cards state cards) (card-shift 9) (mark
1))`. Which barrier a heap needs is its collector's choice, though. kayak's
collector is generational, with a precise remembered set of slots, and
marks its old generation incrementally, snapshot-at-the-beginning. So its
barrier runs *before* the store, while the slot still holds the old value,
and is told the slot's address and the new value: `kc_remember(slot, new,
state)`, which keeps every register and never collects. Its fast path is
in line: a fixnum over a fixnum, or a non-pointer stored while no marking
cycle runs (a per-thread word in the state), does nothing. A card marked
after the store cannot meet this: by then the old value is gone. So made
code that stores into an object it is given (`made-code-x86_64/
allocated.fx` first, whose card mark `convention.fx` reads from the
clause) cannot run correctly on kayak's heap. kayak lends made code no card
table meanwhile, so a card mark fails loudly, and will not emulate cards.

What they ask (the shape is ours to choose):
- a declaration that can say "before the store, call this routine with the
  slot's address and the new value", and state the routine's register
  contract (theirs keeps all and never collects: no stack map at it);
- `fx26:convention.fx` reading that form, and `made-code-*/allocated.fx`,
  and every program that makes code that stores, emitting whichever the
  declaration says, so one program runs on either runtime;
- the supported-set comparison ("Accepted, or refused") treating the form
  as part of the convention: a program written for cards is refused by a
  runtime that declares a routine, and the reverse.

Their suggestion, close to the clause's own principle ("routines, not
inline sequences, are the contract wherever … too intricate to
standardise"): make the obligation the convention's own operation, *a store
of a value into a field*, with the barrier part of its lowering, so that a
generator emits one operation (a `convention.fx` helper in place of
`x86-store` plus a hand-written card mark), leaving room for a declared
fast path (the tag tests the `values` clause already states, a read of a
marking word through the state, then the routine). A plain call before
every pointer store would be correct for them, only slower.

Where to start: the clause's reading and writing in `convention.fx`
(`cx-get cs "barrier"`, the `cards`/`card-shift` product, `cv-par
"barrier"`); the generated declarations (`native-arm64.conv`,
`native-x86_64.conv`, from `fixpt-native`'s tables; `fixpt-native/tests/
convention.rs`); the card marks the made-code programs emit
(`made-code-x86_64/allocated.fx`, `made-code-arm64/allocated.fx`); and
Fixpt's own emitters of the card mark (`fixpt-native`'s `direct/x64.rs`,
`direct.rs`, `x86_64.rs`, `arm64.rs`, `cellular/x64.rs`, `state.rs`;
`arm64.fx`), which stay Fixpt's choice for its own heap. As with every
Kayak report, fix the general rule here rather than their instance
(`kc/x64.kfx`'s `x64-barrier` is their side). Design to discuss before
building.

Discussed (2026-12-12), the user: "For the most part, I trust your
judgement. We don't need to ask kayak for permission to put scratch
registers in the protocol. However, you should build in the inline support
at the outset; in practice all real world barriers have an inline and an
out of line component".

Built (2026-12-12). The clause has a second form, `(barrier (before-store
(entry state F) (in (slot R) (value R)) (keeps all|general)) (skip …)
…)`: a routine before the store, given the field's address and the value
in registers the declaration names, never collecting, unless one of the
`skip`s, tests in line tried in order, holds. A test compares terms (`eq`,
`ne`, `le` unsigned): the new value, the old, the field's address, an
integer, a tag by name, a state word, a term's low bits, a byte of a
biased table at a term shifted (`docs/research/declared-conventions.md`,
"A runtime's barrier"). It states fixpt's own barrier's test exactly, and
kayak's (a marking word, the old value's tag). fixpt supports both
declarations, generated from its tables (`native-*-before.conv`;
`declare.rs`'s `barrier_before`, the state clause naming `gens` and
`remember`): its `remember` routine (`common_remember` on each machine)
marks what `Heap::set_slot`'s barrier marks (`Heap::remember_at_address`,
`barrier_remember`), keeping every general register. Both checkers accept
either (`NATIVE_CONVENTIONS`; a refusal names the difference from the one
whose barrier is of the declaration's form); `native-conventions` gives a
program every one (the evaluator too). `fx26:convention.fx` reads and
prints the form back, and any state field a declaration names (kayak's
marking word). A store is the convention's own operation:
`fx26:convention-x86_64.fx`'s `cvx-store`, `fx26:convention-arm64.fx`'s
`cva-store`, a constant compared by immediate and each skip's last test
branching to the store. `made-code-*/allocated.fx` stores through it.
Tests: `made-code-x86_64/barrier.fx` (one generator makes `put!` for both
declarations; new strings and fixnums stored into old bloblets, a minor
collection after nearly every store in a nursery of 4096 words; 3000 of
3000 on every machine, and without its barrier the routine's form
crashes on a stale field), `modules/barrier-read.fx` (both read, a
kayak-like one read, a test of no known comparison refused), the
declarations' generation test. Not run: the arm64 twins, type-checked
here only with x86_64's declarations put in their place (this machine runs
no arm64 code). CLAUDE_CHOICES.md 120 to 128.

The checking mode (2026-12-12; the user's "Sure okay", to: "every inline
skip decision checked by the runtime instead of trusted"). The routine's
form may declare a `check` routine, `(check (entry state check) (in (slot
R) (value R) (skip R)) (keeps …))`; code made in the checking mode
(`cvx-store-checked`, `cva-store-checked`) evaluates the skips, puts the
number of the one that held (from 1; 0, none) in `skip`'s register, and
calls it at every store. fixpt's (`common_check` on each machine,
`barrier_check`) runs the heap's own test (`Heap::needs_barrier_at`): a
skip that passed a store the heap needs remembered traps, naming the skip
and the store; none holding, `remember`'s work. A generator asking for the
checking mode of a convention with no `check` is refused. Test:
`made-code-x86_64/barrier.fx`, the checked run 3000 of 3000, and a fast
path read as data that always skips trapping at its first store ("the
barrier's skip 1 passed a store that needs the barrier"), on every
machine. The arm64 twin type-checked here only. CLAUDE_CHOICES.md 129 to
131.

**Done (2026-12-14; the user's, "Is §347 done?"):** built (8d6c8a65) and
its checking mode (90657b00), both on main; kayak moved its pin to
526e4d0e (C818) and declares kc's barrier with it (C819, made code storing
with kc's own). Still not run here: the arm64 twins, type-checked only.

## 348. A native procedure passed where a plain one is expected cannot be called on `rs-scheme-vm` (found 2026-12-12)

Found writing §347's test. A procedure `native-procedure` made, of type
`(subr (conv native) pure (int int) int)`, passed to a parameter of type
`(subr pure (int int) int)`, which the checker accepts (`native ≤ fx`),
and called there: on `rs-scheme-vm` "attempt to call a non-procedure, with
2 argument(s)"; on the cellular and register machines it runs (42). The
VM seems not to make the conversion the checker inserts, or not to call a
native closure through it. A program that keeps the native convention's
type throughout (as `allocated.fx`'s `many` and `barrier.fx`'s `stores`
do) runs on it. Reproduction, a leaf from `made-code-x86_64/leaves.fx`:

```
(define apply2 (subr pure ((subr pure (int int) int)) int) (lambda (f) (f 20 22)))
(if (native-code?) (apply2 (adder)) 42)
```

**Done (2026-12-12):** the lowering converted the native closure to the
program's convention by `%fx26-convert`, which made it a cellular adapter:
a cellular closure, the one procedure the engine cannot call (it calls a
native closure as it is, `vm.rs`'s `apply`). The lowering now converts
only to the native convention (`lower.rs`); to the program's own, nothing.
Test: `made-code-*/leaves.fx`'s last form, the adder passed to `apply2`
(40 on every machine; `made_code.rs`'s `leaves_made_and_run`).
Suspected then, and looked at (2026-12-12; the user's, "it would be good
to know early on if we have a bug there"): the other way, a Scheme
procedure of the lowered program converted to the native convention is
given back as it is, and made code calls what it is given with no test
(`(code-always-runs)`). No bug, by construction: every closure of the
bytecode VM has the `foreign` stub as its code (`Heap::make_closure`'s
`CLOSURE_STUB`), so the jump enters `foreign`, which refuses it ("native
code cannot call back a procedure of the bytecode VM"), as it refuses
the VM's continuations. Test: `made-code-*/callback.fx` (`stubs.fx`'s
made code given a closure of the program's typed native; 43 elsewhere;
`made_code.rs`'s `a_closure_passed_as_native_code_runs_or_is_refused`).
The arm64 twin checked here with x86_64's declaration put in its place.

## 349. `fx-regs-fxjit-nativecc` crashes where every other machine reports a refusal (found 2026-12-12)

Found writing §347's checking mode. `made-code-x86_64/barrier.fx` as
committed with that mode, but with the cut in `wrong`'s definition looking
for `" (skip"` (6 characters) rather than `" (skip ("` (8), so that it
cuts inside the `check` clause and the text read is malformed: on every
other machine the program stops at `wrong`'s definition with
`fx26:convention.fx`'s refusal ("the `barrier` clause is not one a
convention holds: …"); on `fx-regs-fxjit-nativecc` it segfaults, nothing
printed, every time (with and without `FIXPT_NURSERY=4096`). Not the
refusal alone: the file cut after `wrong`'s definition reports it; so does
the file through the next-to-last form; adding back the last form, the
only later one that uses `wrong` (`(code wrong #t)`), crashes it, before
anything is printed. Small programs whose top-level definition fails and
whose later forms use it do not crash. Not yet narrowed further.
**Done (2026-12-12):** not the barrier, nor `fxjit-nativecc` alone.
`fixpt run` stops showing at the first failure, but runs every form
(only a refused one ends the run), and a top-level definition that
failed left its name bound in both checkers, its global holding no value
of its type: a later form read it (`rsjit-nativecc` crashed on the same
file with the failing form placed differently; at the REPL, on both
native machines, the second use panicked; the cellular machines gave
`#<cellular-word undefined>` as an `int`). Now the session breaks a
failed definition's names in both checkers (`break_failed`: the Rust
checker's `break_global`, the FX-26 checker's `k-break-all` by the new
entry `check-break!`), so a later use is refused: "`x` is broken, as its
definition failed when it ran: define it again to use it". Definitions
that would have run again after it, using it, are not run, and are
broken too, as are the form's own names when a load it hoists fails.
Each checker's break shown to refuse alone (the Rust one's taken out for
a build: the FX-26 checker refused the use on every machine tried).
Tests: `redefine.rs`'s `a_definition_that_failed_breaks_its_name`
(lowered and compiled), `fixpt-cli`'s `failed_definitions.rs` (every
machine, run whole and at the REPL); the file of the report runs to the
refusal on every machine. `docs/fx26.md`, "Redefinition"; CLAUDE_CHOICES.md
132 and 133.

## 350. A runtime keeps its heap pointer in registers, and states its allocation's fast path (high priority; Kayak's request, `docs/requests/fixpt-heap-pointer-register.md` on their `main`, C825, revised C826, 2026-12-13; the user's, 2026-12-14: "This sounds good", to the design below)

The native convention pins the state, fuel, stack limit and code distance
(`convention.fx`'s `cv-registers-of`); made code allocates only by calling
`cons` and `bloblet`. kc keeps the heap's next free word in `r12` and its
end in `r13` for the whole of a run and bumps in line; its collector's
routine gives both back moved. For kcrt to declare the convention kc's
code really uses (so that made code calls kc's closures directly, not
through a stub into `foreign`, and kc's emitter reads its allocation from
the declaration), a declaration must say where the heap's next word and
limit are, and the fast path in line.

The design (2026-12-14):
- An `allocate` clause: where `next` and `limit` are and in what unit,
  `(next (register r12) bytes) (limit (register r13))` for kayak's,
  `(next (through (state top)) words (base (state words))) (limit (state
  alloc-limit))` for fixpt's own (`direct/x64.rs`'s `bump`), so that one
  generator emits either and the fast path is tested here.
- Registers so named are *threaded*, not pinned (their draft's "as it
  found them when it returns" is wrong: a callee that allocates moves
  `next`): at every call, return and routine they hold the current values;
  a call in made code may change them, and every routine that may collect
  (`cons`, `bloblet`, `poll`, `foreign`, `overflow`) gives them back.
- The convention's own operation, `cvx-alloc` / `cva-alloc`: the bump and
  its test in line, the header from the `values` clause, the routine
  otherwise; a size past a declared cap always the routine. An object made
  in line is whole (header and every field) before the next call that may
  collect.
- fixpt's runtime supports both: a declaration with the pair in registers
  (`native-*-regheap.conv`), its routines' entries moving them to and from
  the `top` cell, so a `made-code-x86_64` program allocating between calls
  runs under both, with a small nursery so collections move the heap.
- A checking mode, as §347's: each routine that may collect checks that
  `next` and `limit` lie in the nursery, trapping and naming the call.
- The checkers take the clause as part of the convention: a program for
  one form is refused by a runtime that declares the other.
- Region allocation stays fixpt's own; the arm64 twins type-checked only.

Superseded in part by §351 (2026-12-14), which this is now phase A of:
`docs/research/convention-states.md`, Q9's "A" (the declaration's states,
homes and translation, routines in every state, the return points' table,
the generators' loads, saves and allocation in line, both checkers
accepting and refusing where states differ; kayak's heap pointer is a
runtime value of one state there, no home). What follows was the first
design.

It waited on §351 (the user's, 2026-12-14: "Let's settle the model first"):
on fixpt's runtime a procedure of the registers' form cannot be called as
a native closure, nor call one, since fixpt's code keeps the heap pointer
in a cell and uses `r12`/`r13` as scratch; "fixpt's runtime supports both"
above is wrong as written until the model says how the two meet.


**Done, phase A (2026-12-14; the user's "Go ahead with A"):** the
declaration's `heap` clause (`(next place … (home place …))`, `(limit …)`;
a place a register, `(state f)` or `(through (state f))`, `(index 8
(state words))` an index's translation), which may be left out, meaning the
first convention's; fixpt's own declarations state theirs, in the home.
fixpt supports a third declaration on x86_64, `native-x86_64-held.conv`:
the next word and limit in `r12` and `r13`, required and ensured by every
call and routine, its routines fixpt's but giving the next word back first
and taking both again before every way back (`x64::held_save`,
`held_load`; `held-cons` … `held-trap`). Both checkers accept it, and refuse
its name in any type until §352 (`DScope::ConvHeld`, `ds-conv-held`).
`fx26:convention.fx` reads and prints the clause; `convention-x86_64.fx`'s
`cvx-bump`, `cvx-heap-load`, `cvx-heap-save` (arm64's `cva-…`, type-checked
only). Tests: `made-code-x86_64/heap.fx` (both states, every machine,
100000 deep with a 1024-word stack cache and a 4096-word nursery; the
entry's save left out, or the held code calling fixpt's own `cons`, makes
it fail), `made-code-arm64/heap.fx` (its twin, fixpt's state only,
type-checked here with x86_64's declaration in place), `checker.rs`'s
`declared_conventions_alike`, `made_code.rs`'s read-back of the held
declaration, the generated declarations. Run by the test: `held-cons`,
`held-poll`, `held-overflow` and the underflow into held frames; not run
by any test: `held-bloblet`, `held-foreign` and `held-trap`, built as the
others are (no held code in A calls them: no value of the held state can
be given to it, and `build` makes no bloblet and fails nowhere). No table
of return points' states (CLAUDE_CHOICES.md 143). CLAUDE_CHOICES.md 140
to 147.
## 351. Convention states: what a call assumes on entry, what it establishes on exit (the user's, 2026-12-14: "we need a way to specify that some of the properties can only be assumed to hold on entry, and the called routine may then trash their state. And other routines will make *different* assumptions, and do the work to establish the desired invariant on exit. And with this in place, we may need to associate distinct convention states with different *continuations*")

A design to settle point by point with the user, then checked for
coherence as a whole: `docs/research/convention-states.md`, its questions
Q1 to Q9 (what a property is, the modes, continuations, types, mixed
stacks, establishing a property, routines, `cellular` and `native`, where
it lands). Found by §350.

**Settled (2026-12-14):** each question decided with the user, then the
pass over the whole ("Coherence"), which amended three answers (scratch
registers a third kind, references in them never across what may collect,
`register-roots` a request a runtime may refuse; the state register of no
home; a home only of a value a runtime has two states of). Built in two
phases: §350 (A) and §352 (B), the second straight after the first.

## 352. Conversions between convention states (phase B of §351; the user's, 2026-12-14: "Why wait on phase B?", and "Yea" to doing it straight after §350)

`docs/research/convention-states.md`, Q4, Q8, Q9: where a procedure of one
state is given where another is expected, the checker inserts an adapter
(loads from the homes, the call, saves to them; a shuffle of a call's own
values), in both checkers and the evaluator written in FX-26, as it does
between conventions now; `fx` takes a native procedure of another state
through one, at the default states. Built of §350's parts. Kayak's
feedback on §350, if it has come, folded in first.

**Done (2026-12-14; the user's "Yeah do phase B"):** the held state a
fourth convention in types (`Conv::Held`, `cv-held`), named by the
`define-convention` that binds the held declaration, printed `native-held`.
Where it meets the program's own, both checkers convert, as between
conventions: an argument, a binding, a result, `(convention C e)`; a call of
a held procedure converts its operator (`note_call_conv`, `k-note-call`); as
`fx`, out of it (`native ≤ fx` free only of the default state). A
convention binder ranges over the program's own state: solved to `native`
by a held procedure (then converted), `proj` at it and a held procedure
converted to a bound binder refused. `%fx26-convert`'s operand the arity
times 8 plus what it is made (`fixpt_runtime::runtime::convert`: 3 into
the held state, 5 and 6 out of it), `Runtime::adapt` an `AdaptTo`; the
adapters `x64::held_adapter` (stub frames; out: registers loaded, the
call, the next word saved; in: the reverse), kept by globals. No table of
return points' states (CLAUDE_CHOICES.md 151). Found by the test: a body
the REPL in the native convention kept to inline into later forms lost
its conversions there (their facts are per form); a body with a
conversion, a reshaped module or a `stage`'s code is now never copied, in
both compilers (`room`, `c-room`; §354 for other facts). Tests:
`made-code-x86_64/states.fx` (`made_code.rs`'s
`procedures_of_another_state_called_and_given`: `walk`, held made code
calling the program's procedure, which allocates, between pairs it makes
in line, 20000 deep in a 4096-word nursery and a 1024-word stack cache,
called directly, as `fx`, as `native`, through a polymorphic procedure and
from a small procedure's body, every machine; the bytecode VM refusing the
call back as always), `checker.rs`'s `declared_conventions_alike` (both
checkers alike: types naming it, conversions, the two refusals).
CLAUDE_CHOICES.md 148 to 156. x86_64's only: arm64's runtime has one state.

## 353. A cache image is not made of its sources alone: it records how many collections moved objects (found 2026-12-14, by §350's debug suite)

`fixpt_heap::image`'s meta section holds the heap's `move_count` (8 bytes
at offset 400 of an image), which is how many collections moved objects
while the image's heap was built: so it depends on how the run that built
it collected, not only on the sources. The front end's image made by the
first `fixpt` run after a build is the shared cache's for that build
(named by `FIXPT_BUILD_HASH`, which leaves out the profile, §265); made by
a run with `FIXPT_NURSERY=4096` (a made-code test run before the suite's
prewarm), its `move_count` differed from a prewarm's, as did the bootstrap
image made from it, and `shared_caches.rs`'s
`a_debug_and_a_release_prewarm_make_the_same_caches` failed: the two bytes
and the checksum, nothing else. Either the image leaves the count out, or
says why a reader needs it and makes it the same however it was built.
Look first at what reads `move_count` back from an image.

## 354. What a body kept to inline into later forms reads of its own form's facts (found 2026-12-14, by §352)

The REPL in the native convention (`compile-note-inline!`, and the
specializing and unrolling beside it) keeps a small procedure's body and
compiles it into later forms, whose code facts are theirs: the FX-26
compiler's tables are set per form (`c-set-facts!`). `c-record-inline`
resolves a kept body's `extract`s first (`c-resolve-extracts`), and since
§352 a body with a conversion, a reshaped module or a `stage`'s code is
never kept (`c-room`). Not yet looked at: each other fact a body's code may
read (`datum` of bloblet operations, `n-keys` and `n-eqv-plan`, `n-equal`,
`n-plain-fx`, `n-frozen-define`, `n-apply-shares`, `n-call`, summaries):
for each, whether its absence makes the code wrong or only slower; resolve
the first kind into the body as extracts are, or keep the body whole.


## 355. The FX-26 expander's writer wrote a `utf8` and a bytevector as `#u` (Kayak's report, 2026-12-15) — Done

`macros-written.fx`'s `datum-text`, which writes an atom as text the
reader reads back (`syn-text`), knew null, symbols, keywords, strings,
characters, integers, `f64`s and booleans; anything else, a `utf8` and a
bytevector among them, it wrote `#u`. `syn-text` writes a procedural
macro's transformer as text for phase 1 (`define-procedural`), so a
transformer holding `#u8(…)` or `#utf8"…"` was refused by the FX-26 front
end (`fixpt check`: "argument 1 is a unit, where a (bytevectorof r) is
expected"), the Rust one accepting it; and it writes a use as text where
the runtime calls no transformer itself (`Runtime::procedural` None, the
`apart` branch), where such a use reached the transformer as `#u`. Done:
both written by `%written`, as `write_syntax` does (`#utf8"…"`, `#u8(…)`);
an atom of any other kind an error, not text of something else. Tests:
`procedural/byte-constants.fx` and `byte-uses.fx` (both expanders alike,
`macros_both.rs`), and `phase1.rs`'s
`the_expander_written_in_fx26_writes_a_use_as_it_reads`, with no
`Runtime::procedural`; each failed with the old writer.

## 356. An imported macro's expansion holding `()` ended the FX-26 front end (Heist's report, 2026-12-16) — Done, but for 3

Heist's `docs/requests/fixpt-imported-macro-empty-list.md`: a use of a
file's macro whose expansion holds `()` (kit's `loop` with no bindings,
`(lambda () …)`, a type's `()`), `fixpt check` and `compile-file` failing
"cellular word: car or cdr of a non-pair". FX-26's syntax has two `()`s,
the atom the reader makes and `(lst nil …)`, which templates and the
parser make (`(lambda () x)`); `macros-words.fx`'s `kernel-heads-fixed`
(097acc36, §341 5 C), walking what a file's macro made, took the head of a
list of no items (the Rust twin's view of `()` is no list). Done:
1. It, `quoting?` (`kernel-paths-plain`, `modules-made`,
   `any-names-macro?`), `app-headed` and `word-begun` take a list of no
   items as it is: each list walk of the expander's that took `(car items)`
   looked at (a sweep of `macros*.fx`), the others safe (a use, a dotted
   list, a length tested first).
2. Test: `import-with-syntax/empty-list.fx`, `main-empty-list.fx` and
   `empty-list-module.fx` (`import_with_syntax.rs`'s
   `an_imported_macros_expansion_may_hold_an_empty_list`: every machine,
   `check`, `check --module`, `compile-file`; `macros_both.rs` too).
3. Asked if cheap. `compile-file` of a file no module file, compiled as a
   program's, now says why it was none (a note, `fasl_notes`; `fasl.rs`'s
   `a_file_compiled_as_a_programs_says_why`), rather than hiding it; not
   refused, since which refusals are the front end's own faults is not
   typed (CLAUDE_CHOICES.md 159). Not done: a trap in the native front end
   saying the word it was in. `FIXPT_FRONT_END_CELLULAR=1
   FIXPT_TRAP_WHERE=1` names it (here `kernel-heads-fixed`'s lambda).

## 357. `display` and `write`, by the static type; `rep-of` (the user's, 2026-12-16)

Settled with the user, 2026-12-16 ("okay this sounds good"):

- `(display e)` and `(write e)`, of type `unit`: a failed write ends the
  run. `write` as Scheme's (strings and characters quoted and escaped, a
  symbol between bars where it would not read back), `display` their
  text. No `print`: a printer of a program's own, or multimethods, later,
  perhaps as macros.
- What is printed is by the static type, at each use: reader data as
  Scheme writes it; a sum, a product, a tuple as the expression that makes
  it, `(sum #:done 5)`, `(product (#:x 1) (#:y "a"))`, `(tuple 1 #\a 2.5)`;
  a procedure `#<procedure>`, a module `#<module>`; an abstract type's
  value, outside its module, `#<t>`, `t` the label its module declares (its
  interface's, not a binder's), and inside it by its representation; a
  value of a type variable `#<?>`. **Output never depends on a binder's
  name**, only on values and the labels of types.
- Printing reads what it prints: a call's effect is `(io stdout)` and a
  read of each region of the argument's type.
- `(rep T E)`: a description of `T`, a first-class value, `E` (static only,
  phantom) the effect of reading through it, the reads of `T`'s regions.
  `(rep-of T)` makes one, as `identity-of` does; `(rep-of a)` of a type
  variable, or of an abstract type outside its module, an opaque one.
  `display/type` and `write/type`, `(poly ((a type) (e effect)) (subr
  (maxeff (io stdout) e) ((rep a e) a) unit))`, procedures, first-class.
  `(display e)` is `(display/type (rep-of T) e)`, `T` the type of `e` as the
  call is instantiated (as `eqv?`'s operand is described, `keys.rs`).
- Later, not now: a module's own printer for its abstract type (a rep's
  node holding a procedure, as `%keys-t` says how a table compares one);
  the checker finding a `(rep a e)` in scope for `(rep-of a)`. A
  constraint on any later walk of reps that refines a value's type
  (`typecase` on a rep): a rep of an abstract type its module gave out
  would let a client take its values apart.

Steps: 1. `display` and `write` as `%display`, `%write`, their first
operand the description (both checkers, the runtime's primitive, the
evaluator written in FX-26, every machine) — **done** (`shown.rs`,
`k-note-shown`, `fixpt_runtime::show`, `ev-shown`; `docs/fx26.md`,
"`display` and `write`"; CLAUDE_CHOICES.md 160 to 167; tests: `fixpt-cli`'s
`io.rs`, `programs/io/display-*.fx`, and `fixpt-fx26`'s
`programs/io/display-*.fx`); 2. `(rep T E)`, `rep-of`, `display/type`,
`write/type` — **done**: not built on `reify-type`'s `(typerep T)`, which is
evidence of a type's text for staging (exact, naming binders, its named
types needing their definitions at run time to print), but a rep of its
own, generative type 29, its value the description of step 1. `(rep-of
T)` is `((proj %rep-of T))`, of no operand: its description noted at the
call (`n-shown`, `rep_of_call`, `k-rep-typed`), which the compilers give
it, run as `(%identity-of d)`; the type `(rep T E)` set by both checkers.
`display` and `write` now run as `(display/type d e)`, `(write/type d e)`:
`%display` and `%write` are gone, which closed a hole of step 1 (a
program calling `((proj %display int) '(5 (x 1)) 7)` was accepted, and
the printer read a fixnum as a product, the heap panicking). `rep-of` a
reserved word (`native-reps.fx`'s parameter renamed). CLAUDE_CHOICES.md
168 to 173; tests `io.rs`'s `a_rep_prints_as_display_does` (every
machine), `fixpt-fx26`'s `programs/io/rep-reads.fx`, `rep-forged.fx`,
`rep-named-only.fx`, `rep-show.fx` (its words verified).

## 358. A description operand a program writes (found 2026-12-16, §357) — Done

`(identity-of T)` is read `((proj %identity-of T) 0)` (Rust) or `'(0)`
(FX-26), the operand made `T`'s description where it is checked; so are
`data->bytes`, `bytes->data` and the mapping files' forms. A program may
write the call itself, its operand any datum: the Rust checker replaces
the operand, but the compilers written in FX-26 and the evaluator find
the checker's description by the operand's place (and the evaluator only
where the operand is `(0)`), which a program's own operand need not
match. `((proj %identity-of int) '(5 (x 1)))` given to `make-mapping` ran
on `fx-cells-rsinterp` and `fx-regs-rsjit-nativecc` with the program's
description, the runtime's table panicking (`eqtable.rs`, "no
description has code …"). To do, as `rep-of` is made (§357): each such
form read with no description operand, the description noted at the
call and given by the compilers, so that no program writes one; the
`data->bytes` family checked the same way, whose descriptions say how
bytes are read back as values.

Found wider while doing it: `(proj %eqv? int)` with a datum of a
program's crashed the runtime's tables on every machine of them,
`rs-scheme-vm` too (the Rust checker described `%eqv?` only named
alone); a description written as a variable, not a quote, was passed on
by the compilers written in FX-26 even for `identity-of`. **Done**
(2026-12-16, the user's "go ahead"): `identity-of`, `eqv?`, `data->bytes`,
`bytes->data` and the five mapping file and store forms read with no
description operand, their standard types without the `datum`; both
checkers note the description at the call as `display`'s is
(`NodeFacts::shown`, `n-shown`; `keys.rs`'s `note_keys`, `shown.rs`'s
`note_described`, `k-identity-of`, `k-eqv-keys`), `%eqv?` under a `proj`
too; every compiler and the evaluator give it first
(`cellular::DESCRIBED`, `run_as`, `c-described?`, `ev-described?`), an
`eqv?`'s made its plan. The position-keyed fact `n-keys` and every
substitution by place (`c-quoted`'s, `c-quote-keyed`, `ev-keys-in`) are
gone. The verifier types such a call as its standard type with a datum
first, its instantiation recorded at a call through `proj` too
(`described_inst`). CLAUDE_CHOICES.md 174 to 177. Tests
`programs/datum/identity-of-forged.fx`, `eqv-forged.fx`, `data-forged.fx`
(refused), `programs/run/described-proj.fx`; `equal.rs`'s
`descriptions_are_the_checkers_on_every_machine` (every machine).

## 359. A name a type shows, `#:show "…"`; `rep-named` (the user's, 2026-12-16)

The rest of §357: what an unknown type prints as, not undermining hygiene,
for reasonable introspection. Each place a type is made or bound may carry
a string it shows, `#:show "…"`: `define-generative` (and a datatype's
type, if it is to print whole), a `moduleof`'s `abs` item, `(abs t type
#:show "counter")`, and a `poly`'s (and a `plambda`'s) binder, `(poly ((t
type #:show "elem")) …)`. A value of that type, where the type is known
only as it, prints `#<counter>`; without `#:show`, as today: a generative
type by its declared name, an `abs` by its label, a binder `#<?>`. A
string, not a name, so no renaming reaches it; fixed by the definition,
never by an instantiation, so parametricity holds. Where the name lives:
where the type's identity is made, so for a sealed module's abstract type
the module type, not the `define-type` it seals, which is transparent.
Part of the type: an `abs` item compared by its label and its `#:show`,
`poly` types alpha-equivalent only with the same kinds and `#:show`s
(never binder names), since printing follows the type the checker holds
at the call, and a name ignored in comparison would print as which side a
solver kept. (A seal of an abstract type restates its `#:show`: refused
otherwise, as the comparison is, CLAUDE_CHOICES.md 180.)

And `(rep-named S r)`, a rep printing `#<S …>` around `r`'s printing, so a
module exports `(rep-named "counter" (rep-of t))` for code that has `t`
only abstractly (a functor's parameter): `#<counter 7>`. **Done**
(2026-12-16, step 1 of this entry's three, the user's "Do §359"): `S` a
string value, `pure`; the description `(15 S d)`, a runtime primitive,
last (`%fx26-rep-named`), the evaluator's printer alike; and the module's
exported rep documented (`docs/fx26.md`, "Reps"). Test `io.rs`'s
`a_named_rep_prints_its_name`. Steps 2, `#:show` on `define-generative`,
and 3, on binders and `abs` items: **done** (2026-12-16), as one, a module's
`define-generative` being its `abs`: a type variable's attribute
(`Arena::set_show`, `k-shows`) copied to each variable made of it (a
module's path variable, a functor call's own), and a top-level generative
type's (`Generative::show`, `k-gen-shows`); read by both parsers (the FX-26
parser's `(%show "text" T)` for a `define-generative`), printed in types,
kept by reps, compared in `poly_sub`, `module_sub`, a `plambda`'s check and
the verifier's, and printed by `display` (`shown.rs`, `k-shown-of`).
CLAUDE_CHOICES.md 179 to 186. Tests `io.rs`'s `a_type_shows_what_it_says`
(every machine), `fixpt-fx26`'s `programs/io/show*.fx`, through `reps.rs`'s
round trips. Not done: a datatype's type printing whole by a name.

Found while discussing it, to document: a module may already export
`(rep-of t)` of its abstract `t` as a `(rep t pure)` (inside, `t` is its
representation; `rep` invariant), which prints the representation (run on
every machine, 2026-12-16).

Both front ends, the evaluator written in FX-26, every machine; not
started.

## 360. `materialize`: one way to make a run-time value from what a phase knows (the user's, 2026-12-16)

Each value made from what only a phase knows grew its own way: `(identity-of
T)`, `(rep-of T)`, `eqv?`'s witness, `display`'s description, the data and
mapping file forms' descriptions, `(place-of @c)`, `stage`'s code, the
`reify-…` forms' (with run-time evidence besides), and the expander's
quoted syntax. §358 found one such way forgeable while another was not. One
form, `(materialize KIND T…)`: of no operand; its value noted at the call
and given first by every compiler and the evaluator (as `n-shown` is now,
`cellular::DESCRIBED`), so that no program writes it; each kind giving its
datum and its type, and its refusals. The surface forms kept as its
definitions: `(identity-of T)` is `(materialize identity T)`, `(rep-of T)`
`(materialize rep T)`; the hidden ones sugar, `(eqv? a b)` `(eqv-by?
(materialize identity T) a b)`, `(display e)` `(display/type (materialize
rep T) e)`, keeping what they run as (`eqv?`'s plan, `eq?` where the type
says).

**The phase is the kind's, not the design's** (the user's): which phase
gives a kind's value (the checker, the expander, a later one) is said by
that kind alone; nothing in the form, the fact or the compilers' rule
assumes the checker made it, nor that its type came from checking. First
round: the checker's kinds. The expander's (quoted syntax and the like): to
do, fitting the same fact and rule. `reify-…`: a materialized part with
its run-time evidence, if it fits. Steps: within, first (one form, one fact,
the hidden calls as sugar, no change to the language); then `(materialize
KIND T…)` written by programs once the kinds settle.

Step 1, the user's "Go ahead" (2026-12-17), the design agreed: one node,
not a reserved call; one fact keyed by it; one rule on every machine;
the hidden operations protected by their types (taking an `(identity T)`
or a `(rep T E)` as an ordinary operand), not by a list of names. In four
commits, each through the release suite:

1. Done: the node, its fact and its rule, for `identity-of` and `rep-of`.
   `Exp::Materialize { kind, ty }` (`MatKind`), FX-26's `e-materialize`
   and `x-materialize`; `materialize.rs` and `k-materialized`; run as
   `(%identity-of 'd)` everywhere, register code included, the verifier
   taking the cell at the node's type (`%materialize`). `%identity-of`
   and `%rep-of` name nothing now (`CLAUDE_CHOICES.md` 197–200).
2. Done: `display` and `write` forms, as `eqv?` is, read as
   `((with #%fx display/type) (%materialize rep _) e)`, `_` told its type
   as an argument needing telling is (`told_materialize`, `k-made-told`);
   named as a value refused, the user's choice (a value of either was
   taken and failed on every machine) (`CLAUDE_CHOICES.md` 201–203).
3. Done: `eqv?` given an `identity` node told its type, `(%eqv? w a b)`;
   the data and mapping file forms a `data` node, a `(datarep T)`
   (generative type 30; a mapping's of `(pairof K V const)`), not an
   identity, their description being data's. Each operation takes its
   witness as an ordinary operand of its type, so a datum given for one is
   refused by type. Nothing is given a description first any more, so the
   old machinery went with it: `DESCRIBED`, `run_as`'s described branch,
   `identity_of_call`, `described_inst`, `eqv_keys`, `k-identity-of`,
   `k-note-shown`, `c-described?`, `c-shown-ran?`, `ev-described?`,
   `ev-shown-args` (`CLAUDE_CHOICES.md` 204–208).
4. Done: `%identity-of` kept as the runtime primitive's name only (the
   compilers', `lower::STANDARD`, `standard.fx`); the evaluator's
   unreachable `%identity-of` prim gone; `note_described` now
   `note_materialized`; the comments that said "given a description
   first" say what is made.

So step 1 of this item (within) is done, 2026-12-17. Closed there, the
user's "Okay" (2026-12-17), what was left looked at: `place-of` makes
nothing from what a phase knows (it runs as the heap's place), `reify-…`
takes run-time evidence, and `stage` runs code at run time, so none is a
kind, and each stays an operation. The written form `(materialize KIND
T…)` adds nothing over `identity-of` and `rep-of`, and would let a program
make a `datarep`, which nothing needs: not built, unless asked. The
expander's kinds (quoted syntax and the like) go with
`docs/requests/macros-as-typed-procedures.md`'s quotation, designed with
it.

## 361. A `listof` where a recursive union of `nil` and pairs is expected (found 2026-12-16, §359; the user's "Yes") — Done: a mistaken finding; the refusal says why now

Found by me as a missing rule; it is not. `(define-type v (mu w (oneof int
(oneof nil (pairof w w @t)))))`: a `(listof v @t)` where a `v` is
expected is refused, rightly. Pairs at `@t` can be written, so their
contents are invariant: were the list a `v`, `(set-cdr! y 7)` through the
`v` would leave `xs`, still a `(listof v @t)`, with a tail of `7`. The
rule for a union on the left, a pair that may be `nil` split, the tail
compared coinductively, both checkers had: it holds for frozen pairs,
`(listof v acyclic)` a `v` of `acyclic` pairs. The evaluator's `val` has
pairs at `@v`, written, so `rep-named`'s description is built of `val`'s
own pairs, a cons chain (`eval-core.fx`, `; cons-chain:`).

What misled me was the message, two types and no reason (the user's,
2026-12-17: "improve the error message so that you don't make the same
mistake in the future"). Where only what a place that can be written
holds keeps a type out, both checkers now say so, and where: a second
comparison with those places covariant, as frozen pairs are, which, if it
succeeds, names the first such place of its derivation (one noted in a
try that failed forgotten with it): `Checker::loosened`, `held`,
`loosened_note`; `k-loosened`, `k-held`, `k-loose-kept`,
`k-loosened-note`. A pair's head or tail, a reference's, an i-cell's or
an array's contents:

```
a v is expected here, and this is a (listof v @t)
  a pair at @t can be written, so what it holds must be the type expected,
  not one within it: in its tail, a (listof v @t) where a v is expected
  (a frozen pair's need only fit)
```

Not built: `(list e …)` checked against what is expected as its conses,
or a `list` typed with a lower bound (`(p type)` holding `nil` and its own
pairs), either of which would let `list` make a `val`; offered, not
asked for.

## 362. Abstraction functions, pure math types, ghost state (The Effectful Fixer's challenge, `docs/requests/abstraction-functions-and-math-types.md`; the user's, 2026-12-17: "more of a moonshot that might better off waiting until we have totally unified with Kayak, since it might be a HUGE job") — Deferred

Five steps, each worth having alone: (1) a sealed type's own
implementation proved, the prover seeing through `#:seal`/`#:unseal`
(today `inc` and a wrong `inc` get the same "not proved"), in a `module`
too; (2) a representation invariant, said where the generative type is
made, owed at each seal, known at each unseal; (3) math types (sequence,
set, bag, finite map) with no run-time representation, a queue of two
lists proved first-in-first-out through `(abs q)`; (4) `old` and cells in
`ensures`, a write-free effect as the frame; (5) ghost state, erasable
code whose effect writes only ghost regions and has no `spin`, then
prophecy. What makes it Fixpt's: effects are already the frame, `pure`
already what a logic function must be, seal and unseal already where an
invariant is owed and assumed. Not started until the unification with
Kayak, unless the user says otherwise.

What the request found that is smaller, a fault each, not the challenge,
and may be taken apart from it, when the user says:

- `fixpt test` refuses the request's first program (`up` declared
  `(subr pure (int) tally)`, "a tally is expected here, and this is a
  int"): a generative type's conversions as `fixpt test` checks them.
- `(lambda (c) (down c))` refused as a logic function's body for reading
  the global `down`, where `(let ((down down)) …)` is taken: a
  conversion's global read as an effect a contract cannot have.
- In a `module`, `(ensures r (= (value r) …))` gives "`r` is not an
  `int`": a member's result of the module's abstract type in a
  proposition.

## 363. A nursery of 4096 words: a forwarding pointer outside a collection on rs-scheme-vm (found 2026-12-17, by an agent updating tests)

`FIXPT_NURSERY=4096 fixpt --machine rs-scheme-vm eval
crates/fixpt-fx26/tests/programs/made-code-x86_64/generated.fx` (and
`run`) panics, `heap.rs:1863`, "no forwarding pointers outside a
collection"; `frames.fx` there fails "attempt to call a non-procedure"
where it says native code cannot call back the bytecode VM. Without the
small nursery, as it should. Before d3e9ab8a's change too (`fixpt run`,
which it does not touch, panics alike). A root not kept across native
code made at run time, likely; to be found with `rr`.

## 364. A macro as a typed procedure over scoped terms (The Effectful Fixer's request, `docs/requests/macros-as-typed-procedures.md`; the user's, 2026-12-17)

A second way to write a transformer, between `syntax-rules` with a
signature and a `datum` transformer: an ordinary procedure over terms
indexed by the scope of their free variables, so that its type is its
signature and the checker proves its scoping once, at the definition
(`poly ((v type))` the hygiene). What Fixpt would add, the bridge: (1) a
term type for FX-26's core syntax indexed by scope, descriptions' binders
included; (2) a use read by the transformer's type; (3) quotation, a
template elaborated to the constructors (where §360's expander kinds go);
(4) a written signature elaborated to such a type, so `define-syntax`
prints one. Layer 3 (terms that know their type) needs GADT refinement
(`docs/research/gadts.md`). So does an equality of worlds proved rather
than promised: until GADTs (§83, N4), a family's eliminator says two
worlds equal by `m-same`, a token the library makes, and casts per
family, sound only while `up-m-same` is private (§83 says what N4 would
change; CLAUDE_CHOICES.md 248). Its separate small report, a walk of a
generative tree of `(pairof tree tree acyclic)` refused as not ending, is
done: the type a conversion gives is kept past it
(`terminate.rs`'s `conversion_result`, `k-sc-converted`;
`programs/terminate/generative-pair-tree.fx`). Next, the user's: a design
for item 4, discussed first.

**Item 4, one checker for macros** (`docs/research/macros-one-checker.md`):
steps 2 and 3 built, shadow mode on by default. What is left before the
flip (step 4: Herman's binding-shape verdicts retired, his walk kept as the
expander's resolver), as of 2026-12-21: over `programs/macros`, the
Kayak snapshot and Heist, no disagreement left but the decided ones, and
about a dozen pieces of work for what is not elaborated (`DONE.md`,
2026-12-21; the research note's "Before the flip"; counts there):

1. **The template's own binders under an ellipsis**: done for `let`,
   `let*` and `lambda`, one binder in each repetition (`DONE.md`,
   2026-12-22). Left: two binders in a repetition, `letrec`'s bindings
   (they refer to binders made after them), a part after the
   repetitions, a group that binds; none met in the corpora.
2. **A use's binder, a list by ellipsis passed whole, or a part not code,
   under an own binder**: done for every case the corpora meet (`DONE.md`,
   2026-12-22). Left: a family's value of three worlds passed whole there
   (its map would change the world its parts are at, not where its
   binders start: checkable, not written), a family whose parts have no
   weakening (`ident`, `lambda-code`, `form`, a binder of a description or
   place), and code from before a list of a use's binders placed past
   them (`my-do`'s `loop`, which Herman refuses); none met but `my-do`.
3. **Description and place binders a template makes itself**: done for
   every case the corpora meet (`DONE.md`, 2026-12-22). Left: one under an
   ellipsis, one named in a description before its binder is elaborated
   (said "not yet", not read as free), and a step back over a use's
   description binder in the walk to it (`m-in` has none: the checker is
   left to judge it, as it refuses or accepts); none met.
4. **Kernel parts the library lacks**: literal parts, families of data,
   own binders in a description around its parts and aliases of kernel
   forms done (`DONE.md`, 2026-12-22), and a use's binder bound in a
   description the template writes, by the kernel's `description-forms`
   (`DONE.md`, 2026-12-23), every such form by its constructor, `restrict`
   and a `select` of a path too, and Herman's walk reading the same table,
   its rules by hand gone (`DONE.md`, 2026-12-23). A `moduleof`'s list of
   names in a template is refused by both, in the same words, a rule of
   labels each holds (`moduleof_labels`). `define` and `typecase` in
   a template (no signature; the walk refuses both) stay not elaborated.
   A family of three worlds passed whole under an own binder (item 2) is
   now what stops `match` (Heist's `kit/match.fx` and its copies) and
   `vmatch`. Not met: a part not data where a datum is wanted (an
   expression or binder under `quote`, which Herman accepts).
5. **A use of a procedural macro in a template**: one of a contract
   elaborated by its signature, one of none refused (`DONE.md`,
   2026-12-23). Left, Heist's records kit (`kit/records.fx`'s
   `define-updater`, and its copies): a use's data part, `fs`, placed in
   the macro its template defines, where
   the defined macro's witness takes every name from outside it as code;
   typing those by the outer parts' own types is the step.
6. **A macro a template defines without a signature**: inferred
   (`DONE.md`, 2026-12-23). Left: one whose transformer writes `...` as
   the template's (`defn-defines-macro-dots`, which Herman refuses), and
   Heist's `label-many-data` (a use's list of labels in the inner
   template, where no expression is wanted).
7. **Odds and ends** (4): `defn-rec`'s mutually referring binders, a rib
   case, `define-data-family`, `ellipsis-every-scope`'s family.
8. **The flip** (step 4), decisions first: whose message when both
   refuse (Herman's recommended: it is in the macro's terms, and the
   tests compare messages); a partial swap now (the one checker decides
   where it elaborates) or the full one after 1 to 7; `with2` flips to
   accepted (decided 2026-12-18), `less?` stays refused by the walk.
   Then Herman's binding-shape checks go, and `FIXPT_MACRO_SHADOW` with
   shadow mode, `macro_trust`'s tests with it.

## 365. A convention's core apart from its variants (kayak's request, `docs/requests/fixpt-convention-core.md` in kayak, `0eaf17fd7c`; the user's "Sure go ahead", 2026-12-18) — Done

Kayak asked for two primitives, `(native-convention-core)` and
`(native-convention-variants)`, so that its `modules/barrier-read.fx` could
test the clauses every implementation shares, and pass on kc as on Fixpt.
The core they named was the roles that do not vary today.

**The change made instead**: which roles are shared is the language's
statement, not each runtime's answer, and `(native-conventions)` already
carries every clause. So `docs/fx26.md` ("A convention's core") states that
FX-26 fixes `target`, `values`, `closures`, `code`, `frames` and `fuel` for
every implementation, the rest each one's to choose; and
`fx26:convention.fx` splits by those roles: `cv-core` (the core, or why a
supported convention's differs), `cv-variants`, `cv-core-roles`. No new
primitive: no change to the checkers, the runtime or the evaluator written
in FX-26, and kc gets the same split from the same library.

And conformity (the user's "Go ahead", after "They're trying to test their
conformity with your implementation", 2026-12-18): since FX-26 fixes the
core, its contents are the language's too. `cv-standard-core` is FX-26's
core for the machine's target, generated from fixpt's tables into
`fx26:convention-standard.fx` (`tests/layout.rs`, `FIXPT_BLESS=1`). Test:
`programs/modules/convention-core.fx`: the implementation's core is the
standard one, clause for clause; each variant holds no core role; each
convention reads whole. It holds on any conforming implementation,
whatever conventions it supports, and on no other: the first version held
of any implementation consistent with itself, which tested nothing of
conformity. Also fixed: `docs/fx26.md` said Fixpt gives two
conventions; on x86_64 it gives three.

Not done: the finer split kayak raised, the argument and closure registers
in the core. It would split the `registers` clause, a change to the
convention's text; a later decision of its own.

## 368. A type name read late, at each use (kayak's request, `docs/requests/fixpt-toplevel-type-late.md` in kayak, branch `work/c929`, `be76769ac1`, a draft; the user's idea, passed on 2026-12-24)

The first ask, the two checkers disagreeing on `#%toplevel` in a type
definition's body, is done (DONE.md §368): it is read where the type is
defined. Left, for the user's review: `docs/research/type-redefinition.md`
(2026-12-24, after the user asked whether a type definition should follow
a redefinition "like a spreadsheet cell", or modules and `dlambda` serve).
It proposes no construct. A type defined again comes under the value
redefinition rule: each form sees the type in force at it, and a
redefinition re-reads the type definitions that name it, then checks again
the definitions that name those (broken where they no longer check, out of
date at the REPL). Code meant for several types uses `dlambda` or modules.
kayak's per-use late mark, `(global-type t)`, is left out, since it gives
a name two meanings at once. The note's "Steps, if taken" are the work.

Small, apart: `fixpt check` drops the "defined as a type more than once"
warning when the program is refused, though it explains the refusal (h3).

## 369. A note lost from a `.fasl`: a top-level form calling a procedure with no register code (found 2026-12-24, by `programs_give_the_same_from_fasls`)

Run from source, a top-level form that calls a global with no register code
(today, one whose body has `bloblet-freeze`) says "; not in the native
convention yet, so `v` runs as cellular code: `define v` has no register
code" (or `lambda@N`, for an expression); run from its `.fasl`, the line is
missing. The callee's own line is in both. Seen with:

```
(define b (bloblet (fields int) @b) (make-bloblet 1 5))
(define g (subr (maxeff (read (globals b)) (write @b)) () int)
  (lambda () (bloblet-ref (bloblet-freeze b) 0)))
(define v int (g))
```

`compile-file --program`, then `eval` with `FIXPT_NO_FASL=1` and without.
Not run against the build before §367's second phase, which touched no
compiler or note; no test program had the shape before
(`bloblet/frozen-region.fx` was written around it).

## 373. Formica: a contract language for FX27, ported from AnTT (the user's, 2026-12-29)

`docs/research/formica.md`: a small cubical type theory in S-expressions,
its kernel written twice, in Rust and in FX-26, and held to AnTT's fixtures.
Only the note is written; its questions (§13) are the user's. In order:
1. The numbered rules, all stages, `docs/formica-rules.md`.
2. The importer of AnTT's core fixtures, sorted by the stage each needs.
3. The kernel, in both: K1 (paths), K2a (plain data), K2b (path
   constructors, indices), K3 (the universe's compositions, univalence).
4. Contracts (the note's §10), from K2a on: the two-list queue first.

## 374. Generative datatypes, in groups (the user's, 2026-12-29)

`generative-types.md`'s G3, never built, asked for again for Formica
(§373), whose data types are generative types. The user's: a keyword, so
that no existing datatype changes; a `define-datatypes` for mutual
recursion; GADTs (§83) kept in view; and, of the two designs weighed below,
the combined one ("yeah, revise §374 to the combined design"). Nothing is
built.

```
(define-datatypes #:generative
  ((tree (a type +))
    (leaf a)
    (node (forest a)))
  ((forest (a type +))
    (fnil)
    (fcons (tree a) (forest a))))
(tagcase t (leaf (x) …) (node (f) …))
```

**Why a group is wanted.** Generative types may not refer to each other
today: `tree` over `forest` and back is refused, "`forest` is not a type",
at the top level and in a module (run at `ea03b377`). Structural ones may,
in any order, as they are declared ahead. A group says which types are made
together, as `define-rec` does for procedures, so nothing need be declared
ahead of its form, and at the REPL the group is one entry.

**Two designs, combined.** With groups of plain generative types as the
core, there is one place new types are made, over any representation, and
one soundness argument; but a datatype is then only a sum behind a
conversion, matched through an unseal, with nowhere to put a GADT's
equations but in `sumof` itself. With datatypes as the core, the checkers
know the variants, but `define-generative` stays a second way to make a
type. So:

1. **One place makes new types**: a group of generative types, written
   `define-generatives` here. It is internal: the reader's expansions make
   it, and a program may not write it. `define-generative` is a group of one.
2. **A datatype's variants are recorded with its type**: the tags, each
   one's members, its constructor. The type's representation is still the
   sum of products, and what looks through a name for safety looks at that.

| form | stands for |
| --- | --- |
| `(define-generative head rep …)` | a group of one, no variants recorded |
| `(define-datatypes #:generative member …)` | a group, each member's variants recorded, and the constructors |
| `(define-datatype head #:generative variant …)` | a `define-datatypes` of one |
| either without `#:generative`, or with `#:structural` | `define-type`s and constructors, as now |

The structural forms do not go through the group: they make no new type,
and must go on referring to each other across forms.

**The group** (`define_generative`, `parse.rs`, made plural). Today it
reserves the name and its slot, reads `rep` with the name in scope, fills
the slot, and checks variance. A group reserves every name, reads every
`rep`, fills every slot, and only then checks each variance, which reads
the others' declared ones. A generative type that names one defined later
is refused as now, the message to say that a group is what is wanted.

**What the record is for.**

- **`tagcase` of the value itself**: where the scrutinee's type is a
  generative type with variants recorded, it is matched as its
  representation is. At run time nothing happens, the conversions being the
  identity. To size change it is the unseal and then the match, so a walk
  that is `pure` through an unseal is `pure` without one.
- **`#:seal` and `#:unseal` may be left out**, as nothing then needs them,
  and no name is made from the type's. Given, each names its conversion as
  `define-generative`'s does. One alone is allowed.
- **Constructors** are let see inside their type (`Checker::inside`):
  `pure`, reading no global. They are otherwise ordinary definitions,
  checked by the ordinary rules.
- **Messages** name the datatype and its variants, not a sum.
- **GADTs** (§83, N4): a variant's equations and hidden types belong to the
  record, so `sumof` never carries one. Not part of this section, but its
  syntax is kept for it: `=>` in a variant, and a list of binders before
  its members, are refused with "not yet".
- **Formica's `data`** is read off the record, one to one.

A `sum` expression at a generative type is refused, as now: only a
constructor makes one.

**Parameters** may take `+` or `-`, in a generative datatype only. Under
N4, one that a variant refines is to be invariant, and a mark on it an
error.

**The keyword is the group's**, not a member's: a group is all of one kind.
`#:structural` says today's meaning aloud, for FX27, where the default may
be the other (`formica.md`, §13, question 6).

**In a module** a generative type is an abstract item, a type variable with
its conversions kept inside (`k-module-abs`, and Rust's), and not one of
the checkers' generative types, so this is a second place to build. Inside
the module the variants are known, and `tagcase` works. Outside, the type is
abstract as now, and is matched only by what the module gives.

- *To decide with the user*: whether a module may show its variants, so that
  outside code matches them while the type stays new. Left out at first: it
  puts variants into module types, and so into their comparison.

**To be shown before it is built**: that the analyses which look through a
name (regions, `letfreeze`, knots, size change) follow a cycle through two
names and end. Each with a test it must refuse. A mistake here is unsound.
So is one in the record: the variants are to be read from the same types as
the representation, once, so that the two cannot differ.

**N4 later, and the unseal.** An unseal gives the plain sum, which forgets
a variant's equations; that is safe, though weaker than matching. A
variant's hidden type has no plain sum to be given in, so a datatype with
one is to take neither conversion.

**To Formica**, a group is one `data` declaration of several types. AnTT's
share their parameters and their level, so a group whose members differ in
parameters cannot stand in a contract as it is.

**Order**, each step in both checkers and both front ends:

1. The tests that must be refused, then the group, at the top level.
2. The group in a module.
3. The record, `tagcase` on it, and the datatype forms (`expand_datatype`,
   `top.rs`; `expand-datatype`, `parser.fx`), with their macro signatures
   (`macros-kernel.fx`) and what a module gives (`module_item_names`,
   `item-names-one`).
4. GADTs, under §83, for which the macro checker (§364) would be a first use.

Tests: `programs/generative/`, with a walk of `tree` and `forest` together
that is `pure`.
