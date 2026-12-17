# Request to Fixpt: print an expression's type and effect before its value

Status: drafted 2026-12-17 for *The Effectful Fixer*
(`pnkfelix/effectful-fixer`, a book that teaches FX-26 by `fixpt eval`'s
output), at the user's suggestion, for the user to take to the Fixpt
team. Against Fixpt 1ecf96b. Nothing was prototyped; Fixpt is unchanged.

## What happens now

`fixpt eval`, and the REPL, print an expression's value, then what
checking found, on one line:

```
$ fixpt eval job.fx
take : int ! pure                         ; (define take int 500)
500 : int ! (read (globals take))         ; take
#u : unit ! (maxeff (write @vault) (read (globals stash)))
```

That is the reverse of the order in which the three are known. The type
and the effect are found by checking, before anything runs; the value
exists only once the run is over. Three things follow from it:

1. **A reader meets them backward.** The line reads as though the value
   came first and its type and effect were remarks on it. In a book whose
   whole subject is that a type says what code *will* do, the first page
   has to explain away the order of its first line of output.
2. **A slow expression says nothing until it is done.** There may be an
   arbitrary pause between when the type and effect are known and when
   the value is. Printed first, they are on the screen during it; an
   expression whose effect says `spin` would say so while one waits.
3. **A failed run prints a line with a hole in it.** With no value, the
   line starts with the separator, and the failure follows:

   ```
    : symbol ! (read (globals second))
   ! evaluation failed: car or cdr of a non-pair
   ```

   Type and effect first, this is a prediction and then what became of
   it, with nothing missing.

The book also has to say, of the effect, "what it took", which is not
quite true: an effect is what the expression *may* do, said before it
runs (`(count crew)`'s effect has `spin`, and it ends). Printed before
the value, the effect can be described as what it is.

## The prompt

Print what checking found for a top-level expression before its value,
on a line of its own:

```
: int ! (read (globals take))
500
```

and, for a run that fails:

```
: symbol ! (read (globals second))
! evaluation failed: car or cdr of a non-pair
```

- **The first line is written when checking is done, before the form
  runs** (and flushed, where the output is a terminal or a pipe someone
  reads), so that it is seen during a long run. This is the point of the
  change; the order alone, printed at the end, would be half of it.
- **`: T ! E`, the type then the effect, on one line**, is the proposal:
  it is how a type and an effect are already paired in messages and in a
  `subr`. The other layout considered, `! E`, then `: T`, then the value,
  on three lines, reads better when both are long, and puts the effect
  first; the user named both, and either answers the request.
- **A definition's line is as it is**: `take : int ! pure`. It has a name
  where a value would be, the name is known before the definition runs,
  and the effect there is of the defining. (It too could be printed
  before the definition runs, to the same end; a definition that fails
  as it runs would then have said what it was to be.)
- **What a form itself prints** (`display`) now comes between the two
  lines rather than run into the front of the one: `(display "hi")`
  prints `hi#u : unit ! (io stdout)` today.
- **The REPL the same**, since `report` (`crates/fixpt-cli/src/fx26.rs`,
  "what checking found, as the REPL prints it after the value") serves
  both. Where the REPL shows a value early, as one types, nothing need
  change: that is another display.
- `fixpt eval --raw` prints only a value, and is unchanged. `fixpt
  check`, which prints no value, is unchanged.
- The FX-87 and FX-91 front ends print the same shape
  (`crates/fixpt-cli/src/fx87.rs`, `fx91.rs`); whether they follow is
  the team's call. The book uses only FX-26.

## What it touches

- `report` and its callers in `crates/fixpt-cli/src/fx26.rs`: today the
  value is printed and `report`'s text appended; the two swap, and the
  first is printed before the form runs.
- Expected output: files under `crates/fixpt-cli/tests` and
  `crates/fixpt-fx26/tests` that hold `eval`'s lines (about fifteen
  directories' worth mention ` ! pure` or ` ! (read`; not all are
  `eval`'s), and the transcripts in `README.md`, `docs/fx26.md` and
  `docs/research/`.
- Heist: a search of its own files (outside its Fixpt subtree) found
  `eval`-shaped lines only in documents (`docs/survey-fx26-features/`,
  `HOWTO-PLAY.md`), not in its tests' expected output; its runners were
  not read one by one, so that is to be confirmed.
- *The Effectful Fixer*: its text is being revised now to the form above.
  Until Fixpt prints it, the book's checker (`tools/check.py`) rewrites
  `eval`'s lines into it before comparing; it looks at what `fixpt eval`
  prints for `5` to decide whether to, so it needs no change when this
  lands, if the form is the two-line one. If the team chooses the
  three-line one, the book follows.

## Answered (2026-12-17)

Done as proposed, the two-line form: `fixpt eval` (a file's forms each as
it runs) and the REPL print what checking found, `: T ! E` or `name : T
! E`, when the check is done and before the form runs, flushed; then what
the form prints; then the value on a line of its own, or the failure on
the standard error. Where a program's output leaves a line unended, the
next line starts on a new one, so `(display "hi")` gives `: unit ! (io
stdout)`, `hi`, `#u`. FX-87 and FX-91 are unchanged. `docs/fx26.md`,
"What `fixpt eval` and the REPL print"; `CLAUDE_CHOICES.md` 187 to 191.
