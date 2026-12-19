# Working in fixpt

fixpt is where FX-26, an effect-typed language, is designed and built; its
own tooling (reader, parser, checker, compiler, code generators) is written
largely in FX-26. Start from `README.md` and `docs/repository.md`. The plan
is `PLAN.md`, the backlog `TODO.md` (numbered sections, cited as `§N`), what
is finished `DONE.md`. Research and design notes are in `docs/research/`.

**When a `TODO.md` item is done, remove it from `TODO.md` entirely and move
it to `DONE.md`**, under the same section number. Do not leave it in
`TODO.md` marked "Done". An item done in part moves its finished part to
`DONE.md` and keeps only what is left in `TODO.md`.

## Decisions

- **Discuss designs before big revisions.** Straightforward steps of an
  approved plan are carried through without check-ins.
- **Record each decision made without asking** in `CLAUDE_CHOICES.md`, as
  the next numbered entry, with its reason.
- **Sound by construction.** Argue foundations sound; do not patch per
  observed bug or leave a known hole as "rare". Lift a restriction once its
  reason is gone.
- **Never call a feature available without running it.** Report outcomes
  faithfully, failures with their output.
- **Every feature in both front ends**: the Rust one and the one written in
  FX-26, and in the evaluator written in FX-26 where it applies. Tests
  compare the two character for character (`tests/macros_both.rs` and
  others).
- Faults reported by client projects (Kayak, Heist): fix the general rule in
  fixpt, not their instance.

## Building and testing

- `.fx` sources are embedded in the binary: after changing one, rebuild and
  run `target/release/fixpt prewarm` before running or probing anything.
- Run the full suite with **nextest**, never `cargo test --workspace`. Always
  pass an explicit `--test-threads`.
- Slow steps go through `scripts/timed NAME …`, which predicts the time
  first and records it after; say the prediction before starting.
- Tee command output to a file (e.g. `> out.txt 2>&1`) and grep the file,
  rather than piping straight into a filter. Give `</dev/null` to commands
  that might read stdin.
- **Release suite, before each commit to main**, one chain gated by `&&`:
  ```
  cargo test -q -p fixpt-tidy -- --test-threads 8 &&
  cargo build --release &&
  cargo nextest run --workspace --release --no-run &&
  target/release/fixpt prewarm &&
  scripts/timed suite-release cargo nextest run --workspace --release --test-threads 32 --no-fail-fast
  ```
- **Debug suite, before each push of main:**
  ```
  cargo nextest run --workspace --no-run && cargo build &&
  scripts/timed suite-debug cargo nextest run --workspace --test-threads 32 --no-fail-fast
  ```
- Layout snapshots: re-bless with
  `FIXPT_BLESS=1 cargo test --release -p fixpt-fx26 --test layout`.
- Never edit sources while a suite runs. Never take timings while a suite
  or other heavy job runs; re-run surprising numbers when the machine is
  quiet.

## Helper tools

- **`sexp-edit`** (`target/release/sexp-edit`, in `fixpt-tools`): finds,
  replaces, inserts, moves, renames and deletes definitions in `.fx` files
  by name, refusing an edit that would not read; `check FILE…` re-reads
  files with the real reader. See Editing below.
- **`rr`**, where installed (it is on this machine, beside `gdb`): for
  intermittent or nondeterministic bugs, record runs until one fails, then
  debug the replay, rather than guessing from logs.
- **`scripts/timed`**: runs a named step, predicting its time from earlier
  runs (`~/.local/state/fixpt/timings.tsv`) and recording the new one.
- Profilers and other tools for performance work are listed, by the
  question each answers, in `docs/performance.md`; look there before
  building a new one. Other scripts are in `scripts/`.

## Editing

- **`.fx` files**: make exact text replacements (a script that asserts the
  old text occurs once), or use `target/release/sexp-edit` for structural
  edits; afterwards run `target/release/sexp-edit check FILE…` on every
  changed file. `fixpt-tools` is not a default member: rebuild it with
  `cargo build --release -p fixpt-tools` after reader changes.
- **Tidy's limits** (`crates/fixpt-tidy`): `.fx` files at most 1000 lines
  and 100 columns; FX-26 snippets embedded in Rust at most 4 lines or 240
  characters. Split a file or extract subroutines rather than exceed them.
  A new front-end `.fx` module is registered in `crates/fixpt-fx26/src/lib.rs`
  (`FRONT_END_MODULES`).
- No `rustfmt`.
- `unsafe` only in `fixpt-memmgmt` and `fixpt-native`.
- New runtime primitives go last in `prim.rs`.
- Changes to ownership or lifetime (heap-managed versus immortal) are asked
  about plainly, on their own.
- No bare numbers outliving their call (slot, name or handle numbers): use
  owning handles and private newtypes, not sentinels.

## Git

- Branch before committing; commit or push only when asked or as these
  rules say. Commit messages say whose decision it was and when, e.g.
  `(the user's "Go ahead", 2026-12-19)`.
- Push main to GitHub unasked once the debug suite has passed, as a command
  of its own. Push other branches only when asked.
- Never use `git stash`, and do not touch existing stashes.
- Deleting or overwriting anything not your own scratch files needs
  approval.

## Other repositories and processes

- **Every other team's repository is read-only** (Heist, Kayak and any
  other): read them, never edit, commit or run builds that write into them.
  Requests to them go through their own channels (`docs/requests/` holds
  theirs to us).
- **Kayak**: also never measure against the live checkout
  (`~/Dev/LangPlay/kayak`, under parallel work). Use a clone pinned to a
  commit, moved forward only on the user's word, and say which commit each
  measurement used.
- Signal only processes you started; never touch other sessions' jobs.
- Keep personal details (names, email) out of requests to outside services.
