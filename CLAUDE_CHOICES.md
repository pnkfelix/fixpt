# Choices made without asking

Decisions Claude made while working unattended, for the user to review.
Each says what was decided, why, and what the alternative was. Newest
section last.

## No reserved words, step 1 (TODO.md §341; 2026-12-08)

The user's instruction: "Make as much progress as you can; if you find
yourself needing to make a decision or wanting to ask me a question, make
an informed decision and record it in CLAUDE_CHOICES.md".

1. **Where the decision is made: the expander's program walk, not the
   parsers.** A list a kernel's word heads is read by its scope exactly as
   §295 reads a macro's name, then written `(%app word e …)` for the
   parsers. Why: the walk already knows every binder from the kernel's
   signatures, the same source of truth both expanders and `tests/scopes.rs`
   hold to; neither parser has one place where binders are read, so
   teaching both parsers scopes would have meant touching every binding
   form twice. The parsers' own desugarings (`cond` to `if`, …) write
   kernel words that are never rewritten, so they stay the forms: hygiene
   for free. Alternative: rename the binder and its references (the
   `alpha_renamed` machinery) — rejected because messages would show the
   renamed names.

2. **Which forms are walked: those that write some kernel word twice.**
   Aligning every form costs about 10% of the Rust checker's time on the
   macro-free test programs (measured: 644 programs, check 1.76 s, align
   0.19 s, scopes 0.02 s), so I gated it. The gate is obviously sound: a
   binder of a word and a list it heads are two places the word is
   written. I tried narrower syntactic gates and each one missed binders
   (`(lambda (a (if int)) …)`, `stage`'s clauses `(p body …)`).

3. **A list that does not fit its form's signature is read as an
   application until its scope says.** Without this, `(let ((sum f)) (sum
   4))` failed: the walk's first round reads every list as its form, and
   `(sum 4)` is no injection. Only where an expression is (not where a
   definition is), and only as far as `fits` looks (8 lists deep), which
   covers a form's whole binding structure.

4. **A form the walk refuses is left as written**, for the parsers to
   refuse with their usual messages. So a malformed program's message is
   unchanged.

5. **`%app` itself is not shadowable.** It is a `%` name, like the
   expander's other internal names; I did not add it to the reserved
   words, which would have changed what templates may write.

6. **"The program wrote this head" now also means "not at an expansion's
   key".** In the FX-26 front end, forms the Rust expander made arrive with
   a template's parts at provenance ids and expansion 0, so the template's
   `if` looked program-written and was wrongly shadowed (found by testing:
   the FX-26 machines gave `(0 0 5)` where Rust gave `(10 20 5)`). Both
   walks now test: expansion 0 and place below `SOURCE_KEYS` (2^50). This
   applies to §295's macro heads too, where it only makes the two
   front ends agree.

7. **Not done in step 1, left as they were:**
   - a top-level `(define if …)` does not shadow `(if …)` in other forms
     (step 2: a file's top level as its own scope);
   - a macro template's own binder of a kernel word is still refused at
     the macro's definition (templates may not bind reserved words);
   - `else` and `=>` inside `cond`/`case`/`tagcase` are still matched by
     name even where a local binder binds them: `(let ((else #f)) (cond
     (else 1)))` is 1. R6RS would make that `else` a variable. Left for
     the step that makes these words bindings (§341, 2–3), since changing
     it alone would change what existing programs mean.
