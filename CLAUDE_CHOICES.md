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
   - a top-level `(define if …)` did not shadow `(if …)` in later forms
     (done since: item 8 below);
   - a macro template's own binder of a kernel word is still refused at
     the macro's definition (templates may not bind reserved words);
   - `else` and `=>` inside `cond`/`case`/`tagcase` are still matched by
     name even where a local binder binds them: `(let ((else #f)) (cond
     (else 1)))` is 1. R6RS would make that `else` a variable. Left for
     the step that makes these words bindings (§341, 2–3), since changing
     it alone would change what existing programs mean.

## No reserved words, step 2's top-level part (TODO.md §341; 2026-12-08)

8. **I did this part of step 2 before the rest**, because it is what Kayak
   hits: a module file's `(define send …)` followed by `(send x x)` in a
   later item was still read as the kernel's `send` form. Now a word a top
   level defines is bound for the forms after it, as Scheme's top level is.
   The forms before the definition keep reading it as the form.

9. **Once a program defines `if`, its later forms have no way back to the
   kernel's `if`.** That is Scheme's behaviour too. The way back is step 2
   proper, the forms as `#%fx`'s exports (`(with #%fx if)` or similar),
   which I have not started: it is the design you said to discuss.

10. **Which definitions count:** `define`, `define*`, `define-rec`,
    `define-syscall`, `define-optional-syscall`, the same list the Rust
    checker already uses for "names a form defines" (`defined_names_syn`).
    Not counted yet: names an `import` or `include` brings, and module
    parameters (they are modules, so `(m …)` at a head would not be a call
    anyway). Those go with `with` (steps 4–5).

11. **The program's globals, not the standard environment's.** The Rust
    side asks `global_type`, which skips standard bindings; FX-26 asks
    `global-now?`. A standard procedure that happens to share a kernel
    word's name is not affected.

12. **FX-26 module files of no macros get a light pass of their own**
    (`words-headed`), run only if an item defines a kernel word, rather
    than sending every file through `own-each`'s full expansion path,
    which they skip today. The Rust checker rewrites every module file's
    items (`items_heads_written`), which costs nothing when no word is
    written twice or defined.

13. **Every walk of a form is told the words its top level defines**, the
    expander's walks during expansion too (one piece of state,
    `Withs::top_words` / `top-words`, that every program walk adds to what
    is bound around the form), rather than only the final rewrite. Without
    it a macro use inside a list headed by a top-level-defined kernel word
    could be read in the wrong scope, and the test walks (`tests/scopes.rs`)
    refused `(define extract …)` then `(extract 1)`. The Rust expander
    expands a whole program before checking it, so it counts the forms read
    before as well as the globals (`top_words_of`).
