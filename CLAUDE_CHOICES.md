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

## Step 2 proper, `#%fx::w` (TODO.md §341; 2026-12-09)

The user's answers to step 2's questions are in TODO.md §341, "Step 2's
questions, answered". What I decided within them:

14. **`#%fx::w` is the form only at a list's head, and only for a kernel's
    word.** Anywhere else it is a path, `(with #%fx w)`: `#%fx::car` is
    the standard `car`, and `#%fx::if` where a value is gets the usual
    "names one standard binding" refusal. Quoted, it is the symbol
    `#%fx::if`. The readers accept `#%fx::n` for any plain name `n`; the
    expander decides what it means.

15. **How it is built: kept as written through expansion, rewritten
    last.** Every scope walk reads `(#%fx::if …)` as `if`'s form, which no
    binder shadows; the final rewrite that writes `(%app …)` also writes
    `(if …)`. So it works the same whether the Rust or the FX-26 expander
    expanded the program, and a template may write it. A `#%fx::if` list
    that does not fit `if`'s shape is left unread and handed to the
    parsers as `(if …)`, so the message is the one `(if …)` gets.

16. **Found by the suite, not fixed, recorded as TODO.md §343:** the two
    register compilers disagree on a type test of a quoted list's part in a
    branch, `(if (symbol? (car '(a))) 1 0)`, with nothing of §341 in it.
    My test program moved its quoted `#%fx::if` check to the top level,
    out of a lambda, to avoid it. Not looked into further.

17. **Order changed: `else`/`=>` before templates binding kernel words.**
    Letting a template refer to a kernel word it binds means a template's
    symbol `else` could fit where an expression is, which makes `cond`'s
    `(else e)` clause ambiguous inside templates. Making `else` and `=>`
    bindings first settles what such a symbol is.

18. **`include` and separate files needed nothing new**, only tests. An
    include's names are globals, so they already shadow. Module files
    compiled or loaded together each have their own top level. `fixpt run
    a.fx b.fx` is one session, like a REPL: `b.fx` sees `a.fx`'s `if` as
    it sees the rest of `a.fx`'s definitions. I left that as it is.

19. **Only program-written definitions count (item 8 of the questions):
    nothing to build yet.** A template cannot bind a kernel word today, so
    a macro cannot make a `(define if …)` whose name it wrote; a use that
    gives the name, `(def-it if)`, is the program's name and counts, as it
    should. This needs care once templates may bind kernel words.

20. **The REPL's note** is one line after the definition's type, for a
    `define`, `define*` or `define-rec` of any kernel word (description
    words such as `read` included): "; `(if …)` calls this definition from
    here on; `(#%fx::if …)` is the kernel's form". Shown at the prompt
    only; `fixpt run`, `eval` and `check` say nothing.

21. **A bug from step 1, found by the separate-files test and fixed.** The
    FX-26 side's scan for what a text loads went by spelling: any list
    headed by `send`, `self`, `receive` and the like loaded the scheduler
    module (`fx26:processes.fx`), shadowed or not. The Rust side loads it
    only when it parses a real process form. Nothing behaved differently,
    but every file loaded afterwards got a different number on each side,
    and the two compilers named its code differently. The scan now reads
    each form after the same kernel-word rewrite the checkers use
    (`kernel_heads_aside`), with the words the forms before define. Its
    unit test had the pre-§341 reading built in, `(lambda ((self int))
    (self box))` loading the scheduler; it now expects a call.

## `else` as a binding (TODO.md §341, step 2; 2026-12-09)

22. **A bound `else` turns `(else e)` into a test clause; there is no
    special message for the `cond` that then lacks an `else` clause.**
    `(let ((else #f)) (cond (else 1)))` is refused with the parser's usual
    "a `cond` must end with an `else` clause"; `#%fx::else` is the way to
    write the final clause. I did not add a hint to that message.

23. **`case`'s `(else e)` under a binder is refused**, since a `case`
    clause has no other shape: "`else` is bound here, so this is no clause
    the form reads by `else`: write `#%fx::else` for the form's". R6RS
    also makes it a syntax error.

24. **`tagcase`'s and `typecase`'s `else` are left alone.** There `else`
    stands where a tag or a kind is written, not where a variable could
    be, so a value binder of `else` has nothing to say about it.

25. **`=>` needed nothing.** No `cond` in FX-26 reads `(test => f)`, and
    the only `=>` a form reads is a kind's `(=> (k …) k)`, inside a
    description: step 3.

26. **How a clause is found: only where a member of the union actually
    writes the word as a literal at that position.** My first version
    took any list headed by a bound kernel word, and the front end's own
    `(e-product (fields fs) …)`, a call's arguments whose first is a call
    of the local `fields`, was read as a clause. The check looks at the
    member's shape (`reads_word`, `reads-word?`).

27. **`#%fx::else` is read as `else` wherever a literal `else` is**, in
    templates and macro uses as well as programs. In a macro use, the
    name `#%fx::else` no longer counts as an expression (as `else` does
    not).

28. **Found, not fixed: a bound kernel word can't be handed to a macro's
    use as an expression.** `(let ((else b)) (when else …))` is refused,
    "`else` is a form's name, not an expression", since a use's
    expression parts are checked by spelling. It goes with letting
    templates bind kernel words (the same check), next.

29. **Two new FX-26 files, to stay under 1000 lines.**
    `macros-params.fx` holds the `module-parameters` binding structure,
    moved unchanged from `macros-nodes.fx`. `macros-words.fx` holds the
    name helpers (`fx-word`, `kernel-word`, `clause-word`,
    `reads-word?`). `macros-nodes.fx` gives both on.

## Templates binding kernel words (TODO.md §341, step 2; 2026-12-09)

30. **The entries in the standard environment were put off to step 5**,
    by your "Yes" (TODO.md §341).

31. **A template that binds `w` and writes `(w …)` is refused, not made
    a call.** Under Scheme's hygiene it would call the template's binder.
    Reading a template's heads by scope, as programs' are, is possible
    but larger; the refusal is sound and says "rename the binder". The
    same for a clause read by `w`.

32. **Value binders only.** A description's binder of a kernel word
    stays refused (step 3 decides those words). `else` and `=>` stay
    refused as binders in templates because they are standard trailmarks
    in the macro system, which no binder may bind; the message is the
    general "is of none of the shapes this part may have".

33. **A template's free kernel word as an expression** (`(+ a sum)` with
    no binder of `sum`) used to be refused where the macro was defined
    ("a form's name, not an expression"). Now it is refused at the use,
    like any other unknown free name in a template: "`sum` is not
    defined at the top level", in the expansion of the macro.

34. **In templates, where a part could be an expression or a form's
    literal word, the literal wins**, as it already did in programs.
    Without this, every template `cond` with an `else` clause would have
    become ambiguous once a template may name a kernel word as an
    expression.

## Trailmarks and macro names bindable everywhere (TODO.md §341, step 2; 2026-12-10)

35. **A trailmark is matched by scope.** Where a binder around a macro
    use binds the trailmark's name, a symbol the program wrote there is a
    variable: it matches no trailmark or form word in the use's pattern,
    and fits an expression or a binder. A template's symbol is still the
    trailmark (hygiene). This also closed the case I found earlier,
    `(let ((else b)) (twice else))`, which works now.

36. **When choosing between a union's alternatives, a trailmark is only a
    trailmark.** A trailmark may now fit as an expression or binder in
    uses and templates; without a strict reading where alternatives are
    told apart, every `cond` with `else` in a template or use would be
    ambiguous (`fits_strictly`, `strictly-fitting`).

37. **A description's binder of a trailmark or macro name stays
    refused**, with the message now saying so ("which no description's
    binder binds"): description words are step 3.

38. **"Bound around the use" includes trailmarks** in the walk that
    finds what binds a use's names, alongside macro names and kernel
    words. Only names bound outside the use count; a use's own binders
    shadow through its expansion, which the walk reads afterwards.

39. **The template refusal's message is general now**: "this template
    binds `w` and writes it where a form or a macro reads it by its name,
    which a template reads by its spelling, not as its binder: rename
    the binder", the same for kernel words, macro names and trailmarks.

## Step 3: the operations that are forms for their typing (TODO.md §341; 2026-12-10)

40. **Which become standard procedures, and which stay forms.** A survey of
    the ~55 (three agents, read only) found 9 a standard type can say:
    `blobref-owner`, `blobref-offset`, `mapping-update!`,
    `session-commit!`, `send`, `receive`, `self`, `icell-get`,
    `icell-put!`. The rest stay forms, each for a reason no `poly` type
    covers: they bind names or take tags, labels or bodies (`spawn`,
    `par`, `pselect`, `extract`, `sum`, `prompt`, `typecase`, …); their
    operands are lazy (`race`, `attempt`); the checker writes a per-type
    constant into the call, which erased polymorphic code could not
    supply (`eqv?`, `identity-of`, `data->bytes`, the mapping stores,
    `reify-*`, most `blobref-*`); no kind ranges over every bloblet, or
    an operand must be a literal (`bloblet-*`, `blobref-variant!`); the
    operand must be a region constant (`place-of`); no type ranges over
    arity (`tuple`, `convention`). All of them are shadowable and reached
    as `#%fx::w` either way.

41. **The kept forms' internal machinery for a converted operation is left
    in place for now** (`BlobletOp::RefOwner`, `RefOffset` and their
    arms in the compilers): typed-cell verification still maps the
    `%suffix-ref-owner` primitive to them. Dead arms to remove once the
    rest are converted.

42. **A standard name whose value a file built in gives.** `send` and the
    other four scheduler operations are procedures of `fx26:processes.fx`,
    which the forms called after loading the file implicitly. A standard
    binding needs that value without the form, so a free reference to one
    (no binder in the form, no program definition of it, past no module's
    names) is written `(with #%fx send)` by the final rewrite, and both
    parsers read that as the file's load, once, and its member, typed as
    the standard `%processes:send` says. Rather than a table entry with
    its own primitive: the procedures are FX-26 code, and this keeps them
    where they are.

43. **A new built-in file, `fx26:prelude.fx`, for standard procedures
    written in FX-26**: `mapping-update!` and `session-commit!`, which
    were syntactic expansions over primitives and take a procedure or
    run one. Typed by `%prelude:` entries, which only built-in files may
    name, as `%processes:` ones.

44. **A free reference reached past what a module opened is left as it
    is** (`(with m … send …)`): the module may give `send`. If it does
    not, the name is unbound there, a refusal; I found no program doing
    this.

45. **A session's handed forms are scanned for their loads as the checker
    reads them** (`loads_scanned`): the scan went by the forms before the
    rewrite, so a free `icell-put!` given as a value loaded nothing on the
    FX-26 side (found testing: `%none` unbound).

46. **Arity messages changed**: `(send a)` was "`(send address
    message)`"; it is now the call's "expected 2 argument(s), got 1",
    as for any procedure. The two refusal tests of `mapping-update!` say
    what they did ("Rejected", any message).

47. **A macro named as a kernel's word is refused only where an earlier
    macro's template writes that word.** Macro heads are looked up by
    name where a template is used, so a later `(define-syntax if …)`
    would silently change what `pick`'s template `(if c a b)` makes. Doing
    it hygienically (each template's heads read with the macros of its
    definition) is larger; the refusal names the macro. Macros defined
    after the new one see it, which is what they meant when written.

48. **A macro use that doesn't fit its signature starts as an
    application** in the walk, as kernel words already did. Found
    testing: `(let ((if f)) (if 5 6))` under a two-argument binder was
    refused in the first round, before the walk learned `if` was bound.

## Step 4: `with` and kernel words (TODO.md §341; 2026-12-10)

49. **Step 4 needed building after all.** I had reported its refusal as
    already holding, from a probe with `send`; with `send` now a
    standard procedure, the probe with `if` showed `(with lib (if 1 2 3))`
    quietly read as the form, failing with "an `if` test must be a bool".
    It now gets the macro rule's refusal, worded for the form, pointing to
    `(lib::if …)`. A head under a local binder of the word inside such a
    `with` is noted too and so refused, a conservative refusal I did not
    narrow (the walk that would know it is not the one that notes).

## Step 5, part A: a `with` of known shape binds (TODO.md §341; 2026-12-09)

50. **The shapes' own walk answers what a module gives**, on the walk's
    nodes (Rust), or by the place of the module's expression (FX-26, whose
    shaper loads after the scope reading and has its own module instances:
    the table is handed to the expander's instance by `given-taken!`).
    Two mechanisms with the same answers; the FX-26 one keyed by place
    because a procedure in a ref needs its effect written out.

51. **A program's earlier forms are shaped ahead of their check** in Rust
    (it expands a whole program before checking any form), only when a
    form has a macro's name heading a list in a module's body. Kernel
    words need none: their rewrite runs at `top_syn`, after the forms
    before were checked.

52. **A module file's items see only the files the program loaded**
    (`%shared:` entries) of the program's top level, besides the items
    before them; a name of the program's is never a module file's.

53. **A macro's name read as an application is written `(%app name …)`**,
    as kernel words already were; needed so the "used before the file
    defines it" check does not take it for a use, and harmless elsewhere.

54. **`alpha_renamed` writes a template's kernel word in a `with`'s body
    as `#%fx::w`.** The scopes test prints renamed programs as text, and a
    template's `if` under `(with lib …)` would otherwise read back as
    `lib`'s.

55. **FX-26's extra walk is skipped by a conservative syntactic test**
    (`given-needed?`): only where every opened module is a name written
    nowhere else in the form, of known shape, giving none of the names
    its body may read by name (the kernel's words and macros' names at
    its heads; every name in it, if a macro's use is there, as a use may
    read any as a trailmark: found by `rust_compiler`, `else` read as the
    trailmark where `lib` gave it).
    It took Kayak's stage 0 from +15% to +3.5%. Making Rust lazy the same
    way was tried and dropped: a body like `(if 1 2 3)` gives the walk
    nothing to find inside the `with`, so the module is never asked.

56. **Pre-existing bugs fixed on the way** (module files): items with
    `#:relied` already written were never walked by the kernel rewrite;
    the used-before check read `#:relied` records as uses; FX-26 read
    module files before the shaper had the loads' files.

## Step 5, part B: aliases, the kernel's words as entries (TODO.md §341; 2026-12-09)

57. **An alias shares the entry; it does not copy it.** `(define-syntax
    again twice)` keeps meaning the `twice` of the moment it was defined,
    even after `twice` is redefined, as R6RS's `(define-syntax a b)` of an
    identifier would. FX-26 keys procedural macros' procedures by name, so
    its alias copies the procedure's record under the new name
    (`procedural-as`).

58. **A kernel form's alias is a macro entry of no clauses**, its
    signature the kernel's, its use rewritten `(#%fx::w …)` with no
    alignment of its own (the form's walk aligns it after). In FX-26 the
    word rides in the entry's poly-binders field (`#%fx::w`, which no
    binder can be), so the entry carries it through every copy of
    `defined` without a side table.

59. **A kernel's form reads its word by spelling or by binding.** Strictly
    by binding, a program that defines its own `else` trailmark would hide
    `cond`'s `else`, but the parsers read the clause by spelling and the
    walk would then disagree with them. Kept as before; a program that
    starts with no kernel words is §342's.

60. **`tagcase`'s `else` not yet by an alias.** The program's walk reads a
    tagcase arm's head as a tag, the same way it reads a `product`'s field
    name, so rewriting an alias there would rewrite field names too.

61. **What can be aliased:** a macro, a trailmark, a syntax type, or a
    kernel word that has a form or definition signature. `#%fx::with`,
    description words and the like are refused with a message, not
    silently accepted.

62. **The Rust expander writes an alias of `else` as `#%fx::else` in its
    output**, since on `fixpt run` and `fixpt eval` the FX-26 parser reads
    what the Rust expander made and never sees the alias's definition.


## Step 5, part C, first piece: a file's macros in its shape (TODO.md §341; 2026-12-09)

63. **Built first: the macros of a module file, not of a `module` form.**
    Files already identify their macros by definition (`%syntax:key:name`,
    what `import-with-syntax` defines them by), so a file's shape could
    carry them with nothing new to name them; `define-syntax` inside a
    `module` form needs a name of its own for each such definition and a
    scope for the module's later items, and is the next piece.

64. **A file's macro members are the `define-syntax`es it shows**, read
    from its forms in both front ends alike: not a macro it re-exports
    from its own `import-with-syntax`, nor one a use of its makes. The Rust
    expander defines more than that (all `define_file` gives) but keeps
    only these as members, so the two front ends read the same shapes.

65. **Members of what `load-module` makes, not of what `load-moduleof`
    describes.** A file's macro names its values through `%shared:key`,
    the one value every load of the file is; a parameter typed
    `(load-moduleof "lib.fx")` may hold another module of that type, so
    expanding by the file's macro there would read the file's values, not
    the parameter's. Such a parameter gives no macros for now; its
    `(clamp x)` reads as an application.

66. **A file's macro's template-written kernel-form heads are written
    `#%fx::w` in its expansions where a macro of the program is named by
    that word** (only there could the word be misread; `#%fx::define`,
    `#%fx::with` and the like are not read everywhere a template may write
    the word), so they stay the kernel's wherever the macro is used. Before, `(define-syntax if …)` after a file's macros
    were defined was refused when one of them wrote `if`; with every
    loaded file's macros now defined by their internal names, that
    refusal would have reached programs that never use them. The refusal
    stays for macros the program has by their own names.

67. **A top-level `(include lib)` of a load of a file that gives macros
    brings them by their names**, exactly as `(import-with-syntax lib)`
    does (a name the program has already refused as there). A module
    file's `include` of an item stays refused as before.

68. **A file whose macros are refused gives none to `with`;** its load
    reports why, at the load, as before. Both front ends.

69. **A module file that opens a module goes through its own expansion
    when a loaded file defines macros** (FX-26: any file the driver read;
    Rust: when the files it loads give one). Only programs with such
    files pay for it.

70. **No message yet for a macro of a module known only at run time.** A
    parameter's or an unknown module's `(clamp x)` reads as an
    application, and the checkers say "unbound variable `clamp`". A
    message naming the cause needs both checkers to know the macro names
    files give; left for the next piece, with `module` forms.

71. **The Rust driver hands the FX-26 front end a file's forms when a
    program or file that opens a module loads a file that defines macros**,
    as it already did for one that says `import-with-syntax`: in a session,
    a file an earlier form loaded is otherwise handed over without its
    forms, and the FX-26 side could not see its macros.

72. **`top-include/include-gives-macros.fx`, not `modules/`:** the
    checker and compiler harnesses run programs without a driver, and a
    top-level `include` needs one; the `top-include` harness has it.

73. **A `module`'s `define-syntax` only in a program's top-level `(define
    m (module …))`, for now.** There `m` is a global, so a macro used
    where the module is opened reaches the module's values as `(with m
    x)`, whatever the use's scope binds; a module in a `let`, a
    module's item or a module file has no such name, and its macros'
    names would need the path the use reached them by. Refused
    elsewhere with a message saying so, in both parsers.

74. **No hidden global for the module.** I first bound the module to a
    hidden `%module:K` too, so that a later `(define m …)` could not
    change what its macros reach; but a top-level redefinition already
    runs again what uses `m` ("every use sees the new one"), so the
    macros follow `m` as any use of it does, and the hidden global added
    nothing.

75. **Each module macro is defined twice**, once for the module's items
    (its names as written, as a module file's own macros see theirs) and
    once for where the module is opened (its module's values through
    `m`), rather than one definition whose expansion asks where it is.
    A clause already carries where its macro is defined, so this reuses
    that.

76. **A module's macros are in force in all its items, before and after
    their definition**, as its values are (a `letrec*`'s): the
    definitions are read first, then the items expanded with them.

77. **A module that includes `m` gives none of `m`'s macros** (only its
    own), as a file gives none it imports: re-exporting is the open item
    from the first piece.

78. **A macro of the module's of a value's name is refused** ("defined
    twice in this module, as a value and as a macro"); so are procedural
    macros, aliases, trailmarks, syntax types and typed parts among a
    module's macros, "not yet": each needs its own look at where it is
    defined.

79. **The hygiene's walk looks past a module opened whose shape is known
    and gives no value of the name** (both front ends): every use of a
    module's macro outside it is inside `(with m …)`, which would
    otherwise refuse each of its template's names. This also applies to
    files' and the top level's macros; it only lets through what the
    shape proves the module does not give.

80. **The FX-26 hygiene moved to its own file, `macros-hygiene.fx`**
    (from `macros-shapes.fx`, which was over its limit), as Rust's is in
    `macros/hygiene.rs`; `macros-shapes.fx` takes the expander's parts'
    instances from it.


81. **An alias among a module's items is of what its name is bound to
    where it is written**, as at the top level: an alias of a macro of
    the module's defined after it is refused, though the module's
    macros are otherwise in force before their definitions (76). The
    alias stands for one entry, which must exist when it is made.

82. **A module's trailmark or syntax type is one binding under both
    names the expander has it by**, so a use outside matches the same
    trailmark a template inside writes; not two, as its macros are.

83. **Every binder that would capture a template's name is renamed**, not
    only the nearest, in both front ends: renaming only the nearest let
    the next one out capture. A `with` of unknown shape beyond the nearest
    binder is now refused as one nearer is, since it would capture once
    that binder is renamed; before, it was passed over.

84. **Inside a `module`, only a binder that is an item's name is refused**
    (renaming it would change what the module gives); one in a value's
    expression, a lambda's or a `let`'s, is renamed as anywhere.

85. **Typed parts among a module's macros stay refused**: their contract
    would be `(select m T)`, and `(select m (listof t))` is refused by the
    checkers for every module today. Filed in TODO.md §341 rather than
    fixed here.

86. **The path a use came by is the module's expression in the `with`,
    `extend` or `include` that gave the macro**, read when the use runs:
    if `P` is reassigned between, the template reads the new module, of
    the same type. A module opened by an expression no name holds (`(with
    (mk 3) …)`) is refused when the template names a value of it, rather
    than bound to a fresh name, which would change when `(mk 3)` runs.

87. **A top-level module's macros take the path too** where one opened
    them (`(with p …)` after `(let ((p m)) …)` reads `p`); the global name
    stays for the uses a top-level `(include m)` brings, which no `with`
    gives. This answers part of step 3's open question for the cases
    that have a path; the frame's slots are still to be designed.

88. **Anything a `with` or `include` around a module may give is refused
    in its macros' templates outside it**, whatever that module's shape:
    both front ends treat it alike, rather than read the shapes known
    (which FX-26 reads only after the definitions, form by form).

89. **In its items, a template of an inner module's macro may use a macro
    of a module around it** (as the items have it); outside, it is
    refused as bound around the module.

90. **FX-26's module macros moved to a new file, `macros-modules.fx`**,
    loaded by `macros-imports.fx`, which was near its limit; pure helpers
    moved from `macros-scopes.fx` to `macros-words.fx` and from
    `macros.fx` to `macros-match.fx`, for room.

91. **A module's frame holds every value its macros' text writes that it
    hides or that is bound around it**, the text of all its macros, as a
    file's frame does, when any macro is shown: a pattern variable of a
    local's name is held needlessly, a value copied, rather than the
    templates read clause by clause.

92. **A `with` of known shape around a module stays refused** in its
    macros' templates outside it, rather than read the shape: FX-26
    learns the shapes after the module's macros are defined (choice 88's
    reason), and lifting it is a reordering of its own.

93. **A hidden abstract type a frame mentions is kept as `(abs %hidden:t
    type)`** now, the user's decided direction ("the hidden ones' types
    the existential's"), rather than a later piece: without it, a module
    whose shown macro names a hidden value of a hidden generative type,
    accepted before, would be refused for its frame.

94. **Descriptions are not in the frame yet**: a template's type the
    module hides, or a `plambda`'s type around it, is refused where it is
    used outside, as before, to be carried by `%ft:` aliases as a file's
    are.

95. **In a module's items, a template's name means its binder where the
    macro is defined**, the module's item or what is around the module,
    and every binder nearer the use is renamed: a fix of step 2's
    outermost rule, needed by the frame (a parameter it names inside and
    out).

96. **A value a module of known shape opened around a module gives is
    bound around it, in its frame**, by its name evaluated in the module's
    place, rather than reached through the opener's path at the use: one
    rule with a `let` around it, whatever opens it. Supersedes 92.

97. **A description or a macro such a module gives stays refused** in a
    template used outside (as one bound around, choices 89 and 94), and a
    module of no known shape around refuses any name it may give, as
    before.

98. **In a module's items, the captor walk stops at the binder a name
    means**: binders beyond it capture nothing, so a `with` beyond the
    module's own item no longer refuses the use; one between still does.

99. **A macro reaches a module an expression opens by `#%opened`, the
    innermost such `with`'s**, not by a name of the place, so a form
    written out and read again means the same; the binder is named by the
    place, `%opened:start.end`, by the parser alone. A use where another
    such `with` is nearer is refused rather than given a second name.

100. **Its abstract types are shown `opened:start.end..t`** in messages,
    byte offsets of the expression, rather than the expression's text:
    the binding's name, as `%with:path`'s shows its path; readable text a
    later step if wanted.

101. **The shapes' walk reads `#%opened` as the module the innermost
    `with` of an expression around opens** (`Res::Opened`), mirroring the
    parser's `let`, rather than the expander writing the `let` before
    expansion, which a kernel word rebound or a template's `with` would
    complicate.

102. **A module's descriptions reach a template through its frame by
    aliases of their own, `%ft:t`, as a file's frame holds them**, the
    kind read from the definition, or a `plambda`'s parameter `(t type)`
    or `(e effect)`; a shown one is `(select P t)`. A description whose
    kind the expander cannot read (one a module of known shape gives, a
    place, a region) stays refused, rather than the checkers taught an
    alias of any kind.

103. **The innermost binder around decides**: a description name whose
    innermost binder around the module has no kind a frame holds (a
    place) is refused, not aliased to an outer binder of its name.

104. **A generative type's conversions are hidden values of the module**
    to the expander (the module's type never gives them), so its frame
    holds them; before, a template's `down-g` was the top level's.

105. **FX-26's checker keeps its own stack of expression-`with`s'
    names** for `#%opened` in a `select` (`k-opened-stack`, pushed in
    `k-resolve-with`), as it reads types from syntax itself, rather than
    the parser rewriting the types it hands on.

106. **A description's kind in a shape is the alias's ingredients, not a
    checker kind**: whether an effect's, and a function's parameters `(p
    k)` as written (Rust `DescKind`; FX-26 a definition of no body,
    `(define-type (f (p k) …))`, compared by its names), read from the
    same syntax the frame's alias is made from, rather than a kind the
    checker infers, which the expander runs before.

107. **Shapes from checked types carry no description kinds yet**, in
    both front ends: such a description stays refused. Not for want of
    the kind: an abstract component is a `type` or a type constructor
    `(=> (k …) type)` in both checkers (Rust's "for now"; FX-26's
    `k-abs-usage`), so the checkers know each one's. (A first rationale
    here, that FX-26's checker could not tell an abstract effect from a
    type, was wrong: no abstract component is an effect in either.)
    Carrying them is the next step, with a program that reaches the path.
    (Superseded: 117.)

108. **A `moduleof`'s `(desc t T)` has no kind in its shape**, though `T`
    may say it (`int`, a `dlambda`): its kind is the checker's to infer;
    an `(abs t k)`'s is written. Refused, with a test, rather than
    guessed from `T`'s form.

## `stage` on the evaluator checked by a front end of its own (TODO.md §346; 2026-12-12)

The user's, asked whether `fx-ast-eval`'s architecture was at fault: the
evaluator ran staged code as its own parser read it again, after the Rust
checker had checked the same text; agreed to move it onto the FX-26 front
end the compilers' machines stage with, ahead of the description kinds
(parked on a branch, to be rebased onto this).

109. **The evaluator's stage front end is made in FX-26, lazily, through a
    hook**: `front-end-entries`, where the evaluator is made, cannot name
    `make-front-end`, which follows it (no forward reference at top
    level, tried); so `eval-core.fx` is given an entry that calls what a
    ref holds, set once by `make-eval-stage!` (after `make-front-end`),
    which Rust calls at the first staging with the standard environment
    (`stage.rs`'s `eval_stage_given`). Not Rust passing the checked trees
    through a primitive: the standard environment's types cannot name the
    checker's (`k-run`, `k-facts`), and the evaluator would take them on
    trust. Typed in FX-26 from end to end: the entry's type,
    `ev-stage-full`, is checked where the front end makes it.
110. **The evaluator's effect grows by `checking`**: the checker's state
    (`@t`, `@k`), what making a front end allocates, and the checker's
    own escapes, `(goto @z)` and `(goto @y)`, which it catches but which no
    type shows caught (a `prompt` masks no region a free variable names).
    As `parses` and `reading` were added for the parser before.
111. **Trees numbered past the other front end's**: the evaluator matches a
    fact by its key alone (`ev-at-is?`), and in `path` mode a key is the
    parser's count, each front end's its own; the stage front end's count
    is set at least to the program's front end's before it parses, and
    the program's moved past the stage's after (`stage-runs`, `walked`).
    Found by `staged_code_sees_the_modules_included`: the program's own
    forms after a staging took the staged code's facts. A first try,
    reading each staging's text at places of its own, did nothing, places
    being in no key; withdrawn. `digest`, `full` and `validate` run the
    stage tests' probes alike.
112. **`%stage-check` is now `%stage-wrap`** (and `stage_check`
    `stage_wrap`), renamed in place in `PRIMITIVES`: it no longer checks,
    only wraps the text, fills the rep's holes and lists the loads.
113. **The `made` arm of the shared staging path is refused, not cast**,
    where the evaluator's entry narrows it (`stage-runs`): one path for
    both, compiled only when `run` is false, rather than two copies of
    the read, parse and check.
114. **The conductor's top-level entries are a file of their own**,
    `conductor-entries.fx`, last of `FRONT_END_FILES`: the conductor was
    67 lines past 1000. Moved whole, unchanged.
115. **Rust's shaper gives a lambda's parameter the shape of a procedure
    type known by name** (`%stage-type`'s), as FX-26's `param-of` did,
    brought here from the parked description-kinds work so that a staged
    module macro runs on `rs-scheme-vm` too, as the new test asks.
116. **Supersedes `CLAUDES_CHOICES.md`'s "Text, as `stage` there"
    (2026-10-31)** for `stage`: facts now go with staged code; a
    session's steps still go as text, with none (§346).

## Description kinds in shapes made from checked types (TODO.md §341, C's rest; 2026-12-12)

The user's: "You can do it next, that's fine", of carrying description
kinds in shapes made from checked types, in both checkers, with a program
that reaches the path (staging's `%stage-type`). Rebased onto the
evaluator's stage change, so `fx-ast-eval` runs it too.

117. **Shapes from checked types carry kinds** (superseding 107): an
    abstract component's from its description variable's kind (Rust
    `dvar_kind_known`; FX-26 `k-dvar-kind`), a type's or an effect's, or a
    constructor's `(=> (k …) r)`; a region's, a place's, a size's or a
    convention's none, as an alias of it has no form to be written in.
    Untested, and unreachable for now: both checkers refuse an abstract
    component of any kind but a type or a constructor (tried: `(abs r
    region)`), so an effect's is unreachable too.
118. **A constructor's parameters are named `%p0`, `%p1`, …**: the
    checker keeps an abstract constructor's kind, not its binder's
    parameter names, and the alias `(define-type (%ft:f (p k) …) (f p
    …))` needs names; `%` names no program writes, so none is captured.
    Rather than keeping the written names in the checker's types.
119. **A defined description's kind is read off its `Lam`**: its own
    parameters' names and kinds, and an effect's if its body is an
    effect; anything else a type of no parameters. Rather than asking the
    checker's kind inference, which the shapes' code does not reach.

## A runtime's own write barrier (TODO.md §347; 2026-12-12)

The user's, on the design: "For the most part, I trust your judgement. We
don't need to ask kayak for permission to put scratch registers in the
protocol. However, you should build in the inline support at the outset".

120. **The routine is declared in the `barrier` clause**, `(before-store
    (entry state remember) (in …) (keeps …))`, not in `routines` as first
    proposed: a barrier's alternatives stay one clause of one role, which
    the comparison (clause by clause) and the reader (a sum) both take
    whole; the `routines` clause, which kayak's runtime declares as ours,
    is unchanged.
121. **The inline part is `skip`s of comparisons over terms**: each skip a
    conjunction, the skips tried in order, the first that holds going to
    the store; `eq`, `ne`, `le` (unsigned); terms `new`, `old`, `slot`,
    integers, `(tag t)`, `(state f)`, `(low t k)`, `(byte (state f) t
    k)`. The smallest set that states both fixpt's own barrier's test and
    kayak's fast path; `(low t k)` rather than a mask, which arm64 cannot
    encode in general. Comparisons stop at the first that fails, so a
    read can be guarded.
122. **fixpt supports two whole declarations**, the second its own with
    the routine's barrier, whose skips are fixpt's own barrier's test and
    whose routine marks as the heap's barrier does; the state fields that
    one reads (`gens`, `remember`) only in it, so every declaration
    written so far (kayak's kcrt's among them) is accepted unchanged.
    Rather than a routine in every declaration.
123. **fixpt's routine `(keeps general)`**, the floating-point registers
    lost, as fixpt's own barrier's call loses them; `(keeps all)` the
    other word, kayak's.
124. **The routine's registers are the barrier's temporaries**: x86_64
    `r11` (slot) and `r9` (value), arm64 `x16` and `x17`; the test
    computes into them, and on arm64 also into the link, whose `blr`
    writes it anyway (the entry is loaded into `x30`). So what a store
    loses is exactly the routine's registers, and arm64's link.
125. **Any state field a declaration names is read and printed back**, in
    its order (`cv-state`'s `names`), so another runtime's (a marking
    word) reads; the product's fields stay for generators.
126. **A standard operation, `native-conventions`**, gives every
    convention supported, rather than programs carrying the second's text;
    `native-convention` unchanged. Both conventions name `native` in
    types: they differ only in what made code does at a store.
127. **The store operation in a module per machine**
    (`convention-x86_64.fx`, `convention-arm64.fx`): `convention.fx` stays
    machine-neutral and the encoders know no conventions. Constants
    compared by immediate, each skip's last test branching to the store;
    terms recomputed per comparison, not shared, for simplicity (a young
    place's store, the common case, costs seven instructions before it,
    fixpt's own barrier six).
128. **A new test program, `barrier.fx`**, rather than running
    `allocated.fx` under both conventions: `allocated.fx` stores into an
    object just made, young, which the first skip passes, so the routine
    would never run; `barrier.fx` stores into objects made old.

## The barrier's checking mode (TODO.md §347; 2026-12-12)

The user's "Sure okay", to building the skip-checking mode.

129. **`check` is a routine the runtime declares, optional, in the
    `barrier` clause**: only the runtime knows its collector's full rule,
    so the check is its own to offer; code asks for the mode, and a
    convention that offers none refuses it (an `error` in the emitter).
    Rather than a mode of the declaration itself.
130. **The skip's number in a third register, counted from 1, 0 for none**
    (x86_64 `r10`, arm64 `x14`): one more register the checking mode
    loses; counted from 1 so that arm64 sets it with one `movz`, no
    negative immediate. The check takes the slot and value in the
    routine's registers, as the printer assumes.
131. **A failed check is the trap of a primitive's failure**, its message
    naming the skip and the store (`LAST_MESSAGE`), from the stub after
    the registers are restored, the call's return the site: the program
    sees an ordinary failure. Rather than a panic.

## A definition that failed (TODO.md §349; 2026-12-12)

The user's "Fix §349".

132. **The failed definition's names broken, rather than the run stopped
    at the first failure**: `run_forms` runs on past a form that failed by
    design (only a refusal ends it), and the REPL must go on after one
    anyway, where the same read crashed. Breaking reuses what redefinition
    already has in both checkers, refuses every later use before it runs,
    and needs no check at each read of a global. A whole program still
    stops showing at the first failure, as before.
133. **What would have run again after a failed definition, using it, is
    skipped and broken too**, with its own reason ("not run: a definition
    it needs failed"), rather than run against a global with no value;
    the failed form's notice then names them as broken, not as run again.
    Defining the name again runs them again, as any redefinition does.

## A native procedure on the engine (TODO.md §348; 2026-12-12)

The user's "Okay §348".

134. **The lowering drops conversions to the program's convention**,
    rather than teaching the engine to call a cellular adapter or making
    `%fx26-convert` know which machine runs it: the engine calls native
    closures itself, and a Scheme procedure is of neither convention, so
    such a conversion has nothing to do there. Conversions to the native
    convention stay as they were.

## Sessions on the evaluator (TODO.md §346; 2026-12-12)

The user's "And after this, do §346, sessions on the evaluator".

135. **The session's front end keeps what its steps run until the
    evaluator takes them**, rather than Rust handing them back through
    `%session-eval-check`: what a step runs and its facts are the front
    end's own types, which the standard environment, where the primitive's
    type is written, does not have. Taking them in FX-26 keeps them typed
    end to end. Kept per step it keeps, taken all at once, so that what an
    earlier step (`m`'s values, a load's modules) kept runs first.
136. **The program's front end holds each session's front end by the
    session's number**, given by Rust when it makes one, and tells it how
    far it has numbered trees before each step (Rust calls
    `eval-session-sync!`), taking the session's count back as the evaluator
    takes its runs: the evaluator matches facts by key alone, as for
    `stage` (choice 109's reason). By number rather than by the session
    value, which the evaluator holds as an array it never looks in.
137. **The Rust checker's evaluated mode removed, with the evaluator's
    loads primitive and the session's fields only it used**, rather than
    kept as a fallback: a fallback would keep the seam §346 is about. A
    machine whose front end is not compiled cannot stage on the evaluator
    either. The primitive went from the middle of `PRIMITIVES`, its number
    only the layout's (blessed again) and `.fasl`s' (made by this build).
138. **`eval-sessions.fx`, a module of its own**, which each front end
    makes of how far its parser has numbered: the conductor was at its
    1000 lines, and the evaluator's half and the session front end's half
    of this one exchange are easier read together.

## The FX-26 checker's interning (TODO.md §209; 2026-12-12)

The user's "address all actual bug in FX26 wrt fx26 language".

139. **Interning begun again only with the arena, the 400 000-entry budget
    gone** (supersedes the user's budget of 2026-10-28, choice 149's "only a
    cache"), rather than entering the base types again after a reset (tried:
    with a budget of 200, both ways, the checkers disagreed on 240 test
    programs): the checker relies on one type being one id in many places,
    and the reset freed only the table, the nodes being the arena's until
    the checker's own reset. Entries now live as long as the ids they map
    to, so nothing that compares by id can be wrong past a size.


## A runtime's heap pointer in registers, phase A (TODO.md §350; 2026-12-14)

Kayak's request; the user's "Go ahead with A", after the model was settled
(`docs/research/convention-states.md`).

140. **The `heap` clause may be left out**, meaning the first convention's
    (the heap in its home, no allocation in line stated), rather than
    required: every declaration written before it (kayak's, the test
    programs') stays accepted, and a generator given one without it calls
    the routines, as before.
141. **A held declaration accepted, its name refused in every type**
    (`DScope::ConvHeld`, `ds-conv-held`: "is a convention of another
    state … until conversions between states are built"), rather than a
    convention of its own in the type system now: no value can have such a
    type, so nothing can call one from code of the default state, nor pass
    one; §352 gives it a place in the types with the conversions.
142. **The held state on fixpt is x86_64's only**, `r12` and `r13` (fixpt's
    own code uses them as scratch); arm64 supports no held declaration.
    arm64's own declaration states its `heap` clause, and
    `convention-arm64.fx` has `cva-bump`, `cva-heap-load` and
    `cva-heap-save`, type-checked here only, as its twin test is.
143. **No table of return points' states in phase A**, though the design's
    phase A named one: nothing in A returns into a held frame but a held
    callee (by `ret`) and the stack cache's underflow, which keeps `r12` and
    `r13` as they are (Rust keeps them across its call-out, and an
    underflow never collects: `quiet`); no continuation or abort can target
    one, since no FX-26 code runs above held frames while no type names the
    state. Built, the table would have been run by nothing. §352 decides
    whether adapters, which do run FX-26 code above held frames, need it.
144. **One rule of modes for the registers a `heap` clause names**,
    required on entry and ensured on exit of every call and routine (`lost-
    across-calls all-but-pinned-and-heap`), rather than the per-routine
    modes of the design's Q7 written out now: no routine needs another
    mode yet; the syntax comes with the first that does.
145. **No size cap in the clause**: fixpt has no separate space for large
    objects, so a request past the limit simply goes to the routine;
    `cvx-bump` takes a constant number of words, and what it makes is the
    generator's to fill whole (its header, if any, from the `values`
    clause) before anything that may collect.
146. **The limit is never given back**: made code never writes it, and
    writing back a stale one would undo a runtime's lowering of it (fixpt's
    `remember` lowers it, for one). Only the next word is saved
    (`held_save`, `cvx-heap-save`).
147. **The routines of the held state are fixpt's, each with the save
    first and the load before every way back** (`x64::held_save`,
    `held_load`; state fields `held-cons` … `held-trap`), rather than one
    wrapper that calls the routine: a wrapper's return address would sit
    where the frames' walkers expect made code's.

## Conversions between convention states, phase B (TODO.md §352; 2026-12-14)

The user's "Yeah do phase B" (2026-12-14), after §351 settled the model.
Decided without asking:

148. **The other state is a fourth convention in types**, `Conv::Held`
    (`cv-held`), bound to the name a `define-convention` of the held
    declaration gives; no keyword of its own, so that only a program that
    declares it (on the machine that supports it) can name it. Printed
    `native-held` where a type is shown.
149. **`%fx26-convert`'s operand is the arity times 8**, plus 1 (to
    `cellular`), 2 (to `native`), 3 (into the held state), 5 or 6 (out of
    it, to `cellular` or to `native` and `fx`) (`fixpt_runtime::runtime::
    convert`), and `Runtime::adapt` takes an `AdaptTo` in place of its
    `bool`: the checker knows the state statically, and nothing at run time
    says it (Q4), so the encoding must carry the direction.
150. **Two adapters, in machine code** (`x64::held_adapter`), each a stub
    frame keeping nothing: out of the held state, `r12`/`r13` taken from
    their homes, the call, the next word given back; into it, the reverse.
    Their code bloblets are made once and kept by globals (`%fx26-held-in-
    code`, `%fx26-held-out-code`), as the native adapter's is.
151. **Still no table of return points' states** (choice 143's question):
    the runtime returns into a frame itself only at a continuation's
    capturer, a prompt's frame or a foreign call's stub, all code of the
    program's own state (an adapter's call into fixpt's state returns to a
    point of fixpt's state, which then loads the registers); every point of
    the held state is returned to by its callee's `ret` or the stack cache's
    underflow, which keeps the registers.
152. **A call of a held procedure from the program converts its operator
    at each call**: an adapter is made per call. A program that calls one
    often binds it converted once (`(define g (subr (conv native) …) f)`);
    `,code` shows the `%fx26-convert`.
153. **A convention binder ranges over the program's own state**: a binder
    solved by a held procedure's type is solved to `native` (the procedure
    then converted), `proj` at a held convention is refused, and so is a
    held procedure given where a bound binder is expected, or converted to
    one with `convention`: the compilers make one copy per instantiation,
    and none of fixpt's compilers makes code of the held state.
154. **Into the held state, any procedure but a native closure is made
    native first** (a cellular closure, and on the bytecode VM a Scheme
    closure, which native code then cannot call back, refused as any call
    back from native code there is).
155. **A body with a conversion, a reshaped module or a `stage`'s code is
    never inlined, specialized or unrolled**, in both compilers (`room`,
    `c-room`): found by §352's test, the REPL in the native convention
    (`compile-note-inline!`) kept a small procedure's body to inline into
    later forms, compiled with their facts, so its conversions were lost
    (the program's procedure given to held code unadapted). True before
    §352 of conversions to `cellular` and `native` and of reshaped modules.
    Whether other facts a kept body's code reads are lost so is `TODO.md`
    §354.
156. **The test is x86_64's only** (`made-code-x86_64/states.fx`), with no
    arm64 twin: arm64's runtime has no second state, so there is nothing to
    convert to there.
157. **`datum-text` refuses an atom it cannot write** (`error`), rather
    than writing `#u` (TODO.md §355, Kayak's suggestion): text that reads
    back as another datum is a wrong program, not a slower one. Every kind
    the reader makes is written (`#u` itself a symbol there); a `utf8` and a
    bytevector by `%written`, the runtime's writer, so the FX-26 expander,
    the machines and `write_syntax` write them alike.
158. **The FX-26 expander's walks take `(lst nil …)` as it is**, each
    guarded where it took a head (TODO.md §356), rather than making every
    `()` one form: both are made on purpose (the reader's atom; templates'
    and the parser's lists), and other walks rely on each.
159. **`compile-file`'s fall back to a program's file says why** the file
    was no module file, as a note, and is not refused (TODO.md §356, Heist's
    ask 3): telling a front end's fault from a refusal would need its
    failures typed, not matched by their text.
160. **`display` and `write` are standard bindings, not forms** (TODO.md
    §357): Heist's editor defines `display` itself, and `write` is already
    an effect's word. Both checkers know a call of the standard binding
    (`standard_ref`, `k-std-op`) and note its argument's type's description
    on the call (`n-shown`); every compiler runs it as `(%display d e)`
    (`run_as`, `c-run-as`, `c-run-args`); the evaluator gives `d` first.
161. **Its own description, not `identity-of`'s**: printing needs a
    product's labels, a sum's tags, and opaque cases (`#<procedure>`,
    `#<t>`, `#<?>`) a key's description refuses. Codes kept apart from
    `eqtable`'s where they mean otherwise.
162. **A union**: of `nil` and one other, that other's (the walk prints
    `nil` as `()`); of reader data (`datum`, `(datumof r)`), walked by the
    printer itself (`(14)`), not written whole by each machine's own
    writer, so that a cycle in data at a region ends alike everywhere
    (datum labels on one, fuel on another, before); else `#<?>`.
163. **An abstract type's label** is what follows the last `..` of its
    variable's name, `m..t` for the binding of module `m` (the declared
    label, never the binder's name); a generative type's values print by
    its declared name everywhere, as it is never unfolded.
164. **One walk, fuel 10000 values**, then `…`, counted alike by the
    runtime's printer and the evaluator's, a list's elements each one.
165. **Mutable containers print their contents** (`#<ref 7>`, `#(…)`), the
    call reading their regions, as I proposed and the user agreed
    ("okay this sounds good").
166. **Under an `allof`**, `n-shown` is compared as `n-keys` is: a body
    described differently under two members is refused. The Rust
    checker's quote is made once per call (`shown_quotes`), outside the
    facts put back between members, so the facts compare alike.
167. **A shown call is a call-out** for the register compilers' leaf
    analysis (`r_collects`, `r-collects-as-is`). And a body kept for a
    later form: the compiler written in FX-26 bakes the description into
    it, `((with #%fx %display) 'd e)` (`c-resolve-extracts`), as it bakes
    `eqv?`'s; the Rust compilers keep no such body (`room`). Found by
    `fx-regs-rsjit-nativecc`, whose register code is made later.
168. **A rep of its own, not `typerep`** (§357, step 2, decided without
    asking, as the step said "build on it if it serves"): `(typerep T)` is
    exact evidence of a type's text for staging, naming binders; printing
    from it would need each named type's definition at run time and must
    never show a binder's name. A rep's value is step 1's description;
    `rep` is generative type 29, invariant in `T`, covariant in `E`.
169. **`rep-of` has no operand**: the description is noted at the call
    (`n-shown`) and the compilers give it, run as `(%identity-of d)`, the
    existing identity primitive, so no program writes a description. An
    operand overwritten by the checker, as `identity-of`'s, was found
    forgeable on the compilers written in FX-26 (§358).
170. **`display` runs as `display/type`**, and `%display`, `%write` are
    gone: the hole of step 1, a program calling `%display` with a datum
    of its own, closed by construction, since `display/type` takes only a
    rep.
171. **`(rep T E)`'s `E` set by the checkers at the call** (`rep_of_call`,
    `k-rep-typed`), the declared `%rep-of` saying `(rep t pure)`; `%rep-of`
    is second class, so no call escapes that. The FX-26 checker takes `T`
    from the call's instantiated type, the same as Rust's resolved `T`.
172. **`rep-of` is a reserved word**, as `identity-of` is; `native-reps.fx`'s
    parameter of that name renamed `rep-for`. Kayak's snapshot uses only
    longer names (`rep-of-nodes`). No rep made of a variable's rep given
    it, nor found in scope, yet: §357's "later".
173. **The typed-cells verifier takes a shown call as the checker
    described it**: `display` at `(t)`, run as `display/type` on its
    description, typed as `%display` was (`display`'s type, a datum
    first); `(rep-of T)`, run as `%identity-of`, certified as `%rep-of` at
    the call's type `(rep T E)` (`note_op`, `op_type`), since an
    `(identity-of T)` at the same instantiation is another type. The
    description is the checker's, trusted as `eqv?`'s witness is.
174. **A description operand is gone, not checked** (§358): rather than
    the checkers refusing an operand that is not the parser's `'(0)`,
    the forms have no such operand at all, the description noted at the
    call and given by the compilers, as `rep-of`'s; nothing finds a value
    by its place any more, so `n-keys` and the substitutions by place are
    removed, not kept unused.
175. **`eqv?` in the same fix**, found while doing it, not in §358 as
    recorded: `(proj %eqv? int)` with a program's datum crashed the
    runtime on every machine with tables, the Rust lowering's too. Its
    description is noted however `%eqv?` is named (alone, under `proj` or
    `the`).
176. **One fact for every described call**: `display`'s, `rep-of`'s and
    the keys' and data forms' descriptions are all `n-shown` (Rust's
    `NodeFacts::shown`), the field's name kept, its comments widened, to
    avoid renaming it across both front ends; the operations listed once
    per language (`cellular::DESCRIBED`, `c-described?`, `ev-described?`).
177. **A described call through `proj` records its instantiation at the
    call** (`described_inst`: the `proj`'s types, then what is inferred
    there), made anew at each check, for the verifier: such a call now
    compiles as the standard operation, not as a call of its value.
178. **`rep-named`'s name is a run-time string**, not a literal the
    checker reads (§359): a string is a value, which no hygiene renames,
    and a rep stays made only from a rep, so the printer still reads a
    value only by its own type's description. `pure`, as `string-append`
    is, though it allocates the description `(15 s d)`.
179. **`#:show` is one attribute of a type variable** (§359), as `distinct`
    is: a module's `define-generative` is its `abs`, a type variable, so
    one mechanism covers it, a sealed `abs` and a `poly`'s binder; copied to
    each variable made of one (`module_var`, `abs_taken`, the verifier's
    unpacking; `k-rename-abs`, `k-abs-own`). A top-level generative type's
    is its own field. Steps 2 and 3 of the entry done as one.
180. **Part of the type, as the design said**: compared where binders or
    abstract types are paired (`poly_sub`, `module_sub`, a `plambda`
    against its `poly`, the verifier's `poly` pairing). So a module sealed
    again must restate its abstract type's `#:show` (the entry had said a
    seal may rename: corrected). A `poly` bound where another is wanted is
    instantiated at the other's binders, an ordinary use, not a pairing,
    so their `#:show`s may differ: its body's printing was fixed when it
    was checked.
181. **Given to a type alone**: a binder of kind `type` (not `data`,
    `region`…), an `abs` of one type (not a constructor, nor several), a
    `define-generative` of no parameters; refused otherwise, one message
    (`SHOW_TYPE_ONLY`). A string; `#:show` again in a `define-generative`
    is its usage error, in both parsers.
182. **How it travels**: in reps, a type binder's third operand (a name,
    where a bound would be, which a type binder has none of) and a
    generative definition's last; in the FX-26 parser, a
    `define-generative`'s representation wrapped `(%show "text" T)`, as
    `#:identity-via-rep` wraps it; in types printed, ` #:show "text"`
    written as the reader reads a string.
183. **The kernel's `define-generative` takes data after its
    conversions**: `#:identity-via-rep` and `#:show "text"`, in either
    order, read by the checkers; a `label data` pattern could not be told
    from `label label data`, a datum matching a keyword. So both parsers
    now take `#:identity-via-rep` and `#:show` only after `#:seal` and
    `#:unseal` (before, the usage error at the keyword): the Rust expander
    read a module's names of such a form placed first, the FX-26 one's
    kernel pattern not, and the checkers disagreed (`#:identity-via-rep`
    first had the same gap; no program wrote it so).
184. **A `plambda` showing otherwise than its `poly` is refused there**,
    by name, rather than falling to the general path, whose message
    (a parameter's type unknown) said nothing of why.
185. **A description notes no read of frozen data** (found by §359's test,
    a fault of §357's step 2): `(rep-of (listof int acyclic))` was a `(rep
    … (read acyclic))`, a read the checkers drop everywhere else (`car` of
    a frozen list is `pure`), so the verifier found a printing word's
    effect beyond its latent. Now `(rep … pure)`, in both checkers
    (`shown_read`, `k-shown-at!`): nothing writes frozen data, so no read
    of it is an effect another part could conflict with.
186. **The expanders' description walks take a binder of four items whose
    third is a keyword**, `(t type #:show "text")`, as one of two
    (`desc_binders`, `desc-binders-from`); any keyword, alike in both,
    the checkers refusing all but `#:show`.

## What `fixpt eval` prints first (2026-12-17; the user's "That request first", of `docs/requests/eval-type-and-effect-first.md`)

187. **The two-line form, `: T ! E` then the value**, of the request's
    two: the one it proposed, the book's checker already tells it apart,
    and a type and an effect are paired so elsewhere. The three-line one
    (`! E`, `: T`, value) not taken.
188. **A definition's line printed before it runs too**, as the request
    allowed: one rule for every form, the session telling the driver when
    a form's check is done (`Told::Checked`) and when it is done
    (`Told::Ran`), so `fixpt eval FILE` shows each form as it runs rather
    than all at the end. The forms a session runs for its own ends (a
    file compiled to a `.fasl`, a definition run again for
    `,rerun-outdated`) are not told (`untold`).
189. **The driver's lines start on a line of their own**: a program's
    output left unended (`(display "hi")`) is followed by a newline before
    the value, which before ran into it (`hi#u`). Known from the runtime's
    two writers to the standard output (`world::note_stdout`); a
    syscall's `write` to descriptor 1 is not seen.
190. **A form that ends the run with `exit` now shows what it printed** and
    its `: T ! E` (it was dropped whole before, though the program's own
    writes, made directly, were not); the status is still `exit`'s.
191. **FX-87 and FX-91 unchanged**: the request left them to the team, the
    book uses FX-26 alone, and their layout is the 1987 top level's,
    documented as such (`docs/repository.md`).

## Saying why what a written place holds is invariant (TODO.md §361; the user's "Ok", 2026-12-17)

192. **How a checker knows the note is true**: the comparison again with
    a written place's contents covariant (`SubState::covariant`,
    `k-cov`); if it succeeds, invariance alone refused it. The place named
    is the first of that derivation whose contents are not the type
    expected both ways, asked as a question of its own; noted before what
    it holds is compared, so an outer place before an inner. One noted in
    a try that failed is forgotten with it: in Rust as `SubState` is put
    back; in FX-26 by its trail then, which the question's at its end
    still holds only if no try that made it failed (`k-loose-kept`).
193. **Which places**: a pair's head and tail (not frozen), a reference's,
    an i-cell's and an array's contents. Not a bloblet's fields, a mark
    key's, a prompt tag's: rarer, and their own wording.
194. **The wording**: "KIND at R can be written, so what it holds must be
    the type expected, not one within it: in PART, a G where a W is
    expected", and for a pair "(a frozen pair's need only fit)", which is
    how to make it fit when the data need not be written.
195. **`check-sub-env.fx` takes `k-name-binders`, `k-same-bounds?`,
    `k-effect-bounds-sub?`, `k-bound-renamed` from `check-subtype.fx`**,
    which the new code took past 1000 lines; they use only what
    `check-sub-env.fx` already includes.
196. **§361 closed as mistaken, not built**: `list` checked as its conses
    against what is expected, or typed with a lower bound, offered; the
    user chose the message.

## `materialize`, step 1 (TODO.md §360; the user's "Go ahead", 2026-12-17)

197. **A node of its own, `Exp::Materialize { kind, ty }` and FX-26's
    `e-materialize` / `x-materialize`, not a call of a reserved name**:
    what a node is made of and what it runs as are then the node's, and no
    compiler finds them by an operator's name. Its fact is
    `NodeFacts::shown` (`n-shown`) keyed by the node, as before by the
    call. Its kind a symbol in FX-26 (`identity`, `rep`) and `MatKind` in
    Rust; a kind's datum, type and refusals are `materialize.rs`'s, which
    calls `keys.rs` and `shown.rs`; `k-materialized` the same in FX-26.
198. **Run as `(%identity-of 'd)` on every machine, register code
    included**, though `%fx26-identity-of` gives its operand as it is: the
    verifier takes the cell at the type it was made at (op `%materialize`,
    `note_op`), recorded as the node's instantiation so that an `allof`'s
    body has each member's (found by `display-allof.fx` in step 2), and
    the Rust and FX-26 compilers must make the same code;
    a call-out in register code, as the call it replaces was.
199. **`%identity-of` and `%rep-of` lose their standard types**: with the
    node the only way to make an `(identity T)` or a `(rep T E)`, a
    program naming them would make one of no datum (found by
    `described-proj.fx`: "`%fx26-identity-of` got 0 argument(s)"). Both
    now name nothing; the compilers keep `%identity-of` only as the
    runtime primitive's name. The test programs that wrote `((proj
    %identity-of int))` say `(identity-of int)`, and the forged ones are
    refused as unbound.
200. **The FX-26 compiler's `c-room` counts the node as a leaf** while
    Rust's `room` gives it no room (its fact): as before for the call it
    replaces, where the two also differed and made the same code.
201. **`display` and `write` named as a value refused** (the user's
    choice, asked: "Refuse it"), with "`display` is a form, named only to
    call it; a `lambda` whose body calls it is a procedure", in both
    checkers (`top::unbound_says`, `k-unbound`); `eqv?` gets the same
    words, where it said "unbound variable". Before, a value of either was
    taken and failed on every machine.
202. **`(display e)` read as `((with #%fx display/type) (%materialize rep
    _) e)`**, the standard `display/type` whatever a program binds;
    `display` joins the keywords (`write` was one, an effect's word) and
    both are kernel forms of one expression, so a program's own binding
    shadows the form as `eqv?`'s does. Their standard types gone.
203. **`_` is a node of no type written, told it as an argument needing
    telling is**: checked after the call's other arguments, its type the
    first type argument of its parameter as solved, through
    `told_materialize` (Rust) and `k-made-told` (FX-26), not by writing the
    type into the tree, so a body checked again finds `_` again. `(rep-of
    _)` written by a program refused, in both parsers, so the hole stays
    the parsers' own.
204. **A third kind, `data`, of a type of its own, `datarep` (generative
    type 30)**, not `identity`: the data forms' description is data's
    (atoms by kind, nothing mutable, products by label), another datum
    than a key's, so an `(identity T)` given to them would be read wrong.
    The plan said `identity`; found writing step 3.
205. **A mapping's file's and store's forms take one `(datarep (pairof K V
    const))`**, the parsers writing that type: its datum is exactly the
    `(7 k v)` the runtime reads. Its description made of `K` and `V` each
    as itself, so a refusal names the key or value type, as before.
206. **The node keeps the form that made it** (`Exp::Materialize::form`;
    FX-26's symbol is the form, its kind following from it), so refusals
    still say "`eqv?`: …", "`mmap-mapping-file`: …".
207. **`eqv?`'s witness writes nothing**, unlike `identity-of`'s: as
    before, it compares and keeps nothing. Its plan and what the call runs
    as are noted at the witness (`eqv_plans`, `equal_as`; `n-eqv-plan`,
    `n-equal`), and the compilers read them there (`run_as`,
    `c-eqv-ran?`), an inlined body's settled while its facts are at hand
    (`c-resolve-extracts`).
208. **The hidden operations stay named only to call them** (`%eqv?`, the
    data forms'), though their types now guard them: calling one as a
    value needs a compiled value of it, which is no part of this step.
    Written directly, each takes its witness as an operand
    (`described-proj.fx`); a datum given for one is refused by type
    (`eqv-forged.fx`, `data-forged.fx`).
209. **The typed-macros model uses Pouillard and Pottier's worlds, not the
    request's nested de Bruijn types** (`models/typed-macros/`, branch
    `typed-macros-model`; the user's "Do that in a redex model", 2026-12-17):
    weakening is then inclusion, free, which was a gap to measure; the
    expander renames every binder apart so names at run time never collide.
    Definitions are an effect at both levels: `X` from the judgment, read by
    `seq`, and `(form W1 W2)` for code.
210. **The model's substitution is its own, not Redex's `#:binding-forms`**:
    a `seq`'s definitions bind what follows them, which binding forms do not
    say simply; binders are kept distinct instead. A `seq` in a `seq`'s
    place is spliced before running, and a `(form W W)` is code of `W`.
211. **"Bound once" in the model means once on a path of the code made, not
    once in all** (the user's "Sure", 2026-12-17): siblings (an `if`'s arms,
    operands, a `let`'s init beside its body) may each bind a binder, as a
    template that copies the body into both arms needs. `c-seq` shares none,
    conservatively; a world that has the binder may not bind it again. A
    `c-let` may bind the use's binder in a wider world, a temporary's, so
    the rewrite of a rebinding template is expressible.
212. **Clause lists are built into the model** (`rib`, `tele`, `rib-case`
    with the empty case's refinement, `fix` at a said type), not derived
    from GADTs, which the model lacks; FX-26's choice between the two is
    left open in the README.
213. **The model's binders of descriptions share one world with values'**
    (the user's "Keep working on the model", 2026-12-17): a binder's sort
    (`val`, `ty`, `rgn`, `eff`) is in its type, `(binder σ W1 W2)`, and a
    description's in `(desc σ W)`. One index per sort was the alternative;
    nothing in the examples or the random draws needed it.
214. **Regions are erased in the model's running** (every region is the heap)
    and two effect variables joined are over-approximated by `io`: the stage
    is about scoping and sorts, not the region or effect calculus.
215. **The random tester's generator changed with descriptions**, so its
    table is new, not comparable row for row with commit 7c2ffbe5's; it
    gained the columns "missorted" (a direct check of each accepted
    expansion) and "expansion checks" (a refused template whose expansion
    would have type-checked).
216. **The GADT characteristics are kept in `models/typed-macros/GADTS.md`**
    (the user's "keep track of the GADT characteristics", 2026-12-17), each
    against `docs/research/gadts.md`'s decisions: met, or expected and not
    yet met.
217. **Layer 3 names a description variable by the world its binder made**,
    `(tvar W)`, not by the binder (a term): types then never name terms, and
    a region's escape is a world's, checked as a description's scoping. It
    relies on one binder per world, which the model's sources of binders
    give (a use's are distinct by `macro-shape`; `fresh` and `rib-case` make
    new worlds); the random draws found no counterexample.
218. **One set of code constructors for Layers 2 and 3**: each gives
    `(tcode W D E)` when its parts are typed and agree, else `(code W)`, and
    `(tcode W D E)` ≤ `(code W)`. Separate typed constructors were the
    alternative; this keeps every Layer 2 template meaning what it did.
219. **A typed value binder refuses, not falls back**: bound to code of
    another type, or to untyped code, it is a refusal, since every reference
    to it promises its type.
220. **Layer 3 leaves forms, clause lists and operand checking at the use
    for later**: `c-define`, `c-seq`, `c-block` give Layer 2's types (the
    over-strict `(c-op + 0 (c-seq 0 0))` is recorded), and the expander
    erases description parameters (instantiating them with `int`) and checks
    the expansion, not the operands.
221. **Operands are code values in the model**: the expander makes literals,
    `+`, `<`, `if` and a one-argument call into constructors, anything else
    an opaque leaf, so a template can take them apart and Layer 2's
    templates are unchanged.
222. **An unreachable `code-case` arm is checked for scoping, not skipped**:
    against the wanted type with the object type forgotten, so that an
    accepted template is well-scoped for any operands, not only well-typed
    ones.
223. **No `code-case` arm for a binding form yet**: it would hand out a
    binder already bound in the scrutinee, and binding once would then need
    the scrutinee consumed (linear code); recorded as `GADTS.md` entry 12.
224. **A template names a binding of its definition site only by evidence in
    its signature**, `(has W x)`, which the expander resolves at the
    definition (refusing it if `x` is not defined there) and hands over at
    each use. The alternative, any free name resolved at the definition,
    would leave a template's dependencies out of its type.
225. **Keywords are compared by binding at the use**: `(kw x)`'s operand
    must be `x` resolving to what `x` resolved to at the definition.
    Alternatives chosen by a keyword wait for sums of shapes as operands.
226. **`syntax-rules` is elaborated outside the judgment and checked by it**:
    the elaborator is untrusted, so its mistakes can only refuse. A template's
    own `let` binder becomes `fresh`, typed `(val D)` when its init is a
    typed operand; a free identifier becomes `has` evidence added to the
    signature, so the printed type shows the template's dependencies.
227. **One rule and no ellipses for now**: several rules need sums of shapes
    as operands; ellipses would elaborate to `fix` and `rib-case` over
    clause lists.
228. **`EMBEDDING.md`'s probes stand worlds in as phantom `type`s**, since
    FX-26 has no kind `world`; that is enough for what they test (rank 2,
    lemmas, Leibniz equality), not for inclusion. They live beside the model
    (`models/typed-macros/fx26-probes/`), not among the test programs, as
    two of them record a refusal (rank 2 over an arrow-kinded binder) that
    is a finding, not a test of intended behaviour. Not added to `TODO.md`
    from this branch; offered to the user.
229. **μFX-26's checker and evaluator are Racket functions over a Redex
    grammar**, not judgment forms (the user chose "Host model + library",
    "Both, by a switch", "Full expansion", 2026-12-17): a bidirectional
    checker with inference, F<: bounds, lemmas and five switches reads
    better so. It models FX-26's rules as `docs/fx26.md` states them; where
    the document is silent (how inference joins lower bounds), the join of
    worlds is put in the `world` switch, and other kinds must agree.
230. **The declared library makes every code constructor a procedure**:
    `c-if`'s arms are then a call's operands, which is why affine typing
    refuses `both-arms` (recorded as the finding, not worked around), and
    `c-ref` borrows its binder. Constants are of world `empty`, not
    polymorphic in their world, since FX-26 does not instantiate a `poly`
    value implicitly.
231. **A matrix cell agrees only on a refusal for μFX's reason** where the
    reason matters (rebinding, scoping, sorts, escapes): a template that
    cannot be stated without `world` is refused for another reason, and
    that is shown as needing `world`.
232. **The declared library's typed code is a GADT only under `refine`**; without
    it the same constructors are plain primitives and no `code-case` exists
    (a Leibniz eliminator for typed code was not written: `my-let/leibniz`
    shows the shape). Its constructors are polymorphic in the world and the
    effect, the covariant indices, so refinement never meets subsumption.
233. **μFX-26's N4 skips an unreachable arm**, as `gadts.md` plans; μFX's
    check of such an arm for scoping is not added to it, so the matrix shows
    the difference (`unreachable-escapes`, never).
234. **The declared library's `syntax-rules` is Layer 2 only**: a typed
    template's temporaries would need their object types said to `fresh-t`.
235. **The Herman–Wand probes are FX-26 programs with the library repeated in
    each** (`fixpt check` reads one file), sealed by convention, worlds as
    phantom `type`s, and the expander's work done by hand (operands built
    as the expander would build them). They test the definition-time check
    in Fixpt's checkers; the renaming expander they presuppose is the
    model's, measured there.
236. **A choice among shapes is tried in order, as `syntax-rules` tries its
    rules** (`alt`), and a sole `alt` parameter reads the whole use, one
    alternative per rule; `(list-of P)` is only the last parameter, the
    operands left (no ellipsis inside a pattern yet). An alternative's
    binders are renamed only if it is taken: each attempt reads into a copy
    of the worlds.
237. **Step 1 of the unification is a note and scripts, not code**
    (`docs/research/macros-one-checker.md`, `models/typed-macros/inventory/`;
    the user's "Okay", 2026-12-17), kept on the model's branch until step 2
    begins on main. Inferred signatures are counted by their clauses, as an
    accepted one is shown nowhere; adding a switch to show them was not
    needed for the counts.
238. **Step 2a reports, on standard error where `FIXPT_MACRO_WORLDS` is set,
    each clause's pattern variables as FX-26 types over worlds**
    (`macros/worlds.rs`; the user's "Go ahead with A", 2026-12-17), built on
    the aligner's declared environments, not a translation of signatures
    of its own: one world per distinct environment, each binder the level
    that binds it. A name bound in both namespaces at one level (a place) is
    one binding. A compound part's family is named by its shape's text for
    now, until families are keyed by their graphs. Kept on a branch,
    `one-checker`, until the FX-26 front end has its twin.
239. **The FX-26 front end's twin of step 2a is `macros-worlds.fx`**, loaded
    between `macros-nodes.fx` and `macros-align.fx` (both files were at
    their 1000-line limit). Both front ends' reports go through one sink in
    the runtime (`syscall::worlds_said`, the primitive `%macros:worlds`),
    which a test can collect on its thread (`worlds_collect`), so that
    `macros_both.rs` compares them character for character.
    `FIXPT_MACRO_WORLDS` is now read as the other expansion switches are,
    0 or 1. On a program both front ends refuse, the test compares only the
    macros both reported, as each may check more or fewer macros before
    its refusal (`main-instance-in-file.fx`: the FX-26 one checks the
    imported file's macros first).
240. **Step 2b's kernel translation reuses step 2a's whole**: each kernel
    form's signature (and each definition's) is aligned with a pattern made
    from it, a pattern variable `p0`, `p1`, … at each part that is not a
    pair, `()` or a word, and said as a clause's pattern variables are
    (`Macros::kernel_worlds`, `macros-templates.fx`'s `kernel-worlds`).
    A signature that is a choice gives one constructor per member,
    `name/i`, as the model's alternatives were. The pattern half of
    `Macros::clause` became `pattern_vars`, which both share; the FX-26
    front end already had `pattern-vars`. Its twin lives in
    `macros-templates.fx`, the first file above `macros.fx` with room. A
    front-end entry, `kernel-worlds`, lets `macros_both.rs` compare the two
    front ends. All 37 translate. A definition's result is still `(form w0
    w0)`, which does not say what it binds: raised with the user as a
    design question, not decided here.
241. **Definition worlds (the user's "Okay", 2026-12-18)**: a level's
    binders are ordered by their place in the pattern, which both front
    ends share, not by symbol number, which they do not; exported binders
    first. Where the pattern is one part whose shape exports and the
    signature has no root export (`begin`, `define-rec`), the use defines
    what that part does. A macro whose signature says `defn` and not what a
    use defines keeps `(form w0 w0)`, rather than guessing from its parts.
242. **Families' constructors (step 2b, the user's "Go for it",
    2026-12-18)**: a member's exports are chained from a world of their own
    first, and, if that binds one binder at two places (its parts are in
    the scope of what it exports), again from its parts' world; the empty
    member of an exporting family has its own start too, so a chain may
    end anywhere. A member's kernel words become `()` before alignment (a
    trailmark's name, `else`, is otherwise read as the trailmark), the
    member kept whole for the constructor. A family whose top imports
    (in the scope of its own binders) is said "not yet". The closure of
    families stops at 100, said if reached; keys are shapes' texts until
    the graph keys.
243. **The library's text (step 2b)**: names prefixed so that no program's
    or standard name is taken (`m-` for types, `k-`/`kd-` for kernel
    constructors, `m-famN-j` for members); label, kind and data parts are
    `datum`; families numbered by their texts' order, so that both front
    ends name them alike whatever order they found them in. The FX-26
    front end's `kernel-worlds` entry takes `"library"` as its text to give
    the library instead (`conductor.fx` is at its line limit). The emitter
    reads the translations' type texts back, as the FX-26 twin can do the
    same with no shared structure.
244. **The elaborator, Rust first, on a branch (`elaborate`)**: worlds
    proposed by unification, every application written with `proj`, the
    checker deciding. The shadow measurement runs as a probe over the
    corpus first (Herman's verdict on a macro: whether the program's
    refusal lies inside its definition), not inside the expander. The
    prelude is a file of its own (`macros-library-prelude.fx`), appended
    where the library is checked, so that no FX-26 snippet is embedded in
    Rust. A free-standing binder's start is proposed, its own world kept
    rigid; a signature saying only `defn` has its result proposed. Until
    the FX-26 twin elaborates, `macros_both.rs` compares the `worlds:`
    lines alone.
245. **The FX-26 elaborator (`macros-elaborate.fx`)** sits above
    `macros-templates.fx`, where both the library and `pattern-vars` are
    in reach, and wraps the parser's `template-checks`: each clause
    translated waits (`macros-worlds.fx`'s `w-pending`) until its macro is
    defined, and is said then; a refused definition (`define-macro`'s
    `undo`) and a new program (`macros-at!`) clear what waits. So it says
    fewer elaborations than the Rust one (not of a `module`'s macros, an
    expansion's, a refused definition's), and `macros_both.rs` holds each
    it says to the Rust one's, not the sets equal. The Rust elaborator
    writes syntax as the FX-26 `show-syn` does (names unescaped), so that
    `'#u` is the unit, not the symbol `|#u|`.
246. **Own binders (step 2b)**: a sort of their own, `m-own`, so that
    weakening is a matter of types: only an own binder's world lies above
    its parent. A two-pass elaboration finds their names (one symbol
    bound twice in a template is "not yet", as is a reference outside
    its binding). Where something other than code would need weakening,
    or an own world would reach the clause's type, the clause is "not
    elaborated" rather than refused wrongly. A list's head is read from
    its first pair in both front ends (Rust's `head_sym` gave none for a
    dotted use, `(and-then e2 . rest)`, and elaborated it as an
    application).
247. **Ellipses, groups (step 2b; the user chose groups over a parameter
    per variable, "Okay", 2026-12-18)**: a clause's parameters are its
    pattern variables under no ellipsis, in pattern order, then one group
    per list by ellipsis under no other, `%g0`, `%g1`, …, of the
    signature's family there. A group exports from the world before its
    first bound binder to the world after its last, those edges one after
    another, or else is "not translated"; one exporting with nothing in
    its scope has a world of its own after it, its start proposed, as a
    free-standing binder's is. An inner group, a part of an element bound
    in a loop's arm, is named `%eN_K`.
248. **Worlds said equal by the eliminator, `m-same`, and a cast per
    family (`m-famK-cast`)**, not a Leibniz equality: FX-26 accepts a
    parameter of `(poly ((f (=> (type) type))) …)` type, but the library
    could never build one (no cast, no refinement). `up-m-same` is as
    public as `up-m-code`; that no generated code forges one is the
    elaborator's word, until the library is sealed in a module.
    `m-symbol` narrows a datum to the symbol a binder is over; its other
    arm, `'|?|`, is unreachable while only the library makes families.
249. **What a loop covers first**: a group whose family has one member of
    no parts (its end) and one whose last part is the rest; one element's
    own world at most; the element's parts pattern variables or lists by
    ellipsis. "Not yet": a template's `T ...` over two of the pattern's
    lists together (a zip, which Fixpt checks at expansion), a
    template's own binder under an ellipsis (one per repetition), an
    ellipsis inside a part written as it is (a description, a quoted
    datum), flattening (`x ... ...`). A template writing a group's
    elements as the pattern has them, of its family, passes the group
    whole.
250. **A clause with loops says `(maxeff (read @globals) spin)`** (and
    `gensym` with own binders): each loop is a recursion through an
    eliminator, which the termination checker does not see through; the
    eliminators take the effect as a parameter.
251. **Two modules split off for tidy's 1000 lines**: the elaborator's
    worlds, types and terms (`macros-elaborate-terms.fx`, below
    `macros-elaborate.fx`) and the finding of groups (`macros-groups.fx`,
    between `macros-scopes.fx` and `macros-match.fx`).
252. **A family's key is its canonical shape's text, annotations
    included** (step 2c): the minimal graph written out, `(import σ β)` and
    `(export σ β)` with `β` as the kernel's signatures write it, a rib's
    entries in their order (not sorted: finer keys are only more families,
    never one family of two meanings). A trailmark is keyed by its name, as
    the library's eliminators tell it; its binding is the expander's. A
    family with a typed hole, a binding found rather than declared, or a
    macro's binder has no key yet ("not translated"). Choices' members keep
    their order.
253. **The canonical shape puts a `mu` only at a choice** a path returns
    to, other nodes on the way unrolled; a cycle of no choice at the node it
    returns to. Any rule fixed by the minimal graph would do for the key;
    this one keeps a member's pairs as pairs.
254. **A macro's own families are written after the library, per clause,
    as `m-ownN`**, numbered by their keys' order among the clause's own,
    the kernel's keeping `m-famN`: the library stays one text for every
    clause, and each elaboration says what it adds before `m-clause`. A
    family with a member that does not translate is not written, and the
    clause says why ("a member of the macro's own family …"), since its
    eliminator would hand that member's data to its last arm.
255. **Coercions for each inclusion between two families, one of them the
    macro's own**, written with the extension whether used or not, sorted
    by text; inclusion is a simulation with a choice matched only by a
    choice (an annotation's addresses count from the choice around it).
    Used where a parameter of one family is placed where the other is
    wanted. Not yet: inclusion through the kernel's own families (none is
    wanted), and from a family to a choice that includes it as one member.
256. **Open, not decided here**: a pattern variable whose part is a
    compound shape not under a choice (`(bvar . (import expr …))` written
    alone) is a family whose annotations count from a choice outside it;
    written alone, its constructor counts them from its own top. Pre-existing
    (keys by text had it too); none of the corpus's families is such.
257. **An eliminator tries the members of more tests first**, else in their
    order, the one of fewest last and untested (both front ends; the
    kernel's eliminators too): its tests are weaker than the expander's fit
    (an `expr` part is not tested), so in the order written a member of
    words after one of expressions (`cond`'s `else` clause) was taken by
    the first. The expander takes the one member that fits; tried most
    tests first, a member is taken for another only where its tests are
    no more than the other's and all pass. Leaf kinds are still untested
    (their parts have no library type yet, so no family with them is
    written).
258. **A used macro's constructor is `u-m`** (`u-m/i` a choice's members),
    written per clause with the extension, from the macros at the heads of
    lists in its template (a list's head, not every element). A macro's
    name at a head is a use before it is a kernel form of the same name. A
    used macro whose signature does not translate, or that is procedural
    (a contract or none: in FX-26, no clauses), an alias of a kernel form,
    `poly`, or whose uses define a macro, has no constructor, and a use of
    it says why. Using a contract-checked procedural macro's signature
    would be sound (its uses are held to it); left for a later step, kept
    alike in both front ends.
259. **A template's own binder written as a list's head where a form or a
    macro reads that name is not elaborated** (Herman refuses it); where no
    form nor macro is of that name, it is an application, as before.
260. **A list by ellipsis passed whole under the template's own binder is
    not elaborated** (only code is weakened yet), as a parameter not code
    is not.
261. **The shadow probe counts a refusal against a macro only inside the
    form that defines it** (`(define-syntax m …` or a `define-syntax-rec`
    naming it); before, any top-level form mentioning the name, so errors
    at uses elsewhere were charged to the definition.
262. **A description written with parts is a list of descriptions**, a
    member of the kernel library's family of them, `(mu (oneof () (type .
    #0)))`, made a description by `m-famK-desc` (written beside that
    family, in both front ends): its words written, its parts given, its
    ellipses loops. A part under a description form that binds or names
    values is not elaborated yet (its parts would not all be of one
    world); a label part only where a `sumof`'s or `productof`'s item has
    it.
263. **A description part where one of another world is wanted is moved,
    `m-desc-moved`, as Herman places a description part whatever its
    scope** (`placed`'s `(Type, Type)`): the one checker gives Herman's
    verdicts, and FX-26's checker resolves the description's names where
    the expansion has it. The move is deferred (`Term::Moved`, `t-moved`)
    and a description proposes no world; a world left open at a move is
    settled, after all else, to its other side's, so a list is moved once.
264. **A binder leaf of a signature fits a name alone** in the elaborator's
    structural match (`fits`), so `((a int))` is the typed `lambda`
    parameter's member, not the untyped one's with `(a int)` its binder.
265. **A loop that builds a list that binds (a family of three worlds) from
    a group whose family binds nothing is not elaborated** ("a list by
    ellipsis that binds, made of one whose signature binds nothing"): its
    binders' worlds cannot chain. Checked after the element is elaborated,
    so a more particular reason (an own binder under an ellipsis) is said
    first.
266. **A macro a template defines is checked once, statically (B)**: each
    of its clauses a witness definition beside the outer clause, of the type
    its signature gives the clause, its names from outside it first
    parameters of worlds of their own made code of the inner use's world by
    `m-from-def`; its signature the outer signature's `(defn (n (macro σ)))`
    for that name, else the one written; none, not yet. The witnesses are
    top-level definitions, not nested in the outer clause: they are checked
    for every outer part, and no world names clash.
267. **A clause of a defined macro that does not fit its signature**: first
    said not elaborated, left for the user, who chose B ("Let's try B for
    now", 2026-12-19): refused where the outer macro is defined (choice
    270).
268. **`FIXPT_MACRO_CONFIRM`, on by default, compares an alias of an alias's
    innermost and outermost expansions' places**, kind and file or module
    identity, in both expanders; read where Rust's `aliases_resolved` reads
    it (a form with aliases), a value other than 0 or 1 refused as
    `CONTRACTS`'s is. The assumption holds by construction (an alias in a
    template is not aliased again), so it never fires on a program; a
    test-only `FIXPT_MACRO_TEST_REALIAS=1` breaks the expander on purpose
    to show that it can.
269. **A clause's families are closed once over its own and its defined
    macros', the clause's first** (Rust's `own_families_of`, FX-26's
    `own-library`), and the FX-26 elaborator's state moved to
    `macros-inner.fx` to keep `macros-elaborate.fx` under 1000 lines; its
    witnesses are elaborated after the outer clause, since its state is
    global, the same text as Rust's, which elaborates them in place.
270. **B's refusal is in the shared definition check of both front ends**
    (`Macros::inner_fit`; `macros-defines.fx`, a module between `macros.fx`
    and the procedural one, given `pattern-vars`, the inner macros' reading
    moved there from `macros-inner.fx` and shared), run last on each
    clause; its message names the defined macro's binder as written
    (`name`). A defined macro with no signature said or written, procedural,
    or not by `syntax-rules` is held as before, at a use; so is a clause
    whose pattern names a name of the patterns around it. The written inner
    signatures are now read on every definition, not only when reporting.
271. **B extended reads the template's aligned nodes**: each use's export,
    a name a pattern variable, by the δ its signature gives (`Macros::clause`,
    `macros-defines.fx`'s `syntax-kept!`), `define-syntax` allowed by its
    head; signatures compared as written (`same_syntax`, `delta=?`).
272. **A use's head is a reference sort, `m-mrefI w`, not the binder's
    sort**: a binder made to claim a later world could be defined again
    where an earlier one is, and what follows would name what is not bound
    there; a reference cannot be bound.
273. **A use's binder past the template's own binders is lifted**
    (`m-weaken-binder`, `m-weaken-macI`), and **an own binder referred to
    past a use's binder takes evidence of scope** (`m-in`), consumed only by
    references to own binders; through own binders alone, the old
    `m-ref`/`m-weaken` form is kept, so the elaborations that agreed are
    the same text.
274. **An own binder bound again is a parameter `name/fK`**, and names are
    resolved by the worlds back from where they are used; where the worlds
    do not lead to one (a world still proposed), the one own binder of that
    name, as before; more than one, not yet.
275. **The own binders' passes repeat until none is new**: the first pass
    stops where it fails and missed later binders, read as free names.
276. **A reference to a use's binder past another of its rib is not yet**,
    the rib recorded where a family that binds has the binder as a direct
    part (`rib_of`): `define-parity` is not yet rather than refused;
    nested ribs (`K`) still refused.
277. **Rust drops a use's binders when its signature fails to translate**
    (they were kept, indexing entries that were never added).
278. **FX-26 module split**: a macro's own library (`own-library`, the
    uses' entries, the macro-binder sorts) in a new
    `macros-library-own.fx` above `macros-templates.fx`; scope lookup and
    clause-parameter helpers in `macros-inner.fx`; both files under 1000
    lines. `macs-part`'s FX-26 text generated from Rust's format strings.
279. **A rib's order taken from the template, by retrying** (the order
    itself the user's "Ok", 2026-12-20): a clause not elaborated in the
    pattern's order is elaborated again with its uses' rib reordered,
    the binders the template bound first, in that order, then the rest
    in the pattern's, until it is elaborated or an order repeats; the
    last attempt's reason reported. Kept to a result `(form a b)` whose
    binders run one each from `a` to `b`, with no other part at a world
    inside the rib (checked, not assumed), so that every order is one
    world. A retry rather than solving for the order inside the
    elaborator: it keeps the unifier as it is and is easy to mirror in
    the FX-26 front end.
280. **The rib check's details** (the check itself the user's "Option 1",
    2026-12-20, after a review found `(outer x x c)` gave 7 where its
    types say 5): checked at every use, before alignment and expansion,
    those a template makes included (alignment trusts them, but a
    template's pattern variables may be given one name by its own use
    when they are not in one rib of its signature). Only names at a
    rib's direct parts (δ `var`, `dvar`, `place`, a macro's binder), per
    namespace, a `place` in both, so a type and a constructor may share
    a name. A part's own rib (δ `rib`, `env`) not looked into: the
    reorder moves only direct binders (`rib_permuted` refuses a chain
    with any other step). Symbols compared without marks: stricter
    than needed, never looser.
281. **The rib reorder reverted, the repeated-name refusal kept** (the
    user's "Revert reorder alone for now", 2026-12-20, after the user
    noted refusing would do): the five files f6e85ede changed taken back
    as they were before it; entry 279 no longer holds. The refusal's
    comments say a rib means the same in whatever order its binders
    are bound, no longer citing the reorder. `def-both` not yet again.
282. **A place's binder a sort of its own, `pbinder`, and description
    references not moved** (the user's "Go ahead", 2026-12-20, to a new
    sort over two worlds steps): a place is a name one rib of a declared
    environment binds in both namespaces, as the walk already writes it
    (`Atom::Var` desc and value). A use's description or place binder
    referred to in a description is of the world just after it
    (`m-dref`, `m-pdref`), unlike a description part, which Herman places
    anywhere. A description with parts that mentions one is elaborated
    where it is wanted, not moved, which leaves every other
    description's elaboration as it was. Under the template's own binder
    such a reference is not yet (no weakening of descriptions); a
    template's own place binder says so, as an own description binder
    does.
283. **The `many` count and the label rule in the elaborator** (the
    user's "Go ahead", 2026-12-20): a new outcome, `refused: `, which
    the shadow probe counts as FX-26 refusing; Herman's messages kept.
    Placed twice and extra ellipses read from the template's syntax
    before elaborating (every occurrence of a pattern variable is a
    placement); a `many` part found by its constructor's signature, in
    `fits`' order, since a list's rest has no span or identity of its
    own to find it by afterwards (`split` makes it anew, with the whole
    list's span). A label part does not fit a kernel literal word, as in
    Herman's `fits_shaped`; without that, three `tagcase` templates with
    an `else` arm were refused. Helpers moved from
    `macros-elaborate.fx` to `macros-inner.fx` to keep it under 1000
    lines.
284. **Heads read in order: the details** (the user's "Go ahead",
    2026-12-20, to reading a template's heads in order). "In order" is
    where each pending list starts in the source: a list starts before
    the lists in it and after those before it, so this is the scope order
    without a second walk. Sorted in both front ends, not taken from the
    order the lists were found, so it does not depend on how alignment
    visits a template. Decisions are kept by the list's syntax (Rust) or
    span (FX-26), as the macro readings already were. A head decided and
    then read otherwise is still refused, now worded "no reading in
    order". I found no template that reaches it, since a template's
    definitions scope forward, and kept it as a check rather than an
    assumption. To keep `macros-scopes.fx` under 1000 lines,
    `aligned-heads` and the check of bound kernel words it calls moved to
    `macros-groups.fx`, which loads it, and `macros.fx` imports
    `aligned-heads` from there.
285. **Shadow mode: the details** (the user's "Turn on shadow mode",
    2026-12-20, on by default). A verdict is per macro, not per clause,
    as Herman's is per definition. A macro with a clause not elaborated
    says nothing, since the one checker has not judged all of it. Herman's
    verdict comes from the definition itself (`define_written` failing;
    FX-26's `undo`), not from where a program's error is, so the nine
    disagreements the probe attributed to macros go away. The Rust front
    end judges at each definition, because `fixpt run` has no end of
    program. The FX-26 front end judges after its checker, because the
    expander cannot re-enter the checker. Each is checked by its own
    checker against its own library. To keep `conductor.fx` under 1000
    lines, the entry `kernel-worlds` became `elaborator-said`, with a
    "refused" case, instead of adding an entry. The FX-26 front end
    elaborates a refused definition's clauses after `undo` has dropped
    the macro, so a refused macro's uses of itself read as no macro's.
    That can change only its "Herman refuses, the one checker accepts"
    line, never a verdict that decides anything. `fixpt check` prints
    each verdict once. The Rust checker checks the library once per
    thread and each elaboration in a scratch scope over it, since checking
    the library for every elaboration doubled the suite's CPU time. The
    FX-26 side checks the library once per program: its checker has no
    scratch scope. The shadow test runs in two halves, so that it is
    not the suite's longest test. Five helpers moved from
    `macros-elaborate.fx` to `macros-inner.fx` to keep the former under
    1000 lines.
286. **A template's `with` in the elaborator** (the user's "Okay go
    ahead", 2026-12-21). Its signature there is `(expr data)`, not
    Herman's `(id data)`: that the module is written as a name is a rule
    of syntax that Herman's walk keeps, and for scopes the module is
    only code. The signature is data in `macros-kernel.fx`
    (`template-forms`) rather than written in each front end, so both
    read one table. The library takes the `scope-forms` that bind
    nothing too, since Herman's walk lets a template write them; that
    closed `bloblet-ref`'s clause besides. `less?`, whose module is a
    top level's, is decided as a disagreement (`SHADOW_DECIDED`) rather
    than refused by the elaborator: Herman refuses it because the
    expander cannot yet resolve it, which the walk still says at the
    flip. Rust's `shown` changed to write a name as the FX-26 side does
    (`escape_symbol`, the unit bare), since the two first differed on
    `#%fx`.
287. **Kayak's `load-input` shadowing request, fixed with more than
    asked** (the user's "fix the bug Kayak team found", 2026-12-21).
    The FX-26 front end had a second gap that the request did not name:
    it walked a loaded file (a module's or an input's) only when one of
    its items defined a kernel word, so a `lambda`'s `or` there was the
    form even in a `load-module` file, where Kayak saw it shadow (they
    ran the Rust front end). Its gate now asks what
    `kernel-heads-written` itself asks of each form, a word written
    twice (`any-scoped-words?`), so the cost stays with the files that
    have one. The input's expression is walked as the item it is parsed
    as, `(define input e)`, through the same `items_heads_written` as a
    module file's items, rather than as a bare expression. The binders
    renamed were all variables: `or` (a walk's reading number, `rd` as
    Kayak suggested) in ten checker files, and `cond` (a condition
    code, `cc`) in the two native compilers' ops. The other binders of
    kernel words found by a scan (`region`, `read`, `fields`) are
    called where they head a list, which is what the walk now makes
    them. A file of module parameters' items are walked before the
    front end makes its module of them (`modules_made`), as a module
    file's are, not the module it made. Walking input files showed a
    latent bug: the walk took a form's `#:relied` notes out and put
    them back by the form's place, and the nested `with`s of one
    expansion share a place in the Rust front end, so each got the
    outermost's (`import_with_syntax`'s bundles). Both front ends now
    put them back by walking the old and new forms together
    (`relied_back`, `relied-back`), which the walk's rewrites allow:
    it adds `%app` before a list's items and otherwise keeps lengths.
    The FX-26 side had not met it (its places differ there), changed
    too so the two stay alike.
288. **The corpora's disagreements fixed in the elaborator, and how**
    (the user's "Okay resume macro checker unification work",
    2026-12-21). Measured with the scratch probe over copies of the
    Kayak snapshot and Heist, a module file's `module-parameters` form
    dropped so that its macros are defined; the disagreements that
    come from that, or from a use's refusal the probe blames on the
    macro, read as the probe's and not fixed. For `do-each`, the worlds
    the rest of a family's member says are found before its parts,
    without elaborating the rest (`tail_worlds`): reordering the
    elaboration instead changed the order the own binders are made in
    and broke 11 clauses, and a world clash left as it is, the
    elaborator's way, stays the checker's to refuse, as it must for a
    template truly placed out of scope. For `let-fields`, "not yet"
    rather than elaborating loops under an own binder: it is the case
    of a list by ellipsis passed whole there, which is not elaborated,
    and elaborating it is `TODO.md` §364's step 2. `my-do` moves from
    agreeing to not elaborated with it, accepted: its agreement was by
    a term no elaboration of that loop makes right. A new step, a use of
    a procedural macro in a template, added to §364's list, which the
    corpora showed and Fixpt's tests do not.
289. **Own binders under an ellipsis: what the first cut takes, and
    where the FX-26 code went** (the user's "Go ahead" to the step 1
    design, 2026-12-22). The loop the elaborator writes is the hand
    probe's, made general: rank 2 in the repetition's world, told what
    to make of the list and where it ends (`k`), the references so far
    a list of code (`%app`'s operands' family, which every library
    has), and the code of where it starts lifted to where it is
    (`%liftN`, `%lifteN`). Taken: one own binder in each repetition,
    a group that binds nothing itself, nothing after the repetitions;
    the list's worlds read from its family's members (where a
    repetition is, the repeated member's binder's; where the list
    ends, those its end says are that one), so `let`, `let*` and
    `lambda` all fit with no form named. Else "not yet". `letrec`
    fits the types but its bindings refer to binders made after
    them, which no weakening reaches: said "not yet" by the weakening
    rather than by naming the form. A binder referred to outside its
    repetitions, or where the repetition is before its binder, is
    refused with Herman's words, since both are refusals about binding
    shape that the one checker must say at the flip. `define-data`
    now elaborates up to a use's description binder referred to inside
    a loop over the use's binders: "not yet" there too, where the
    elaborator had handed the checker a term of the wrong world. Only
    where the world wanted is a loop's (`iK`, `jK`, `eK`): a first cut
    said it past any binder, which made `desc-bad-scope` and
    `desc-shadow`, true scope errors both checkers refuse, not
    elaborated.
    `macros-elaborate.fx` was at 997 lines and `macros-inner.fx` at 990:
    the helpers that never call `elab` (the library indexed, `fits`, a
    member's arm, an entry's types, a group taken apart, the own loops'
    bookkeeping) moved to a new module between them,
    `macros-elaborate-lib.fx`, which loads `macros-inner.fx` and gives it
    on, so that the elaborator's state stays one instance.

290. **Parts under an own binder: a map per family, checked, and one
    new primitive** (the user's "Do step 2", 2026-12-22, `TODO.md`
    §364's step 2). A family's value under the template's own binder is
    weakened by a map written beside the clause, not by a trusted cast:
    the family's eliminator and constructors with `m-weaken` and
    `m-weaken-binder`, so FX-26's checker checks it and nothing new is
    trusted. Only families of one world: for a family that binds, the
    world where its binders start would change, and where the list is
    empty its end is that world, which no map can say (the eliminator
    tells `b` is `a`; a map would need `b` is the own world, which,
    with the first, would let code of the own world be cast out of it).
    So a use's binders repeated under an own binder (Heist's
    `let-fields`) are a loop of their own (`UseLoop`), as step 1's own
    binders are: the first element taken apart, its binder placed past
    the own binder, the rest an ordinary loop from the world after it,
    and the form around told where the list ends (rank 2), with code of
    where the group ends made code of there. Where the list is empty,
    that is a cast of code by the eliminator's `m-same`, `m-code-cast`,
    added to the prelude: the same trust as each family's cast, which
    the library has had since step 2b (choice 248), and no more, since
    it goes from where the group ends to where it starts, the direction
    the eliminator says. A use's binder whose start no signature says
    (a defining macro's) is proposed to start before the own binders,
    a world the clause's type can name, and placed past them; it had
    been proposed the own world itself, which no clause type may hold.
    A loop of one world placed under own binders now has the list's
    worlds proposed the own world before its parts are elaborated, so
    its parts are weakened rather than its worlds taken from them. For
    room, `param`, `own-ref`, `lifted`, `own-mac-ref` and two helpers
    moved from `macros-elaborate.fx` and `macros-inner.fx` to
    `macros-elaborate-lib.fx`, none of which elaborates.

291. **A template's own description and place binders: one token,
    namespaces in the elaborator** (the user's "Go ahead" to step 3,
    2026-12-22, `TODO.md` §364's step 3). An own description or place
    binder is an `m-own`, the token a value's own binder is, not a type
    of its own: what makes weakening past an own binder sound is that its
    name is fresh, whatever namespace it binds in, so `m-weaken`, the
    family maps, `m-in-own` and `m-weaken-binder` serve all three sorts
    unchanged. Which binder a name in the template refers to (a
    description's in a description, a value's in an expression, a place's
    in both) is the elaborator's reading of the template, as its choice
    of `m-free` or a pattern variable already is; the checker checks the
    scope of what the elaborator says is referred to (`m-own-dref`'s
    `m-in`), not the namespace. Separate token types per sort would have
    tripled the weakening constructors and the maps for no gain in what
    the checker proves of the expansion. A description naming an own
    description binder before the elaborator has reached its binder is
    "not yet" rather than read as free, as an own value binder's is.

292. **Kernel parts the library lacked: literal parts as data, own
    binders in a description around its parts, aliases as their forms**
    (the user's "Start step 4", 2026-12-22, `TODO.md` §364's step 4).
    A part of a literal kind (`symbol`, `integer`, `string`, `char`,
    `boolean`, `real`, `keyword`, `utf8`, `bytevector`) is a `datum` to
    the library, as `label`, `kind` and `data` already were, not the
    value type of the kind's name: a use's integer may be a bignum, which
    no `int` is, and which kind a literal is is the walk's check, not
    binding shape (the research note's sorting of 2026-12-21). A family of
    data alone (literals, `()`, trailmarks, labels, pairs and choices of
    them) placed where a datum is wanted, as under `quote`, is made its
    datum by a map written beside the clause when used, `m-famK-datum`,
    which unseals it, the trust a family's cast already takes; it is no
    wider: an expression or a binder part where a datum is wanted stays
    refused (`with`'s label is `data` too, and Herman refuses an
    expression there). A description the template writes that binds or
    names values around a part (`poly`, `moduleof`, a procedure type's
    `(x : T)`, …) is elaborated as one without binders is when every part
    it mentions is a description part: what it binds is then the
    template's own, fresh, which no part can name, and its parts are
    moved as any description part is; a use's binder, a family's value, a
    list by ellipsis or an own description binder in one stays not yet,
    the design for a use's binder bound in a description being the
    user's to discuss. An alias of a kernel's form, `(define-syntax
    also-if if)`, is the form's constructors in the library
    (`Lib::with_aliases`, `use-aliases`), as the expander makes a use of
    it the form's.

293. **Descriptions' forms: a table for the library, its unions ordered,
    a specification read as an expression** (the user's "Go ahead" to
    phase B without its exporting description, 2026-12-23, `TODO.md`
    §364's step 4). The forms of descriptions that bind or name values
    (`subr`, `->`, `->*`, `moduleof`, `poly`, `dlambda`, `mu`, `dletrec`,
    `select`, `globals`) have signatures in the kernel's notation, a table
    of their own, `description-forms`, which the elaborator's library alone
    reads (constructors `k-…` making a description, an entry of kind 5 in
    the FX-26 front end, a map of their own in the Rust one, so that no
    expression is elaborated by them); Herman's walk keeps its rules by
    hand. Where a template's description binds a use's binder or names a
    part, its parts are placed by these scopes; one that binds only the
    template's own names keeps the path it had. Three choices in it. A
    `union` in this table is an ordered choice, its first member that fits
    taken (`Macros::ordered`, `sty-ordered`): a procedure type's parameter
    is `(x : T)` or a description, which the notation cannot tell apart by
    shape, and the checkers read the named one first; the library's
    `apply_first` already takes the first constructor that fits, and no
    use is aligned with this table. A specification's proposition is read
    as an expression is, not a sort of its own: its names are values',
    checked by scope as code's are, and any other name and a call's head
    the top level's, written as it is, which is what code's free names are
    to the library; a new sort would have been one a macro's signature
    could name. A `select`'s label is `data`, written as it is, as
    `with`'s is.

294. **Every form of descriptions by its constructor** (the user's "Do
    both", 2026-12-23, `TODO.md` §364's step 4). A description a template
    writes with parts, whose head `description-forms` has, is elaborated
    by its constructor whatever its parts: the test that sent one binding
    nothing to the whole-description path is gone, so one rule places
    every such form. Four choices it needed, each the general rule, not
    the case met. A pattern variable of a sort, where a family is wanted
    (a procedure type's parameter `t`), is taken as the member it is, as
    an own binder already was, not placed as the family. The library's
    constructors, built from patterns aligned with the kernel's
    signatures, keep a part where a name or a list may be as either
    (`Macros::library`, `pvar-library`): a clause's pattern variable there
    is narrowed to the name's shape, which for the library dropped a
    `select`'s path. An identifier is a name where the library fits a part
    to a member, as a binder is, so that `(with m x)` is no `id`. And a
    name the template does not bind, where an identifier is wanted (a
    `select`'s module, a `globals`' name), is one of any world,
    `m-free-ident`, read where the expansion has it, as `m-free` is code;
    a template's own binder there is said not yet.

295. **Herman's walk reads the descriptions' table** (the user's "Do
    both", 2026-12-23, `TODO.md` §364's step 4). Herman's walk aligns a
    description's form with its signature in `description-forms`, as it
    aligns a macro's use with its signature, in a template and in a
    program alike; its rules by hand (`desc_subr`, `desc_binders`,
    `select_path` and the rest, and their FX-26 mirrors) are gone, so what
    it scopes and what the library elaborates come from one table. The
    choices it needed. The table became the whole grammar of the forms it
    has: a procedure type's convention, `(subr (conv C) …)`; an `abs`'s
    `#:show` text, and a binder's; a program's `(abs (t …) type)`, binding
    none, as the walk had it; `productof` and `sumof`, their items a
    `(label type)`, a keyword or a name: a flat sum's key, a place's last
    `#:at r`, its region's name written as it is (`#:at (acyclic r)` reads
    as an item, which scopes `r` as before); `io` and a test's `(bool …)` result written as
    they are; a `poly` of several descriptions, in a template too. A
    specification's proposition is a sort of its own, `spec`, which only
    the table may write (`Macros::ordered`): the walk reads it as before
    (`Aligner::spec`), the library as code. A value's name in a form of
    descriptions is written as one in a description is (`Free::Qualified`),
    a `globals`' as it is (`Aligner::desc_values`, `desc-free`), as the
    rules by hand wrote them. Two rules of the walk's unions, general, each
    met only by this table: a template's pattern variable where a `union`
    is wanted is placed as the member a name may be, if one is, else the
    first its syntax type may be (`union_member`, `union-placed`), and the
    part takes what that member binds; and of members that fit alike, those
    that read a word by name are taken (`reads_word`, `worded`), `(x : T)`
    before a description, as the library's first-fitting constructor has
    it. A list's element that exports its own rib exports what the member
    of a `union` it is exports. What stays by hand: a program's
    `load-moduleof`'s names, left unplaced for the checker, and a template's
    `moduleof` labels written as keywords, a rule of names both checkers
    hold (`moduleof_labels`). In the library, a form of descriptions is
    elaborated at a world of its own and moved, as the whole-description
    path had it, but where it names a use's description or place binder.
    `Bind::Earlier` and `poly_binders` are gone, nothing making them.

296. **A macro a template defines: its signature inferred** (the user's
    "If both front ends support inference, why aren't we doing it",
    2026-12-23, `TODO.md` §364's item 4's list, 6). The one checker needs
    the signature of a macro a template defines where the macro defining
    it is defined, to elaborate its clauses once for every use; Herman's
    checker infers only where a use has defined it, the text whole. So it
    is inferred there, from the clauses as written, by the same inference
    (`infer`), each name of the enclosing clause's pattern an opaque part,
    as a free name is to it: a part a use gives cannot change what the
    inference sees but where it is written in the defined macro's pattern
    or heads a list in its template, which are said not yet. Only the
    elaborator reads the inferred signature (`inner_read`); Herman's walk's
    `inner_fit` holds a clause to a signature said or written alone, as
    before, so no verdict of Herman's moves. A use's part in the defined
    macro's transformer is placed where it may be placed more than once,
    as Herman's `rules` part is `many`: an expression part there is
    refused unless its signature says `(many …)`, in the same words.

297. **A procedural macro's use in a template** (the user's "Go ahead",
    2026-12-23, `TODO.md` §364's item 4's list, 5). One of a contract,
    whose signature Herman's walk aligns its use with as any macro's, is
    elaborated by that signature, a constructor `u-m` as any macro's; one
    of none, which Herman refuses, the one checker refuses too, in the same
    words, `refused: …` (a refusal said as it is, not as a use not
    elaborated). And a library entry's name is its own up to a member's
    `/i`, a number, alone: a file's macro is named by the importer
    `%syntax:../kit/records.fx:product-with`, whose `/`s cut its name
    short (`base`, `head-of`).

298. **A name is never parsed for what was packed into it** (the user's
    "Yes", 2026-12-23, after asking whether slashes are not allowed in
    identifiers: they are). 297's fix, cutting only a trailing `/digits`,
    still filed a macro named `foo/2` under `foo`. Now a union member's
    place is a field of its own (`worlds::Place`; the FX-26 entry's ninth
    field), the library's maps keyed by the name as it is and ordered by
    place (no longer as text, which put `/10` before `/2`), and the
    constructors named `k-n` for a whole signature, `ki-n` for member `i`
    (so `kdi-n`, `ui-m`): the two shapes part at the character after the
    prefix, so no two entries share a name whatever names are. `base`,
    `head-of`, `last-slash` and `all-digits?` are gone, and the head
    `worlds.rs` cut at the first `/`. A template's own binder bound again
    is renamed `x/fK`, then again till no own binder's parameter and no
    part has the name (`own-var`): before, a binder named `x/f2` itself
    could share its parameter with a renamed `x`. Messages show a member
    as `` `n`, its member i `` (shown, never read back).
    names-with-slashes, own-binder-renamed, names_with_slashes_are_names.

299. **A user's name is the user's alone in the witness** (the user's
    "Yes", 2026-12-23, to starting `TODO.md` §366 with its first finding).
    The witness binds the names a clause's pattern and template give
    (parts, own binders, names from outside a macro a template defines) in
    one scope with the library's globals (`m-ref`, `k-…`) and the names it
    makes (`%g`, `q0`, `%r0`): a part named `m-ref` captured the library's,
    and Herman accepted what the one checker refused. Each such name is now
    written `%:` before it, as the writer writes a symbol (`|%:a b|`), in
    both front ends (`user_var`, `user-var`): no generated or library name
    begins `%:`, and prefixing is injective, so none captures another
    whatever the user wrote. Renaming at the witness alone, not in the
    elaborator's maps, keeps messages in the user's words. A group's
    parameter stays the witness's own, `%gN`, now with `_` after it till no
    part has the name (a part may be named `%g0`); the FX-26 front end
    finds a group's parameter by its place, the last ones, as they are
    made, not by recomputing `%gN`. A renamed own binder avoids names from
    outside too. names-user-apart; names_with_slashes_are_names extended.

300. **A bloblet frozen whole, as phase 1 of kayak's request** (the user's
    "Phase 1 first", 2026-12-23, `TODO.md` §367). `bloblet-freeze` lowers
    to `(%bloblet-freeze! b #t #t)` in all three compilers (`runtime.scm`,
    `cellular.rs`, `compile-exps.fx`); `bloblet-byte` of a frozen bloblet is
    pure and `bloblet-set-byte!` of one refused, in both checkers, in words
    beside the fields' own: "a … cannot be changed: its bytes are frozen"
    (the fields' message kept as kayak's checker now gives it). The FX-26
    evaluator did not freeze at all: its bloblet gains a frozen flag
    (`o-blob`'s third part), set by `bloblet-freeze`, refusing
    `bloblet-set!`, `bloblet-set-byte!`, `blobref-set!` and
    `blobref-variant!` in the machines' words, so a write through a name
    from before the freeze fails there too. The evaluator test now reads
    `bloblet-errors` as well, which showed its message for a flat past the
    suffix shorter than the machines'; it says the size and offset now.
    `seal-code` unchanged. The cell verifier (`typed_cells.rs`) had no
    rule for `%bloblet-freeze!`, no test program having run a freeze: it
    gains one, the freeze whole (`#t #t`) and the copy under it the same
    term, retyped frozen; a frozen bloblet's byte read pure there too, its
    byte write refused. bloblet/frozen-bytes, frozen-bytes-refused;
    bloblet-errors/frozen-{bytes,blobref,field}-old-name.

301. **`syscall-available?` asks the runtime's own table** (the user's
    design, 2026-12-24, `TODO.md` §366's second finding: "Why doesn't the
    existing primop then map to lookup against a runtime provided table,
    separate from the globals?"; collisions the runtime's to avoid; who
    may add to it settled as below, which the user raised). Mine, within
    it: the table is added to as each declaration runs (its run, the
    first of the two forms a declaration is, now
    `(%syscall-declare LABEL "NAME" HOST TEXT)`, after `%syscall-require`
    for a required one), not made in one step at a runtime's build, since
    declarations already arrive so; only a declaration's run adds, the
    checker letting nothing else name `%syscall-declare`, as with
    `%syscallN`, whose holder could call any host name already. Declared
    again alike, nothing; at another host name or type, a failure naming
    the first. `(syscall-available? NAME)` is `((with #%fx
    %syscall-declared?) "NAME")` in both parsers, so no binding of the
    program's shadows it; any name, `#f` for one never declared, the
    declared-only rule dropped (the user's "Yes"). Its effect `(io sys)`,
    not the `(read @globals)` I had said: the table is state the
    declarations change, and `(write @globals)` in the declaring
    primitive's type is refused without `spin`, so both carry `(io sys)`,
    which keeps them in order. Fixpt's runtime keeps the table in a global
    of its own naming, `%fx26-syscalls-declared`, beside
    `%fx26-adapter-code`, which no program can name (each program's
    globals are under its prefix); a dump keeps only what its roots reach,
    so it is a root of the dump's own after the phase-1 namespace, restored
    as the dump is read (found by running: lost across `fixpt resume`
    before). The evaluator written in FX-26 keeps a table of the program's
    own, made as it begins (`ev-declares!`, in `eval-bloblets.fx`, since
    `eval-core.fx` and `eval-prims.fx` are at their 1000 lines). The Rust
    session told the declaration's hidden run by the companion's name
    prefix; it is now what is hoisted that is no definition (a load's is
    always its module's definition). forged, declared-again; the checker
    test and the CLI's syscalls and dumps tests.

302. **A frozen bloblet at `(const R)`, the details** (the user's design,
    2026-12-24, `TODO.md` §367's second phase: "const is something you
    intersect with a region", meaning frozen). Chosen without asking:
    freezing a frozen bloblet leaves it as it was, no effect, as the
    runtime's freeze is idempotent (before, `(write R)` at the old
    region); `(const @c)` is `const`, an `@` constant never ending, as the
    heap does not, so the two are each below the other by frozen data's
    covariance and one form is kept; `(const (const r))` refused ("is
    frozen already"); `make-bloblet` checked against a frozen bloblet
    makes its own region, as it did against `(frozen …)`; the cell
    verifier keeps a read of data frozen into a region that ends as an
    effect, as both checkers do (it dropped every frozen read: F2's gap,
    in the verifier alone); "this writes frozen data" names the region
    written, not `const` whatever it was. The `(frozen T …)` form refused
    with a message saying the region is `(const r)`. The type's flag is
    gone from both checkers and their shared encoding (`reps.rs`,
    `check-reps.fx`), so frozenness has one source, the region.

303. **A load's hidden global defined only as a load** (`TODO.md` §366's
    third finding; the user's "sure §366 item 3", 2026-12-24). The fault
    was larger than the hidden line the scan saw: a user definition of
    `%shared:key` was taken by the Rust checker for later loads of `key`,
    while the FX-26 checker loaded the file. Chosen: refuse, in both
    parsers, a `define` or `define*` of a `%shared:` name whose value is
    not `(%loaded "key" "path")` of the same key, and any `define-rec`
    binding of one, rather than track loads by identity in the checkers:
    only the syntax shows the key (the checkers see the file's module, and
    a `%loaded` of another key would be taken for this one), and with the
    rule every global of the name is a genuine load, so the prefix tests
    elsewhere (both checkers' visibility of hidden globals inside loads,
    `x.fx..t` names, `query.rs`'s listing) need no change. A program's own
    `(define %shared:key (%loaded "key" "path"))` stays allowed: it loads
    the file, its value that file's module. Not reserved: a local binder
    of such a name, which no load sees. The FX-26 rule in a module of its
    own (`parser-shared.fx`), `parser-top.fx` being at 1000 lines, failing
    through the caller's `pfail`, its instance of `parser.fx` not the
    caller's.

304. **Structural fixes of the rest of `TODO.md` §366's findings** (the
    user's "Yes", 2026-12-25, to probing them, and to the fixes proposed
    after; the reserved character for internal names, agreed the same
    day, comes after these). Each name made of parts is written so that
    it gives its parts back, rather than refusing user names that contain
    a separator: a module path's member with `.`, `|` or `\` written
    between bars (`m.|a.b|..t`), which keys paths in both checkers and
    shows them; a file's macro's internal name, `%syntax:key@inst:name`,
    with the instance barred where it has `:` or `@` and the macro's name
    where it has `:` (the file key left as it is, its `@` rare; to be
    closed by the reserved character's phase, which revisits these
    names). A load's abstract type read back by its file's basename,
    `x.fx..t`, is refused where two loaded files share the basename and
    both have `t`, rather than shown by full path (which would change
    every message naming a load's type): the name is a session step's
    text, and an ambiguous one must not pick. File numbers in ranges by
    kind (loads, macro files, session texts, query sources), each
    refused when full rather than overflowing into the next; session texts
    keep the program's place base, as before. A `.fasl`'s routes resolved
    in its type alone, since the members kept to be inlined never name a
    load (`fasl_inline_type` refuses a `%` in their types; their writer
    names only the standard scope's globals). `fixpt dump` reads a failure
    as `!! ` with a space, as every other caller does: no written value
    begins so, a symbol of a space being written in bars, a string in
    quotes. Shadow mode's report writes the macro's name as the writer
    writes a symbol, and reads it to its closing bar or first backtick.

305. **`§` reserved for the front end's names, its first stage** (`TODO.md`
    §366; the user's agreement to a reserved character, 2026-12-25, and
    choice of a visible rare one; the design of two reading modes, the
    user's "a guarded mode for untrusted code, and a trusted mode for code
    that is part of our trusted computing base"). Chosen without asking:
    `§` itself (the user chose a visible rare character, `§` the example
    given); trust by the reading's context, not the file, since a program
    may load any of the front end's files (`fx26:compile-state.fx`), and
    one whose functions make `§` names from a program's strings would hand
    it them: so a program's loads, of front-end files too, read as its
    own, and such a file is refused; `heap_syn::own_texts` (and a guard,
    `OwnTexts`, for tests of the front end's parts) around what builds the
    front end (the lowering, the register code, the reader's licence, the
    bootstrap compile, the facts prewarmed), the standard environment's
    text, both readers; the reader written in FX-26 told by a flag the
    conductor holds, set and set back around each read and parse Rust
    drives (a front end's build nested in a program's parse, a
    transformer's namespace, left it set before: a hole, found by a
    test); `string->symbol` a new primitive (`%fx26-string->symbol`,
    last), the plain one the front end's `§string->symbol`, and `gensym`'s
    prefix checked, since staged code and macros turn run-time symbols
    into names; FX-26 `string->symbol` no longer listed as never failing.
    A latent fault found on the way and fixed: `call_procedural` rooted the
    use's datum only in the attempt to run the transformer in place, so the
    fallback to the transformers' session read it moved by a collection
    (seen as `#<unknown>`, when the extra reads changed when collections
    ran).

306. **The front end's module bindings named with `§`** (`TODO.md` §366,
    the reserved character's second stage; the user's design, 2026-12-25).
    The families a module binding of the front end's own is named by, and
    which `name_module` left unrenamed by a `%` before them, renamed in both
    front ends, their docs and tests: `§include` (and `-k`, `-scope`),
    `§hinclude-k`, `§frame:…`, `§extend-0`/`-1`, `§included`; found by
    logging every binding the exemption met over the module and macro
    tests, rather than by reading. The exemption is `§` now, so a
    program's `%m` is renamed as `m` is. Other checks that read any `%`
    name as hidden (shown members, a file's own values, messages) take `§`
    too. The front end's code makes names with `§string->symbol` wherever
    it derives a name from names (170 sites, by a script): the evaluator,
    the reader (which checks first), the macro library and the standard
    libraries keep the checking one, as they act for a program. Texts the
    front end writes and reads again read as its own: a module file's
    frame, apart from the file's text (`read_load_at`, which reads the two
    apart and joins their forms), a `.fasl`'s text, and the scan for a
    text's loads (which only gathers them; the reading refuses).

307. **`%keys-t` said only of a module type's own `t`** (`TODO.md` §366).
    Not moved to `§`, as the reserved character's plan had it: programs
    write `(desc %keys-t int)` in signatures, documented, to ask for a
    `t` that compares by its representation. The fault was that a module
    type could hold `%keys-t` with no `t` of its own (written so, or with
    `t` hidden), and `keyed_renamed` pairs the component with an abstract
    type by name, so an `include` beside another `t` paired it with that
    one. Chosen: the invariant that a `%keys-N` goes with its module type's
    `N`, at the two places a module type is made without it: a written
    `moduleof` refuses one with no `(abs N …)` before it, and hiding `N`
    hides `%keys-N` (both checkers). An `include` and then a definition of
    `t` again was refused already (defined twice).

308. **A program's names held apart from the front end's, by an escape in
    the held text** (`TODO.md` §366; the user's direction, 2026-12-26:
    "nonforgeability be part of the underlying representation of
    symbols", and "This is fine" to a separate kind of internal symbol
    with `|§x|` as a program's name's written form). Chosen without
    asking: the representation is the symbol's text, not a separate
    index: a program's name starting with `§` or `¤` is held as `¤` then
    the name (`fixpt_read::ordinary_text`), one to one, never starting
    with `§`. Why not the separate index described to the user: both
    front ends make names of names by string building (`§` + `x` +
    `~K.N`, `m..t`, `%keys-t`), and a separate kind would have to be
    carried through each, where a held text keeps every derivation as it
    was, "starts with `§`" still the front end's own, and the Rust
    front end's `Sym` is the heap's text. `¤` rather than a doubled `§`,
    which a front-end `§` before it would make ambiguous (`§` + `§§y`).
    `symbol->string`, `display` and `show`'s labels undo it; the
    front end's messages and printed types show the held text (`¤§x`),
    both front ends alike. In the front end's own texts, a name whose
    first character is written bare is held as its text is (so the type
    printer's bare `¤§x` reads back); in a program's, a bare first `§` is
    refused and every name held as `ordinary_text`'s. `symbol-compare`
    keeps comparing held texts (a program's names starting with `§` or
    `¤` order by their held text). `string->symbol` and `gensym` are
    total again, back in the compilers' direct lists. `§symbol->string`
    replaces `symbol->string` only in the front-end files that already
    made or tested its names with `§` (53); the 34 that never did keep
    the plain one, which is right where no front-end name is built or
    told apart, and keeps them loadable by a program (`readings.fx`,
    which a program's `parser-ids.fx` loads, was refused when changed). The eager reader
    split (`eager-reader-chars.fx`) to keep within tidy's 1000 lines.

309. **The binding names read as a path's or a load's moved to `§`**
    (`TODO.md` §366; the user's "Move them", 2026-12-26). Beyond the three
    named, `%with:`, `%opened:` and `%shared:`, moved too: `%path:`, the
    name a path's binding has, which `k-module-path-shown` and
    `path_shown` read beside `%with:`, and the Rust parser's description
    scope mark `%with` (now `§with`), of the same family. Not moved:
    `%loaded`, a form a program may write (a load by key, its value the
    file's module, harmless now that only a load defines `§shared:`), and
    the standard environment's `%prelude:` names. CLAUDE_CHOICES.md 303's
    rule, refusing a program's definition of a `%shared:` name not a
    load's, is gone, and `parser-shared.fx` with it: no program can write
    `§shared:`, and a program's `%shared:key` or `|§shared:key|` is its
    own global, which no load takes. The FX-26 checker's files show names
    by held text everywhere (`§symbol->string` in every `check-*.fx`), as
    the Rust checker does: an effect's `(globals ¤§shared:f)` was shown
    decoded by the FX-26 one; no program loads a checker file. The
    shaper's `shared-name?` reads held text, so a program's
    `|§shared:key|` is not taken for a load.

310. **A file's and a module's macro names, and a `.fasl`'s routes, apart
    by construction** (`TODO.md` §366's last named items; the user's "Keep
    going", 2026-12-26). `%syntax:` and `%fasl-dep:` moved to `§`, so no
    program writes them. A file's macro's name is `§syntax:f{key}…`, a
    module's `§syntax:m{tag}…`, rather than parsing the key's shape to tell
    them apart (a relative key may look like a module's tag). The key is
    barred where it has an `@` (`name_part(key, ['@'])`, `key-part`),
    which joins an instance's name to it, so `a.fx@x` the file and `a.fx`
    instance `x` are apart (shown by running: `(1 1)` for `(1 2)` with the
    bars taken out, `modules/at-key-instances.fx`); the FX-26 expander's
    one reading of a key out of a name (`given-macros-defined!`) parses it
    back (`member-key`, `part-read`) rather than cutting at a fixed
    offset. A `.fasl`'s route is looked for as a symbol of its own only,
    never inside a string, a barred name or another symbol (`quoted_len`),
    since the type's text shows a program's names as held (`¤§fasl-dep:0`).
    The module-against-file meeting was not reproduced (it needs a key
    equal to a module's hashed tag); argued only. Found while reading and
    left for the next step: `%~K.N:x` aliases and `%syntax-N` step globals.

311. **A procedural macro's alias made only by `rename`** (`TODO.md`
    §366; the user chose this, "(a)", 2026-12-26; how it is done is mine).
    Shown by running first: a transformer writing `'%~1570682455.1:tmp`
    was taken for `bind-def`'s alias, captured by its `define`, which took
    over the program's own global of that spelling (`(1 2000)` for
    `(1000 2000)`, `procedural/alias-forged.fx`). Aliases are `§~K.N:x`
    now, in both expanders. The prelude's `rename` makes `§~:x` with
    `§string->symbol`, and the expander alone tags it, so no transformer
    names another expansion's alias: a name it writes or makes with
    `string->symbol` is its own. For the prelude to write `§`, phase 1's
    session compiler has a field `own` (`own-reading!`, `phase1.rs`'s
    `E_OWN`), set around the prelude alone, rather than a new primitive
    that a program could name. A syntactic closure's mark `%sc` and the
    environments `%env:use`, `%env:macro`, the same kind of name, moved to
    `§` too. Shadow mode re-reads the elaborations the front end wrote,
    which hold `syntax-rules`' aliases: now read as its own text
    (`heap_syn::own_texts`, in `shadow::rust_check` and `shadow_judged`).
    The gensym tests' `"%~"` prefix is an arbitrary prefix, left. The
    FX-26 expander's three tests of whether a name is a program's path,
    `a::b` (`path-sep`, `path-named?`, `parser-top.fx`'s), left out names
    starting with `%` only, where the Rust one's (`path_named`) leaves out
    `§` too: an alias `§~K.N:env2::m-frame` was taken for a path by FX-26's
    alone (`a_bundle_over_a_bundle_gives_its_members_types`); now alike.

312. **A session's syntax step defines nothing else** (`TODO.md` §366; the
    user's "do all that", 2026-12-26, after asking why the padding was
    there). The padding, `(define %syntax-N #u)` after a syntax step's text,
    was mine, in b18bd9b9 (2026-11-26), never recorded here: it let such a
    step through the commit path built for value definitions, whose Rust
    side wanted a form left after expansion (`forms[0]`; the FX-26 side's
    `session-step-of` takes none as it is, tried and run). It took over a program's own
    global of the name (shown with the build before: "argument 1 is a
    unit, where a int is expected", `a_sessions_syntax_step_defines_no_global`,
    every staging machine). Now each commit takes a step that leaves no
    form: the Rust one checks nothing (`Defining` empty) and keeps the
    text. An import's hidden module, which does name a
    module, is `§import-N`; for it to read, a syntax step's text is read as
    the front end's own on both sides (`sessions26::own_step`: the session
    compiler's `own` field, 311's, and `heap_syn::own_texts` for
    `step_loads`). That is sound because the front end wrote the text from
    the code's datum, in which any name a program made is barred (`|§x|`),
    and a program makes no name the front end's.

313. **`jit_lines`'s `rows_of` takes a directory per call** (the user's
    "yeah", 2026-12-26, to making it unique per call). Named by machine
    and process alone, two tests of one machine run as threads of one
    process (libtest, not nextest) shared it and its `lines.txt`, each
    run's rows written into the other's and the directory removed under
    it. Chosen: a counter in the name, not the program file's name, so
    that no two calls share one whatever programs the tests run.

314. **`mmap-file`'s bytes mapped shared, read-only** (the user's "sounds
    fine", 2026-12-26, to the proposal). On macOS a private file mapping
    keeps the bytes the file held, cut short or written in place after it,
    so a read past the new end was no `SIGBUS` and the run went on with
    the old bytes (`a_mapped_file_cut_short_ends_the_run_said` failed on
    the arm64 Mac since it was written); on Linux an unwritten private page
    is the file's, as a shared one is. Chosen, without asking, the shape:
    `Mapped::map_over` takes a `Share` (private or shared), and `Words`
    gains `map_shared_from` beside `map_from`, read-only, which
    `Heap::map_bytes` alone uses; an image's splice and the code's view
    stay private, as they are written or must agree with the heap's view.

315. **`fixpt_lldb.py` calls the runtime's functions by their symbols'
    addresses** (the user's "Fix fixpt_lldb.py first", 2026-12-26). By
    name, in a debug build, lldb's expression lookup found
    `fixpt_debug_show` twice in the debugging information and refused it
    as ambiguous, so `fx-frame` showed no values
    (`lldb_shows_the_frames_values` failed in the debug suite alone).
    Chosen: `target.FindSymbols(name)`, its one load address cast to the
    function's type, for `fixpt_debug_show` and `fixpt_place_at` both; a
    name with no address, or more than one, is said rather than guessed.

316. **A template's binders' fresh names are `§x:K.N`** (`TODO.md` §366;
    the user's "Go", 2026-12-26, after asking whether such a global is ever
    referenced: by its expansion alone, as `define-counter`'s `count`).
    Shown by running with the build before: a program's own
    `%seen:41807190.1` was taken over by `check`'s `define`, and a raw
    `'%tmp:1669246730.1` placed in `with-tmp`'s `let` was captured by its
    local (`1` for `1000` each; `macros/fresh-forged.fx`,
    `procedural/fresh-forged-local.fx`). Both expanders, transcription and
    template checking alike (`macros.rs`'s two, `macros.fx`'s `fresh-name`,
    `macros-templates.fx`'s `bvar-binds`). The template checker's other
    names (`%template:`, `%KIND-of-n`, `%contract:`) are left in §366, not
    read yet. The FX-26 checker's printer showed a type by a fresh name,
    `§cell:K.N`, where the Rust one's shows what it stands for: its
    `k-own-name?` left out `%` names only, the Rust one's (`check.rs`)
    `§` too; now alike.

317. **A stage's and a session's wrapping is the front end's own text**
    (`TODO.md` §366; the user's "Lets finish §366", 2026-12-26). The
    names a wrapping gives the code's types, `%stage-type`,
    `%stage-module-type`, `%stage-result-type` and `%stage-effect`, were
    a program's to write: staged code's `(the %stage-type 5)` was checked
    against the stage's own type, and a session step's
    `%stage-result-type` was the session's (on every staging machine,
    shown with the build before). Now `§stage-type` and its kin, which
    needs the wrapping read as the front end's own text. That is sound
    because the code in it is the front end's writing too: a datum
    written out (`write_value`, `ev-code-pieces`), a program's `§` and `¤`
    names barred, `|§x|`, so read back the same. What the code loads, the
    files and the macro files an `import-with-syntax` reads as it is
    expanded, stays a program's: the Rust checker's `read_own_in` reads
    the text alone as its own, not its expansion; the FX-26 front end's
    `staged` reads its `whole` as its own (`read-as`), its `step-loaded`
    the files as a program's always; `loads_given` takes whether the text
    is its own, its files a program's. A session's every step is read so
    (`sessions26::step_making`, the Rust one's `read`, `keep` and
    `compile_run`), which retires `own_step`. Kept: `stage-module`, the
    module's name in the wrapping, which `programs/stage/kept.fx` says
    every stage sees, the code's to name. Also respelled with `§`, each a
    name a program wrote and the front end took for its own (shown with
    the build before): a template check's global and its holes,
    `§template:m:K`, `§h:`, `§a:`, `§type-of-e`, `§effect-of-e` (a
    program's `(define %template:x …)` had no line in `fixpt check`); a
    procedural macro's contract's renamed binders, `§contract:K:x` (a
    body's `%contract:0:x` was taken for the binder: "its expansion
    depends on how its use's bound names are spelled"); and the FX-26
    checker's "none", `§none` (`#:seal %none`, a `moduleof`'s binder
    `%none`, refused there, the checkers disagreeing).

318. **Type names starting with `%` are shown** (`TODO.md` §366). Both
    checkers' printers left a type name starting with `%` unshown, for the
    names the wrapping gave the step's types; those are `§` now (317), so
    a program's `(define-type %pt …)` is shown by its name, as any of its
    names (`Checker::type_names`, `k-own-name?`), as the restriction's
    reason is gone. The other filters of `%` and `§` alike are left in
    §366, each to be read for a `%` name of the front end's that still
    reaches it.

319. **The front end's standard bindings are `§`, the prelude's a built-in
    module's alone** (`TODO.md` §366, group D; the user's "Yes", 2026-12-26,
    to the sorted list). 19 bindings only the front end names are `§`
    (`§vlambda`, `§place-of`, `§stage-wrap`, `§session-eval-*`,
    `§macros:*`, `§reify-rep`, `§keys-plan`, `§written`, `§fasl-value`,
    `§fasl-effects`, and the `.fasl` texts' `§fasl-inlines`, `§fasl:N`,
    `§fasl-p`, `§fasl-type-k`). `%fasl-value`, `(poly ((t type)) t)`, was a
    value of any type to a program's checkers. The five the prelude's
    `session-commit!` and `mapping-update!` call (`%session-ready`,
    `%session-committed!`, `%mapping-entry*`) stay `%` and join
    `built_in_only`, as `%prelude:*` (309): the prelude is a built-in module,
    which a program loads and which is read as the program's, so it names
    no `§`. `stage/commit.fx` called `session-commit!`'s two halves apart
    to show the initializer runs at `go`; now it shows it runs at the
    commit, not the check, through `session-commit!`, the program's form.
    Every reader of a `.fasl`'s texts reads them as the front end's own,
    which they are: the load's type (`read_module_file_own`, the read
    alone, what it loads parsed outside as a program's; before, its loads
    were read inside `own_texts` too), a program's declarations, written,
    read back and loaded (`read_own_in`), checked by the FX-26 checker
    (`check_only_typed`, `check_only` under `told_own`), a printed type
    read back (`fasl_parse_type`) and an inlined member's (`reads_back`).

320. **Every name the front end makes for itself starts with `§`; no
    filter tells the front end's names by `%`** (`TODO.md` §366, its last;
    the user's "Let's finish §366, I want to stop having to come back to
    it", 2026-12-27). Rather than probe each `%` name left for a hole, the
    rule that closes the class: what the front end names for itself, in
    FX-26's namespace or in a table beside a program's names, is `§`. Moved:
    group C (`§session-check`, `§reify-*`); the kernel's forms the expander
    writes (`§app`, `§datum`, `§construct`) and the parser's
    (`§identity-via-rep`, `§show`, `§type-made`, `§input-made`,
    `§placing-in`); its fresh binders (`§case-key`, `§typecase-value`, …,
    fresh against their form already); the expander's (`§part:`, `§ft:`,
    `§fr:`, `§module-syntax`, `§module-probe`, `§module-around`, `§run-`,
    `§sel`, `§x1…`, `§p1…`, `§p.`, `§a1…`); phase 1's (`§transformer:`,
    `§er-rename`, `§er-compare`, `§make-syntactic-closure`, `§identifier?`,
    `§identifier=?`, `§phase1:…`, `§syntax-kept`); the macro elaborator's
    term variables and the witness's user names (`§e…`, `§g…`, `§c`,
    `§r…`, `§cl…`, `§refs…`, `§loop…`, `§rest…`, `§lift`, `§:x`, which was
    `%:x`); the compiler environment's `§if`, the worlds graph's `§start`,
    a hole's `§hole`. Every phase-1 step is read as the front end's own
    text, as its texts are written out from syntax (`Syn::written`,
    `syn-text`), the files they load a program's. Kept `%`, each a
    program's to write on purpose: group A (a built-in module's alone),
    group B and `%syscall-available?`, `%syscall-declared?`,
    `%mapping-store-publish!` (documented, each call checked or harmless),
    `%loaded` (309), `%keys-t` (a description a program names in its
    `moduleof`, `run/identity-via-rep.fx`; its forging refused by
    structure). Not FX-26's namespace, so left: the lowered code's names
    (`%make-frozen`, `%fx26-*`, compiled ops `%call` …), the reader's
    `#%fx`, the transformer protocol's request words. Then every filter's
    `%` half lifted (`check.rs`, `macros.rs`, `modules.rs`, `query.rs`,
    `session.rs`, `top.rs`, `unparse.rs`, `macros/shapes.rs`,
    `fasl_inline.rs`, and the FX-26 `path-sep`, `path-named?`, path test).
    And the FX-26 front end, compilers and evaluator's own work by a name's
    text as held (`§symbol->string`, `§string->symbol`), as the Rust side
    does (the shown text made a program's `|§x|` the front end's `§x` and
    a held `|¤...|` an ellipsis); the evaluator's printing and its
    program's `symbol->string` keep the shown text. A message names the
    form a program wrote from a table, not by stripping the operation's
    first character (`form_of`, `k-form-of`; the user's "why is infer.rs
    doing trim_start_matches('%')?"). Messages name a program's held name
    as held (`¤§x`), as docs/fx26.md says: no change. Two exceptions
    found by running: a front-end module a program loads (`readings.fx`,
    under `fx26:parser-ids.fx`) is read as the program's, so it keeps the
    shown text and names no `§`; and the REPL's `,disassemble` writes its
    stand-in places (`p1`, …) around the program's text, so they are a
    program's names, each one that text does not write. The macro
    elaborator's group key needs no `_` apart from a user's `%g0` now, its
    own being `§g0`.

321. **Unit is a value of its own at run time, with a shape of its own,
    `unit?`** (`TODO.md` §371; the user's "Yes give unit it owns runtime
    value. I honestly thought we had already done so", 2026-12-27). The
    heap had `Value::UNIT` and most primitives gave it, but the unit
    literal compiled to the symbol `#u` (both compilers, `%fx26-unit-cell`,
    `runtime.scm`'s `%fx26-unit`), as did 14 primitives' and the
    scheduler's results and the engines' aborts: `(symbol? #u)` was `#t`
    and `(symbol? (set r 1))` `#f`, on every machine and the evaluator,
    which copied it. Now `Value::UNIT` everywhere; the data encoding's
    "unit is the symbol `#u` too" gone; the verifier tells unit by its
    value. Both checkers gave unit the symbol's shape, which narrowing by
    `symbol?` relied on, so unit has its own, last (18, none before it
    moved), its predicate named `unit?` as the others are (`int?`,
    `utf8?`), `typecase`'s `unit`; the primitive `%fx26-unit?` last in
    `prim.rs`, never collecting; the layouts blessed. `(oneof symbol unit)`
    is a union now (refused before: one shape). FX-87 and FX-91, whose
    unit is the symbol `#u` by their definition, are untouched: only
    FX-26's paths changed.

322. **`#t`, `#f` and `#u` are told by datum, not by name** (`TODO.md`
    §371, Kayak's request; the user's "Yes", 2026-12-27). FX-26's reader
    gives `#u` a datum of its own (`Datum::Unit`; `UnitSyntax::
    UnitOrBytevector`, FX-26's profile alone: FX-87 and FX-91 keep their
    symbol), and both front ends, the evaluator and the compilers take a
    literal by its datum: a symbol named `#t`, `#f` or `#u` is a name like
    any (the parsers' expressions, `case` data, `quoted_in` and the list
    constant, `typecase`'s and `case`'s direct variables, the spec checker,
    the expander's shapes, the lowering's quoted data). What the front end
    wrote as such a symbol is the datum now: a sum's empty payload, a
    process's `#u`, `#:relied #f`. Follows from it: `datum` includes `unit`
    (both checkers' one text), which unit's own shape (321) allows; unit a
    literal kind of a macro signature's, `unit`, both expanders; FX-26
    writes the symbol `#u` between bars (`write_value_fx26`, a writer's
    flag: FX-87's and the Scheme machine's unit is that symbol, written
    bare still). The eager reader's source, which a test reads as Scheme,
    gets unit as `(assert #t)`, not `#u`.

323. **A session step's expander is told the shapes of every global of the
    front end's own** (`TODO.md` §370, the user's "Look at that",
    2026-12-27). The FX-26 front end gave the expander the shapes of the
    globals a step's forms name (`k-global-shapes`), where the Rust one
    asks the checker lazily for any name's; a macro imported from a file
    opens the file's hidden global, `§shared:key`, which only its
    expansion names. Rather than guess which names an expansion may write,
    the rule is exact by the namespace: a program's text names its own
    globals, and only an expansion names the front end's (`§…`), so the
    shapes given are those of the forms' names and of each `§` global on
    the checker's trail. Its cost is a walk of the trail per step. Found on
    the way, seven `%§` first-character tests §366 left in the FX-26 front
    end, now `§` alone, as the Rust side's; and `check-program.fx`'s
    `k-own-name?`, which meant a program's name, renamed `k-programs-name?`
    (the print parts' `k-own-name?` means the opposite). And the heap's
    minor collection now counts as allocated the old space's words bumped
    since the last collection, which it dropped (a summary's words fell
    when a minor collection came, failing `mapping_lookup`'s test once the
    front end allocated a little more): fixed at the count, not by
    loosening the test.

324. **A session's syntax step is tried when it is checked, on both front
    ends** (`TODO.md` §372, the user's "Okay keep fixing that stuff",
    2026-12-27). The FX-26 front end's session tried a `define-syntax` or
    `import-with-syntax` step's form when checking it, so that a macro
    refused is refused there; the Rust one only read it at commit. The
    check is where a step is refused (an expression's, a definition's),
    so the Rust one follows: the form read and what it leaves checked
    under `scratch`, and the macros put back (`macros_kept`), which
    `scratch` does not restore.

326. **Formica's note settles what the user was not asked** (`TODO.md` §373,
    `docs/research/formica.md`, 2026-12-29). The user decided the port, its
    S-expressions, the bootstrap from FX-26, the Rust twin, the cubical
    theory in three stages, and the name. Chosen without asking, and open
    to change while nothing is built: the second stage in two parts, since
    the queue needs only the first; a third verdict, *unsupported*, so that
    a stage not built is never taken for a pass or a refusal; each twin
    written from numbered rules and not from the other, so that agreeing
    means something; AnTT's names for refusals, so that its fixtures'
    reasons can be compared; a solver's yes reported as trusted, not
    proved; proposition symbols and sealing left for later. (325 is named
    in `ea03b377`'s message but is not in this file there; left free.)

327. **A hole in the knot check, fixed before generative types are grouped**
    (`TODO.md` §374, 2026-12-29). Asking which analyses must follow a cycle
    through two generative names found one that did not follow two names at
    all: `docs/research/soundness-findings.md`, A4. Fixed in both checkers
    at once, by the general rule (what a representation hands to another
    type is where it keeps things), in a commit of its own. It refuses
    programs it accepted before, only those that keep a procedure where it
    reads and do not say `spin`, as the rule always asked; none of the
    repository's own programs did.

328. **How generative datatypes are built** (`TODO.md` §374, 2026-12-29).
    The user chose the forms and what they mean, and said to go ahead.
    Chosen without asking: the group is read as one form no program can
    write, `§datatypes`, followed by ordinary definitions, so that nothing
    after the checkers changes; a constructor sees inside its type as a
    conversion does, by its name, once, but is not recorded as the identity,
    which it is not; variance and knots are asked of every member only once
    all are read, since of a type not made yet either says nothing; the
    words come before the variants, and in the group form `#:generative`
    comes first; an `else` is given the datatype whole, as a sum of the
    variants left is no value of it; a definition that sees inside its type
    is compiled as a definition and then made native, not as an expression,
    which has no name to see by. A module's datatypes are abstract outside
    it, the narrower choice, which can be widened. The hole found in
    modules' abstract types (§375) is written up and not patched, since
    every sound rule refuses programs that check today.

329. **A conversion defined again is a new global** (`soundness-findings.md`,
    A6 and V1, 2026-12-29). Found and fixed without asking, being faults of
    soundness with one rule each and no program of this repository's
    refused. Of the ways to mend A6: not refusing such a definition, which
    the language allows of any name; nor forgetting what the checkers know
    of conversions, which would refuse loops that end; but the rule a module
    with abstract types already has, that what its type does not say of a
    global makes its redefinition a new one. For the verifier, a fact is
    kept until the next write it may not survive, rather than none being
    known of a global written twice.

330. **`TODO.md` §362's step 1 begun** (2026-12-29). The user took away its
    wait for Kayak ("Don't worry about fx26 work being delayed for after
    Kayak"), and had asked for autonomous work; the step's faults were
    "each worth having alone". Chosen without asking: that a specification
    may read a conversion's global and no other's, the least that lets an
    abstraction function be written as one would, since a conversion is the
    identity until it is defined again, and then what used it is checked
    again; and that at top level the solver sees every seal, a client's
    proof too, as there a client can unseal. What hides a representation
    from a proof is a module's type, left with the design of steps 2 to 5,
    which are the user's to settle.

331. **A generative type's conversions run at their place in a program**
    (2026-12-29). Found while probing §375: a generative type over a type a
    module gives could not be run. Chosen without asking, as a fault with one
    general rule behind it: only types go ahead of a program's values. The
    session hands the pieces written in FX-26 a `define-generative` under a
    head of the front end's own, `§define-generative`, which makes the type
    alone. §375 itself is left for the user: its count refuses nothing, but
    it is a rule of the language.

332. **The knot and cycle rules mended with nothing hidden** (2026-12-29).
    The user asked for the argument and §375's rule; the argument found four
    loops no name hides, and is worth nothing over rules that miss them, so
    they were mended in the same work without asking. It refuses programs
    that checked: two of this repository's, changed, and one of Heist's,
    left alone, its copy of the second. A procedure's parameters count as
    kept with it as its result does, though only the result was seen to loop:
    cautious, and it refuses nothing more of the programs counted.

333. **A `poly`'s instantiation that could tie a knot is refused**
    (2026-12-29), where TODO §375, as the user read it, recommended making
    what it gives say `spin`. That fails of a procedure given inside a
    reference, whose type may not change (`terminate/knot-poly-kept.fx`).
    Refusing one way in all cases was chosen over marking in some: the
    message says which procedure must say `spin`, and then the types carry
    it.

334. **A hidden type whose procedure has an effect not known is refused**
    (2026-12-29): `(subr e () int)`, `e` a variable, inside a module's
    abstract type, says `spin` or is not hidden. The other way, an abstract
    type that carries what it may read, was TODO §375's second, and puts
    more into every module's type. No program counted has one.

335. **`cwcc` with a receiver whose effect has a variable says `spin`**
    (2026-12-29): the variable may be given a `comefrom`, F9's case.

336. **`tempest` built in FX-26 now** (2026-12-29), on the user's "Go
    ahead" to a message that said it was design only: read as "build it".
    The form, its name and that tests alone run it are the user's; the rest
    of 337 to 339 is not.

337. **A test's region is known by its name**, `@tempest` or `@tempest/…`
    (2026-12-29), where the note had proposed a declaration,
    `(tempest-region @history)`. A region constant is not declared in FX-26,
    so a declaration would be the first; and a type is then readable without
    looking for one.

338. **Code outside a `tempest` may not name a variable whose type has
    storage at a test's region** (2026-12-29), and no more is asked of it:
    it may make such a cell and declare such a type. Refusing every
    expression of such a type was the other way: it needs an exception for
    each definition, and says no more. It refuses a type of a program's own
    whose representation names `@tempest`, since its conversions name one.

339. **An `assert` in a `tempest` is not proved by `fixpt verify`**
    (2026-12-29), which proves what a build runs. The word is still said to
    be verified; `docs/fx26.md` says what that leaves out.

340. **A specification says `(get c)`, and only of a `ref` named** by a
    parameter or a top-level definition (2026-12-30). `verified-specs.md`
    settled `old` and that effects give the frame; how a contract names a
    cell was open. The program's own word was chosen over a new one. A
    pair's parts, an array's, and a cell read from a cell wait for a need.

341. **A cell a specification reads must be one its procedure's effect says
    it reads** (2026-12-30). A test checks the contract inside the
    procedure, so its effect must have the read; and a contract about state
    the type does not mention would be hard to find.

342. **`old` is refused where an effect variable is, not only `comefrom`**
    (2026-12-30), as the note said. It refuses `old` on every procedure that
    runs a caller's of any effect. A `(get c)` that is not `old` may be said
    there.

343. **The verifier's two faults found on the way are fixed with this**
    (2026-12-30; `soundness-findings.md`, V2 and V3), not apart: V2's fix,
    what a cell held as of which write, is what `old` is made of.

344. **`fixpt test` gives two `ref`s of one type one cell on every other
    input** (2026-12-30): a contract that forgets they may be one is the
    likeliest false one, and new cells alone never show it.

345. **Where a bare `(get c)` is enough is `path_killed`'s to say**
    (2026-12-30). That `old` or `new` must be said where the region is
    written is the user's; "may change" also counts a second return and an
    effect not known, by the rule the checkers and the verifier have.

346. **Types are shown with `new` said, though it was not** (2026-12-30): a
    printer that left it out would have to ask the rule of an effect, and
    what is shown reads back either way.

347. **`old` and `new` are refused within one another** (2026-12-30): the
    inner one could win, but whoever writes it has likely made a mistake.

348. **`ghost` shares `tempest`'s code and rules** (2026-12-30), with its own
    regions and mark: two kinds of one thing, what a build leaves out. That
    `fixpt verify` proves a program with both kept is the user's ("Yes A").

349. **`ghost` code may fail** (2026-12-30), where the design note said it
    must not. No effect says that code cannot, and a rule would refuse `car`.
    It is sound because the verifier learns nothing from a failure, which
    was tried first; `verified-specs.md`, §4, says what that rests on.

350. **A specification that reads a `@tempest` cell is tested and proved, and
    one that reads a ghost cell is proved only** (2026-12-30). `fixpt test`
    says what it left out, and does not run a procedure whose `requires` it
    cannot check, as each input might be one the procedure does not take.

351. **A snapshot is a ghost cell, for now** (2026-12-30). A `(ghost T)`
    value would cost a build nothing, but is a type of its own in both
    checkers; it waits for a need.

352. **A type with an invariant names a witness** (2026-12-30), and it is not
    optional. Without one, a type with no values made a false `assert` after
    failing ghost code verify. Forbidding ghost code to fail would do too,
    and would refuse `car` (349).

353. **An invariant is the conversions' `requires` and `ensures`**
    (2026-12-30), not a new thing in types: the call rule, the messages, and
    the comparing of procedure types are those of specifications. It is said
    `(x p)`, as `(ensures r p)` is.

354. **First of `define-generative`, not `define-datatype`** (2026-12-30),
    where the design note had it. A datatype's needs a rule at each `tagcase`
    arm; this needs none, and a sum may be a `define-generative`'s type.

355. **A word that handles a value of a type with none is not verified**
    (2026-12-30), whether ghost code reaches it or not. The alternatives were
    to refuse such types, which are legal and harmless when run, or ghost
    code that may fail, which no effect says (349). A constructor that takes
    only its own type is so not verified, though nothing is wrong with it.

356. **A datatype's invariant is said of a variant, of its named members**
    (2026-12-30): `(purse-of (coins : ints) #:invariant (fair? coins))`,
    where the design note had one for the whole type, which could name only
    the members of a type of one variant. Members are named as a `subr`'s
    parameters are.

357. **A datatype's witness is a call of one of its constructors, and owed
    only if every variant has an invariant** (2026-12-30). Another
    expression could fail and so owe nothing. With a variant that has none,
    whether the type has a value is found as for any datatype (355).

358. **A datatype with an invariant has no `#:seal`** (2026-12-30), rather
    than one that requires each variant's: a proposition has no `tagcase`.

359. **`holds` is the proof of a cofibration that holds** (2026-12-31), as an
    argument: `(u holds)`. The design note had no way to write one. AnTT's `*`
    is multiplication in FX. A proof has no variable: the 11 fixtures that
    misuse one are left out.

360. **Formica has declared records, `fcoe` and `tcoe`** (2026-12-31), which the
    design note left out. The first lift a type to a higher level; the others
    are met in printed normal forms, and `fcoe` in faces.

361. **`(eliminator X level …)` is a constant, and `elim` an abbreviation**
    (2026-12-31), as in AnTT, whose fixtures apply it to a part of its
    arguments.

362. **A field may have a local name, `(f x T)`** (2026-12-31), and may be
    numbered. With one name, a pair inside a pair could not mean the outer
    pair's first field, which the prelude's `equiv` needs.

363. **Constructors' names are unique in a Formica program** (2026-12-31).
    AnTT's `X.c` settles by name what our elaborator can. The importer writes
    `X.c`, as one name, where two types share one.

364. **Inside its declaration a data type is written bare** (2026-12-31),
    without its parameters, which cannot differ there. AnTT writes them and
    checks. Eight fixtures about that check are left out.

365. **The rules fix the order of premises, and so the refusal and its place**
    (2026-12-31), since the twins are compared on them. AnTT leaves both to its
    fixtures; where one shows another refusal, our rule changes.

366. **The importer is a Python script, and leaves out what it cannot say**
    (2026-12-31). It is run by hand, rarely, and is not trusted: a kernel's
    verdict on each fixture is what tests it. Two fixtures that AnTT keeps in
    `third_party/`, under other notices, are left out too: the user's yes was to
    AnTT's own.
