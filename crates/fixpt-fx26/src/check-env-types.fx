;;; The types of `check-env.fx`, its `check-env-module`: a module file of no
;;; state, which it loads, and so may its clients (`TODO.md` §68); its
;;; items in the order they were there.

;; The types these use, from the files that define them.
(hide (define check-types-types (load-module "fx26:check-types-types.fx")))
(import check-types-types (type k-ds k-ids k-names k-at k-conv k-descs syn k-parts k-anchors
                                k-anchor-paths)
        (effect kstate checks))
(hide (define table-types (load-module "fx26:table-types.fx")))
(define-type table (select table-types table))
;; Bindings, as lists of them are passed around.
(define-type k-bindings (listof (pairof symbol int @t) acyclic))
;; Value variables in scope: for each name, the types it is bound to,
;; innermost first; and the names bound, newest first, so that a scope is
;; left by unbinding back to a mark (`k-mark`, `k-unbind-to`). A lookup is
;; a table's, not a walk down every binding in scope.
(define-type k-stack (listof int acyclic))
;; Whether each binding in `k-env` is of a known procedure: one a `define`,
;; `letrec`, `define-rec`, or a `let` of a `lambda` made. A call of one runs
;; code the checker has seen; a call of anything else might run a closure
;; fetched from the store. By binding, in step with `k-env`, not by name and
;; type, so a parameter that shadows one is not taken for it
;; (`docs/research/soundness-findings.md`, F1).
;; For each name, a flag for each of its bindings in `k-env`, innermost
;; first.
(define-type k-flags (ref (table symbol (listof bool acyclic) @t) @t))
;; The type `s` is bound to, or -1.
;; Globals broken by a redefinition (`k-defining`): the name, how many
;; bindings it had then (so which one is broken), and why. A use of a broken
;; binding is an error saying why, until the name is defined again.
(define-type k-break (productof (1 symbol) (2 int) (3 string)))
;; The operator of the application being checked, past any `proj` or
;; `the`, by name and place: where a second-class standard operation may be
;; named (F15, F16).
(define-type k-op-mark (productof (1 symbol) (2 k-at)))
;; What the expander relied on of a module a form opens (`#:relied`, the
;; parser's `relied`): what it is, 0 none written, 1 not known, 2 the names
;; its references found the module gives; and those names, values' and
;; descriptions' (`ast::Relied`).
(define-type k-record (productof (1 int) (2 k-names) (3 k-names)))
;; A form or a module expression held to its record where it is checked:
;; where it is, the record, what was read past it (`withs_reading`), and the
;; module's name, as said, or `||`.
(define-type k-held (productof (1 k-at) (2 k-record) (3 (ref k-names @t)) (4 symbol)))
(define-type k-helds (listof k-held acyclic))
;; Description names in scope, innermost first.
(define-type k-scope (listof (pairof symbol k-ds @t) acyclic))
;; What checking found of an expression that running needs, for the
;; compilers and the evaluator (`checked-extracts`):
(hide (define parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p))))
(define-type k-datum (select parser-types k-datum))
(define-datatype k-noted
  ;; What an operation needs that only the types say (`k-datum`).
  (n-datum k-datum)
  ;; The expression's effect, summarized (`k-summary`).
  (n-summary int)
  ;; A procedure converted to a convention: what `%fx26-convert` is given.
  (n-conversion int)
  ;; An `apply` whose list is at `acyclic`, which it need not copy.
  (n-apply-shares)
  ;; A definition's value that is a list nothing writes.
  (n-frozen-define)
  ;; A `(with #%fx n)` that is the plain `n`.
  (n-plain-fx)
  ;; A call: its callee's convention, which it is compiled in.
  (n-call k-conv)
  ;; What a `stage` is checked against (`docs/research/eval.md`), which
  ;; `%fx26-stage` is given with its code, for the checker that runs then:
  ;; `fresh` or "" (a `reify-region`'s of a region of its own); the names
  ;; of the variables whose evidence it is given (`(given …)`), in order;
  ;; and the type it is checked as, as a rep (`k-staged-rep`), or `#f`. A
  ;; `reify-…`'s: what it is of, as evidence's rep (`k-reified`). And the
  ;; rep's digest (`readings.fx`'s `fold-rep`; 0 for `#f`): the fact as
  ;; `validate` compares it, the cell being one only the runtime reads.
  (n-staged string string wcell int)
  ;; An `equal?`: what its operands' types say it runs as (`k-equal-as`;
  ;; the Rust checker's `EqualAs`), 0 itself. Not compared between an
  ;; `allof`'s members: where two differ, the compiler runs it as itself.
  (n-equal int)
  ;; Of the `n-shown`, an `eqv?`'s, its witness one no program sees: the
  ;; compilers make it its plan (`%keys-plan`, `TODO.md` §325); an
  ;; `identity-of`'s is a value a program may show, and stays as it is.
  (n-eqv-plan)
  ;; A call the compilers give a description first, which no program writes
  ;; (`TODO.md` §357, §358): of the standard `display` or `write`, how its
  ;; operand's type is printed (`k-note-shown`); of `rep-of`, its type's; of
  ;; `identity-of`, `eqv?`, the data forms, a mapping's file's and store's, how
  ;; keys compare or data is held (`k-identity-of`, `k-eqv-keys`).
  (n-shown datum))
;; Each keyed by the expression (its identity, `k-at`).
(define-type k-fact (productof (1 k-at) (2 k-noted)))
(define-type k-facts (listof k-fact acyclic))
;; Each `with` checked, its identity, and its module's values its body names,
;; with their positions in the module, newest first: a `with`'s body sees
;; them, once checking has found them; a re-export, of one value, binds one.
(define-type k-with-noted (productof (1 k-at) (2 k-names) (3 k-ids)))
(define-type k-with-list (listof k-with-noted acyclic))
;; While a module's order is checked (`check-modorder.fx`): each earlier
;; item whose value is a module as written, and its values' names, which a
;; `with` of it not checked yet binds.
(define-type k-hazard-list (listof (productof (1 symbol) (2 k-names)) acyclic))
;; Each module given where a type of fewer values, or the same in another
;; order, is wanted (`k-reshape-at`): which, and for each value that type
;; has, its position in the module given. Made into a module of that layout.
;; Where each value is taken from: value `k` of the module given, or value
;; `j` of the module that is its value `k` (`extend`, `include`, `hide`;
;; Rust's `Pick`).
(define-datatype k-pick (pick-value int) (pick-path int int))
(define-type k-picks (listof k-pick acyclic))
(define-type k-reshaped (productof (1 k-at) (2 k-picks)))
(define-type k-reshape-list (listof k-reshaped acyclic))
;; What `k-reshapes` held for each module before `k-reshape-at` first reshaped it (an `extend`'s
;; positions, or none, `nil`): what a reshape of it checked again is made onto.
(define-type k-reshape-base-list (listof (productof (1 k-at) (2 (listof k-picks acyclic))) acyclic))
;; While a `lambda` is checked against each member of an `allof`, one frame
;; per `allof`, innermost first (`check-allof.fx`): each `tagcase` arm a
;; member's type rules out, skipped, by its body's place, with how many
;; members skipped it and what its error names (the subject's type, the
;; tag); and where the member being checked skipped one; how many members
;; there are, which is checked, and each `if` branch skipped, by its place,
;; with the members that skipped it. Rust's `DeadArms`.
(define-type k-dead-arm (productof (1 int) (2 int) (3 int) (4 int) (5 symbol) (6 int)))
;; (The skipped are by the keys of what is in them, each `k` and its
;; reading: `k-keys-onto`.)
(define-type k-spans (listof (productof (1 int) (2 int)) acyclic))
(define-type k-dead-branch (productof (1 k-at) (2 (listof int acyclic))))
(define-type k-dead-frame
  (productof (1 (listof k-dead-arm acyclic)) (2 k-spans) (3 int) (4 int)
             (5 (listof k-dead-branch acyclic))))
(define-type k-dead-frames (listof k-dead-frame acyclic))
;; `with`'s `select` nodes and what each falls back to (`k-with-fallbacks`).
(define-type k-fallbacks (listof (productof (1 int) (2 int)) acyclic))
;; While a type's `select`s are resolved (`k-resolve-selects`): what each
;; is, `(m t)` and the type; none otherwise.
(define-type k-selected (productof (1 symbol) (2 symbol) (3 int)))
(define-type k-selects (listof k-selected acyclic))
;; While a dependent procedure's parameters are given (`k-instantiate-params`):
;; what each `(select $k n)` is, `(k n)` and the type; none otherwise.
(define-type k-param-given (productof (1 int) (2 symbol) (3 int)))
(define-type k-params-given (listof k-param-given acyclic))
;; And a dependent procedure's, `(select (with $k m …) n)`: `(k n)`, the path
;; of the `k`th parameter's members, and the type (`ty-param`).
(define-type k-path-given (productof (1 int) (2 symbol) (3 k-names) (4 int)))
(define-type k-paths-given (listof k-path-given acyclic))

;;; ------------------------------------------------------------ signatures

;; What clients use of `check-env.fx`'s module (`TODO.md` §68): the
;; evaluator's.
;; The types it names, from the files that define them.
(define-type k-eff (select check-types-types k-eff))
;; The types it names, from the files that define them.
(import check-types-types (type k-region kx))
(define-type check-env-sig
  (moduleof
   (val k-fx-module? (subr pure (symbol) bool))
   (val k-toplevel-module? (subr pure (symbol) bool))
   (val k-named-module? (subr pure (symbol) bool))
   (val k-toplevel-index (subr (maxeff (read @globals) (read @t) spin) (symbol) int))
   (val k-toplevel-type (subr (maxeff (read @globals) (read @t) spin) (symbol int) int))
   (val k-toplevel-broken
        (subr (maxeff (read @globals) (read @t) spin) (symbol int) (listof string acyclic)))
   (val k-toplevel-global? (subr (maxeff (read @globals) (read @t) spin) (symbol int) bool))
   (val k-form-dscope (ref k-scope @t))
   (val k-toplevel-reading (ref bool @t))
   (val k-toplevel-qualified (subr (maxeff (read @globals) (read @t) spin) (symbol) symbol))
   (val k-toplevel-enter (subr (maxeff (alloc @t) (read @t) (write @t)) () (tupleof k-scope bool)))
   (val k-toplevel-leave (subr (maxeff (read @t) (write @t)) ((tupleof k-scope bool)) unit))
   (val k-lookup-module (subr (maxeff (read @globals) (read @t) spin) (symbol) int))
   (val k-reshapes (ref k-reshape-list @t))
   (val k-reshape-bases (ref k-reshape-base-list @t))
   (val k-dead-arms (ref k-dead-frames @t))
   (val k-with-vals (ref k-with-list @t))
   (val k-last-latent (ref k-eff @t))
   (val k-broken (ref (listof k-break acyclic) @t))
   (val k-name-depth (subr (maxeff (read @globals) (read @t) spin) (symbol) int))
   (val k-std-dscope (ref k-scope @t))
   (val k-shared-name? (subr (maxeff (read @globals) spin) (symbol) bool))
   (val k-lookup-raw (subr (maxeff (read @globals) (read @t) spin) (symbol) int))
   (val k-shared-abs-named
        (subr (maxeff (read @globals) (read @t) (alloc @t) (write @t) spin) (symbol) int))
   (val k-bound-since? (subr (maxeff (read @globals) (read @t) spin) (symbol int) bool))
   (val k-mark (subr (maxeff (read @globals) spin (read @t)) () int))
   (val k-rebind
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin) (symbol int) unit))
   (val k-unbind-to
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin) (int) unit))
   (val k-note-known
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
              (symbol int)
              unit))
   (val k-bind-global
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
              (symbol int)
              unit))
   (val k-dscope (ref k-scope @t))
   (val k-opened-stack (ref k-names @t))
   (val k-push-desc
        (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t)) (symbol k-ds) unit))
   (val k-extracts (ref k-facts @t))
   (val k-effect-notes (ref k-facts @t))
   (val k-forget-withs (subr (maxeff (alloc @t) (read @globals) spin (write @t)) () unit))
   (val k-lookup (subr (maxeff (read @globals) (read @t) spin) (symbol) int))
   (val k-lookup-used
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin) (symbol) int))
   (val k-abs-shown
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
              (k-parts k-parts)
              k-parts))
   (val k-bind
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
              (symbol int)
              unit))
   (val k-int int)
   (val k-bool int)
   (val k-unit int)
   (val k-hide-mark (ref int @t))
   (val k-in-built-in (ref int @t))
   (val check-built-in! (subr (maxeff (read @globals) spin (read @t) (write @t)) (bool) unit))
   (val k-syscalls (ref bool @t))
   (val check-syscalls! (subr (maxeff (read @globals) spin (write @t)) (bool) unit))
   (val k-syscall-expanding (ref int @t))
   (val k-unbound (subr (maxeff (alloc @t) (read @globals) (read @t) spin) (symbol) string))
   (val k-operator (ref k-op-mark @t))
   (val k-second-class? (subr pure (symbol) bool))
   (val k-operator? (subr (maxeff (read @globals) spin (read @t)) (symbol int int int int) bool))
   (val k-no-operator k-op-mark)
   (val k-named-only (subr pure (symbol) string))
   (val k-fx-name (subr pure (kx) symbol))
   (val k-operator-mark (subr spin (kx) k-op-mark))
   (val k-fresh-region
        (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t)) (string) k-region))
   (val k-fresh-begin! (subr (maxeff (read @globals) (write @t)) (string) unit))
   (val k-include-free (subr (maxeff (read @t) (read @globals) spin) (symbol k-names) k-names))
   (val k-note-with
        (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t)) (k-with-noted) unit))
   (val k-written-globals (ref k-parts @t))
   (val k-env
        (ref (bloblet (fields (subr pure (symbol) int)
                              (subr pure (symbol symbol) bool)
                              (arrayof (listof (pairof symbol k-stack @t) acyclic) @t)
                              int)
                      @t)
             @t))
   (val k-note-fixed
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin) (symbol) unit))
   (val k-hazard-mods (ref k-hazard-list @t))
   (val k-with-names (subr (maxeff (read @globals) spin (read @t)) (int int int int) k-names))
   (val k-at-is? (subr pure (k-at int int int int) bool))
   (val k-summary (subr (maxeff (read @globals) spin) (k-eff) int))
   (val k-param-map (ref k-paths-given @t))
   (val k-param-in
        (subr (maxeff (read @globals) spin (read @t)) (k-params-given int symbol int) int))
   (val k-known? (subr (maxeff (read @globals) (read @t) spin) (symbol) bool))
   (val k-globals-effects (ref bool @t))
   (val k-checking-staged (ref bool @t))
   (val k-global? (subr (maxeff (read @globals) (read @t) spin) (symbol) bool))
   (val k-global-binding-type (subr (maxeff (read @globals) (read @t) spin) (symbol) int))
   (val k-relied (ref (listof symbol acyclic) @t))
   (val k-relied? (subr (maxeff (read @globals) (read @t) spin) (symbol) bool))
   (val k-note-relied!
        (subr (maxeff (read @globals) (read @t) (write @t) (alloc @t) spin) (symbol) unit))
   (val k-fixed? (subr (maxeff (read @globals) (read @t) spin) (symbol) bool))
   (val k-module-vars (ref k-ids @t))
   (val k-bound-depth (subr (maxeff (read @globals) (read @t) spin) (symbol) int))
   (val k-module-anchors (ref k-anchors @t))
   (val k-module-paths (ref k-anchor-paths @t))
   (val k-select-map (ref k-selects @t))
   (val k-string int)
   (val k-char int)
   (val k-f64 int)
   (val k-symbol int)
   (val k-base (ref (listof (pairof symbol int @t) acyclic) @t))
   (val k-basic
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin) (string) unit))
   (val k-trail (ref k-names @t))
   (val k-depth (ref int @t))
   (val k-depths
        (ref (bloblet (fields (subr pure (symbol) int)
                              (subr pure (symbol symbol) bool)
                              (arrayof (listof (pairof symbol k-stack @t) acyclic) @t)
                              int)
                      @t)
             @t))
   (val k-known k-flags)
   (val k-global k-flags)
   (val k-lookup-desc
        (subr (maxeff (alloc @t) (read @globals) spin (read @t)) (symbol) (listof k-ds acyclic)))
   (val k-fresh (ref int @t))
   (val k-expanding (ref int @t))
   (val k-hazard-names-in (subr (maxeff (read @globals) spin) (k-hazard-list symbol) k-names))
   (val k-void int)
   (val k-find (subr (maxeff (read @globals) spin (read @t)) (k-bindings symbol) int))
   (val k-ids-but-last (subr (maxeff (alloc @t) (read @globals) spin) (k-ids) k-ids))
   (val k-ids-last (subr (maxeff (read @globals) spin) (k-ids) int))
   (val k-select-of (subr (maxeff (read @globals) spin (read @t)) (symbol symbol int) int))
   (val k-param-sel-of
        (subr (maxeff (read @globals) spin (read @t)) (int symbol k-names int) int))
   (val k-path-in
        (subr (maxeff (read @globals) spin (read @t)) (k-paths-given int symbol k-names int) int))
   (val k-member-map (ref k-params-given @t))
   (val k-member-sel-of (subr (maxeff (read @globals) spin (read @t)) (int symbol int) int))
   (val k-globals-region? (subr pure (k-region) bool))
   (val k-with-depth (ref int @t))
   (val k-with-mark (subr kstate (symbol k-record) int))
   (val k-with-unmark (subr kstate (symbol int) unit))
   (val k-no-record k-record)
   (val k-frame-past (subr kstate (int) (ref k-names @t)))
   (val k-withs-reading (subr kstate (symbol) (productof (1 k-names) (2 k-names))))
   (val k-note-opened! (subr kstate (k-held) unit))
   (val k-opened-at (subr (maxeff (read @globals) spin (read @t)) (int int int int) k-helds))
   (val k-note-held! (subr kstate (k-held) unit))
   (val k-held-at (subr (maxeff (read @globals) spin (read @t)) (int int int int) k-helds))
   (val k-any-held? (subr kstate () bool))
   (val k-include-frame! (subr kstate (k-record) unit))
   (val k-include-frame-end! (subr kstate () unit))
   (val k-include-record (subr kstate () (productof (1 int) (2 k-record))))
   (val k-shape-held (subr checks (int int symbol int k-record k-names k-names) unit))
   (val k-note-sealed! (subr kstate (int (listof syn acyclic) int int) unit))
   (val k-forget-records (subr kstate () unit))
   (val k-sealed-members
        (subr (maxeff (read @globals) spin (read @t))
              (int)
              (listof (tupleof int (listof syn acyclic) int int) acyclic)))
   (val k-sealed-done! (subr kstate (int) unit))
   (val k-modnames-where string)
   (val k-type-by-withs
        (subr checks (symbol int (productof (1 k-names) (2 k-names)) (subr checks () int)) int))
   (val k-with-applied (subr checks (k-names symbol (subr checks () k-descs) int) int))
   (val k-withs-over (subr (maxeff (alloc @t) (read @globals) spin (read @t)) (symbol) k-names))
   (val k-with-fallbacks (ref k-fallbacks @t))
   (val k-with-selected
        (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
              (k-names symbol int)
              int))
   (val k-with-fallback (subr (maxeff (read @globals) spin (read @t)) (int) int))
   (val k-with-apps (ref k-fallbacks @t))
   (val k-with-app-of (subr (maxeff (read @globals) spin (read @t)) (int) int))))
