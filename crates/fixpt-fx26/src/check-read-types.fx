;;; The types of `check-read.fx`, its `check-read-module`: a module file of no
;;; state, which it loads, and so may its clients (`TODO.md` §68); its
;;; items in the order they were there.

;; The types these use, from the files that define them.
(hide (define parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p))))
(define-type syn (select parser-types syn))
(define-type k-syns (listof syn acyclic))
;; `(=> (k1 … kn) k)` as written: its parameters' kinds and its result's, in
;; a list of one; none if `s` is not of that shape, or takes nothing.
(define-type k-arrow-syns (listof (pairof k-syns syn @t) acyclic))
;; The parameters' names and kinds of a type form that is also a description
;; function written alone, `listof`; none for any other name.
;; A type family's parameters: each one's name and kind.
(define-type k-params (listof (productof (1 symbol) (2 int)) acyclic))
;;; ------------------------------------------------------------ effects selected

;; Each `(select m e)` read as an effect: a variable of kind effect, one for
;; each, which `k-resolve-selects` replaces by module `m`'s effect `e`
;; (`check-modules.fx`), as the Rust checker's `effect_selects`.
(define-type k-effect-sels (listof (productof (1 symbol) (2 symbol) (3 int)) acyclic))
;; `with`'s effect variables, whether each falls back, and to what
;; (`k-with-effect-falls`).
(define-type k-effect-falls (listof (productof (1 int) (2 bool) (3 k-eff)) acyclic))

;;; ------------------------------------------------------------ signatures

;; What its clients use of it (`check-program.fx`).
;; The types it names, from the files that define them.
(hide (define check-types-types (load-module "fx26:check-types-types.fx")))
(define-type k-items (select check-types-types k-items))
;; The types it names, from the files that define them.
(import check-types-types (type k-binders k-eff))
;; The types it names, from the files that define them.
(import check-types-types (type k-ids k-region))
;; The types it names, from the files that define them.
(import check-types-types (type k-atom k-regions k-parts k-ty))
(define-type check-read-sig
  (moduleof (val k-show-type-only string)
            (val k-show-ending
                 (subr (maxeff (alloc @t) (goto @z) (read @globals) spin (read @s) (read @t)
                               (write @t))
                       (k-syns int)
                       (listof string acyclic)))
            (val k-sfail
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals) spin
                               (read @s)
                               (read @t)
                               (write @t))
                       (string syn)
                       void))
            (val k-keys-of-own
                 (subr (maxeff (alloc @t) (goto @z) (read @globals) spin (read @s) (read @t)
                               (write @t))
                       (string k-parts symbol syn)
                       unit))
            (val k-items
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals) spin
                               (read @s)
                               (read @t)
                               (write @t))
                       (syn string)
                       k-syns))
            (val k-name-of
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals) spin
                               (read @s)
                               (read @t)
                               (write @t))
                       (syn string)
                       symbol))
            (val k-effect-selects (ref k-effect-sels @t))
            (val k-with-effect-falls (ref k-effect-falls @t))
            (val k-one (subr (alloc @t) (k-atom) k-eff))
            (val k-with-effect-fall
                 (subr (maxeff (read @globals) spin (read @t)) (int) k-effect-falls))
            (val k-union
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin)
                       (k-eff k-eff)
                       k-eff))
            (val k-subst-keep (ref int @t))
            (val k-keep-at
                 (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
                       (int)
                       int))
            (val k-keep-set!
                 (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
                       (int int)
                       unit))
            (val k-binders-each
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (k-syns)
                       k-binders))
            (val k-settle-withins
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       ((subr (maxeff (alloc @t) (goto @z) (read @globals) (read @s) (read @t)
                                      (write @t) spin)
                              (syn)
                              k-eff))
                       unit))
            (val k-parse-binders
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (syn)
                       k-binders))
            (val k-effect-desc
                 (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) spin)
                       (k-eff)
                       int))
            (val k-parse-kind
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (syn)
                       int))
            (val k-head (subr (maxeff (read @globals) spin (read @s)) (k-syns) string))
            (val k-symbol-head (subr (maxeff (read @globals) spin (read @s)) (k-syns) string))
            (val k-at-name? (subr pure (string) bool))
            (val k-items-or-nil
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals) spin
                               (read @s)
                               (read @t)
                               (write @t))
                       (syn string)
                       k-syns))
            (val k-any-typed-kind? (subr (maxeff (read @globals) spin) (k-ids) bool))
            (val k-arrow-syntax
                 (subr (maxeff (alloc @t) (read @globals) (read @s) (read @t) spin)
                       (syn)
                       k-arrow-syns))
            (val k-not-applied
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin)
                       (string int)
                       string))
            (val k-ctor-params (subr (maxeff (read @globals) spin)
                                     (string) (listof k-params acyclic)))
            (val k-region-constant
                 (subr (maxeff (alloc @t) (read @globals) spin (read @t) (write @t))
                       (symbol)
                       k-region))
            (val k-frozen-into (subr (maxeff (read @globals) spin) (k-region bool) k-region))
            (val k-parse-region
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (syn)
                       k-region))
            (val k-at-region
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (k-syns)
                       k-region))
            (val k-less-at (subr (maxeff (alloc @t) (read @globals) spin) (k-syns) k-syns))
            (val k-at-made
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (k-syns (subr (maxeff (alloc @t)
                                     (goto @z)
                                     (read @globals)
                                     (read @s)
                                     (read @t)
                                     (write @t)
                                     spin) (k-syns) k-parts) bool)
                       k-ty))
            (val k-parse-place
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (syn)
                       k-region))
            (val k-qualified?
                 (subr (maxeff (alloc @t) (read @globals) (read @s) (read @t) spin) (syn) bool))
            (val k-unqualified (subr (maxeff (read @globals) (read @s) spin) (syn) syn))
            (val k-effect-named
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (syn)
                       k-eff))
            (val k-atom-head? (subr pure (string) bool))
            (val k-effect-selected
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (symbol syn k-syns)
                       (listof k-eff acyclic)))
            (val k-globals-region
                 (subr (maxeff (alloc @t)
                               (goto @z)
                               (read @globals)
                               (read @s)
                               (read @t)
                               (write @t)
                               spin)
                       (syn)
                       (listof k-regions acyclic)))
            (val k-atoms-on
                 (subr (maxeff (alloc @t) (read @globals) (read @t) spin)
                       (bool k-regions)
                       k-eff))
            (val k-atom-of (subr (maxeff (read @globals) spin) (string k-region) k-atom))))
