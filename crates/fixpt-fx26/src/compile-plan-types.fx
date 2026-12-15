;;; The types of `compile-plan.fx`, its `compile-plan-module`: a module file of no
;;; state, which it loads, and so may its clients (`TODO.md` §68); its
;;; items in the order they were there.

;; The types these use, from the files that define them.
(hide (define compile-exps-types (load-module "fx26:compile-exps-types.fx")))
(define-type c-inline (select compile-exps-types c-inline))
(hide (define compile-types (load-module "fx26:compile-types.fx")))
(import compile-types (type k-at c-params syms))
(hide (define parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p))))
(define-type exp (select parser-types exp))
(define-type mod-items (select parser-types mod-items))
(hide (define table-types (load-module "fx26:table-types.fx")))
(define-type table (select table-types table))
;; A global procedure whose parameter (6) is only called, with (7)
;; arguments, or passed as itself to a call of the procedure: a call with a
;; lambda there may run a copy of the procedure made for that lambda, the
;; lambda's body inlined where the parameter is called (`regcode.fx`'s
;; `r-specialize`). Its name, word, parameters, body and globals, as for
;; `c-inline`.
(define-type c-special
  (productof (1 symbol) (2 tword) (3 c-params) (4 exp) (5 int) (6 int) (7 int)))
(define-type c-specializables (listof c-special acyclic))
;; A call of a global, as planned (step 3): the small procedure it may be
;; inlined as, and the procedure it may be specialized as with the lambda
;; argument, each in a list of none or one; by where the call is.
(define-type c-spec-call (productof (1 c-special) (2 exp)))
(define-type c-spec-calls (listof c-spec-call @k))
(define-type c-called (productof (1 (listof c-inline acyclic)) (2 c-spec-calls)))
;; The plan's contexts (3b): the form's own, 0; and each body its calls
;; inline, numbered, planned as register code compiles it there. Each one's
;; calls, by where they are; and the bodies they inline, by name and arity:
;; what an inlined body decides depending on the callee and the path to it,
;; not on the call.
(define-type c-calls-at (table k-at c-called @k))
(define-type c-inlined-at (listof (productof (1 symbol) (2 int) (3 int)) @k))
;; The copies made, by the procedure's name and the lambda's body: each one's
;; context.
(define-type c-copied-at (listof (productof (1 symbol) (2 k-at) (3 int)) @k))
;; The form's copies, last first, each with what it is made for (step 4):
;; the procedure, the lambda, the procedure's global, the names the
;; lambda's closure captures, the globals it sees, and the copy's context.
(define-type c-copy-at (productof (1 c-special) (2 exp) (3 wglobal) (4 syms) (5 int) (6 int)))

;;; ------------------------------------------------------------ signatures

;; What its clients use of it (`compile-programs.fx`).
;; The types it names, from the files that define them.
(define-type c-inlinables (select compile-exps-types c-inlinables))
(define-type c-module-list (select compile-exps-types c-module-list))
;; The types it names, from the files that define them.
(define-type exps (select compile-types exps))
;; The types it names, from the files that define them.
(define-type c-spec-copies (select compile-types c-spec-copies))
(define-type compile-plan-sig
  (moduleof (val c-inline-limit int)
            (val c-inlines (ref c-inlinables @k))
            (val c-inlines-of
                 (subr (maxeff (read @globals) spin (read @k)) (symbol) c-inlinables))
            (val c-note-inline!
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (c-inline)
                       unit))
            (val c-forget-inline!
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (symbol)
                       unit))
            (val c-unrolls
                 (ref (bloblet (fields (subr pure (symbol) int)
                                       (subr pure (symbol symbol) bool)
                                       (arrayof (listof (pairof symbol c-inlinables @k)
                                                        acyclic)
                                                @k)
                                       int)
                               @k)
                      @k))
            (val c-specials (ref c-specializables @k))
            (val c-drop-special
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k))
                       (c-specializables symbol)
                       c-specializables))
            (val c-inline-room (subr (maxeff (read @globals) (read @k) spin) (exp int) int))
            (val c-plan-top
                 (subr (maxeff (alloc @k)
                               (goto @y)
                               (read @globals)
                               (read @k)
                               (read @t)
                               (write @k)
                               spin)
                       (exp)
                       unit))
            (val c-unrolls-of
                 (subr (maxeff (read @globals) spin (read @k)) (symbol) c-inlinables))
            (val c-special-limit int)
            (val c-nth (subr (maxeff (read @globals) spin) (exps int) exp))
            (val c-plan-copy-order (ref (listof c-copy-at @k) @k))
            (val c-make-copies
                 (subr (maxeff (alloc @k)
                               (goto @y)
                               (read @globals)
                               (read @k)
                               (read @t)
                               (write @k)
                               spin)
                       ((listof c-copy-at @k))
                       unit))
            (val c-room (subr (maxeff (read @globals) (read @k) spin) (exp int bool) int))
            (val c-inlining (ref syms @k))
            (val c-plan-child
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (int symbol int)
                       int))
            (val c-spec-copy-find
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (c-spec-copies tword syms int)
                       c-spec-copies))
            (val c-sees? (subr pure (int int) bool))
            (val c-planned-call
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k))
                       (int int int int)
                       (listof c-called @k)))
            (val c-member-call
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k))
                       (int int int int symbol syms)
                       (listof c-inline acyclic)))
            (val c-member-guard
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k))
                       (int int int int)
                       (listof wglobal @k)))
            (val c-modules (ref c-module-list @k))
            (val c-members-of
                 (subr (maxeff (read @globals) spin) (c-module-list symbol) c-inlinables))
            (val c-module-inlinables
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (mod-items)
                       c-inlinables))))
