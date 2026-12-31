;;; The types of `compile.fx`, its `compile-module`: a module file of no
;;; state, which it loads, and so may its clients (`TODO.md` §68); its
;;; items in the order they were there.

;; The types these use, from the files that define them.
(hide (define parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p))))
(import parser-types (type exp k-datum k-datums mod-items names syn syns-a numbering))
(hide (define check-env-types (load-module "fx26:check-env-types.fx")))
(import check-env-types (type k-with-list k-with-noted k-reshaped k-pick k-picks k-reshape-list))
(hide (define table-types (load-module "fx26:table-types.fx")))
(define-type table (select table-types table))
;; What looking at the trees and the compiler's state may do: build lists
;; on @k (and, walking the trees, spin); and adding to code.
(define-effect c-builds (maxeff (read @globals) spin (read @k) (alloc @k)))
(define-effect c-walks (maxeff c-builds spin))
(define-effect c-emits (maxeff (read @globals) spin (read @k) (write @k) (alloc @k)))
;; What compiling may do: read the trees, build code on @k, and give up.
(define-effect compiles (maxeff c-emits (read @t) (goto @y)))
;; The parser's lists: a lambda's parameters, a `let`'s bindings (and a
;; product's fields, and a `tagcase`'s else), a `letrec`'s, a `tagcase`'s
;; arms, and expressions.
(define-type c-params (listof (productof (1 symbol) (2 syns-a)) acyclic))
(define-type c-binds (listof (productof (1 symbol) (2 exp)) acyclic))
(define-type c-recs (listof (productof (1 symbol) (2 syn) (3 exp)) acyclic))
(define-type c-cases (listof (productof (1 symbol) (2 bool) (3 names) (4 exp)) acyclic))
(define-type exps (listof exp acyclic))
;; What is noted of each expression, by its identity (`k-at`): by where it
;; starts, so that a lookup makes nothing, then the rest of it.
(define-type k-at (select check-env-types k-at))
(define-type c-noted (productof (1 k-at) (2 int)))
(define-type c-by-at (table int (listof c-noted acyclic) @k))
;; And each call's callee's convention (`n-call`), likewise.
(define-type k-conv (select check-env-types k-conv))
(define-type c-conv-noted (productof (1 k-at) (2 k-conv)))
(define-type c-convs-at (table int (listof c-conv-noted acyclic) @k))
;; And what each operation takes (`k-datum`), likewise.
(define-type c-datum-noted (productof (1 k-at) (2 k-datum)))
(define-type c-datums-at (table int (listof c-datum-noted acyclic) @k))
;; And each `stage`'s code, with what it is checked against (`n-staged`):
;; `fresh` or "", the names of the variables whose evidence it is given, and
;; the type it is checked as, as a rep, or `#f` (`k-staged-rep`).
(define-type c-staged (productof (1 k-at) (2 string) (3 string) (4 wcell)))
(define-type c-staged-list (listof c-staged acyclic))
;; And each value materialized, with its datum (`n-shown`, `TODO.md` §360).
(define-type c-keys-list (listof (productof (1 k-at) (2 datum)) acyclic))
;; A `letrec`-bound procedure lambda-lifted, as Twobit's pass 2 lifts
;; (`pass2p2.sch`): its closure, over nothing, made while compiling; the
;; names it would have captured, each passed as an argument before its own.
(define-type c-lift (productof (1 wcell) (2 (listof symbol acyclic))))
;; Whether a `letrec` is lifted: its members' indices in `c-lifts`, in a
;; list of one; none if not.
(define-type c-lifting (listof (listof int @k) @k))
;; The `with`s the checker saw, by expression, likewise: a program's
;; `with`s are many (a file's re-exports), and each is asked for once
;; (`TODO.md` §43).
(define-type c-with-table (table int k-with-list @k))
(define-type c-reshape-table (table int k-reshape-list @k))
(define-type c-with-names (listof syms @k))
;;; ----------------------------------------------------------------- code

(define-datatype item
  (i-cell wcell)
  (i-label int)
  (i-branch int)
  (i-zbranch int))
(define-type items (listof item @k))
;; The code for one word so far, newest first.
(define-type code (ref items @k))
(define-datatype cresult (c-ok tword) (c-err string))
;; Where each label is, in cells, by label.
(define-type c-places (arrayof int @k))
;;; ------------------------------------------------------------ variables

(define-datatype loc
  (at-slot int)
  (at-free int)
  (at-global wglobal)
  ;; A `letrec` sibling not made yet, to be in this slot: a closure that
  ;; captures it holds a placeholder, patched once every sibling is made.
  (at-pending int)
  ;; A `letrec`-bound procedure, in its own body, where it is only called
  ;; in tail position: each call is a jump back to its start. (The int is
  ;; unused.)
  (at-loop int)
  ;; A `letrec`-bound procedure lambda-lifted (`c-lift`), by its index in
  ;; `c-lifts`: only called, by a closure over nothing made once, with the
  ;; names it would have captured passed first.
  (at-lifted int))
(define-type cenv (listof (pairof symbol loc @k) @k))
;; Where a name was found, in a list of one; none if it was not.
(define-type c-found (listof loc @k))
;; What register code knows of the procedure being compiled, when it is one
;; that knows itself: its name, where the name is, and its arity.
(define-type c-this (productof (1 symbol) (2 loc) (3 int) (4 int)))
;; The global environment as compiling has reached it: by name, a table of
;; each name's globals, newest first, each with its place in the order they
;; were made (`c-genv-count` so far). A body compiled where it was written
;; sees only the globals made before (an inlined body, a copy specialized at
;; a lambda): `c-genv`, the count of them; -1 when every global is seen.
(define-type c-globals-made (listof (pairof int loc @k) acyclic))
;;; ------------------------------------------------------------- free names
;;; The names a lambda's body uses that it does not bind: what its closure
;;; must carry, once globals and standard names are set aside.

(define-type syms (listof symbol acyclic))
;; Each `letrec` in tail position asked about: which bindings are join points
;; (`regcode.fx`'s `r-join-flags`), by where its body starts: where the body
;; ends, the names bound, and the answer. Asked of the same `letrec` many
;; times over (each time what encloses it is asked whether it calls), and
;; the answer is the same each time.
(define-type c-join-answer (productof (1 syms) (2 (listof bool acyclic))))
;; Each standard operation's word as a value, made once (step 4): the
;; stack code's, which register code uses too.
(define-type c-standard-word (productof (1 string) (2 tword)))
;; The specialized copies made (`c-make-copy`), by the lambda's span
;; (`c-span-key`): each the procedure's word, what the lambda captures, the
;; globals it sees, and the copy's word and what that captures.
(define-type c-spec-copy (productof (1 tword) (2 syms) (3 int) (4 tword) (5 syms)))
(define-type c-spec-copies (listof c-spec-copy @k))
;; `letrec`: every binding is a lambda (the checker says so). Each closure
;; is made in its slot, with a placeholder for a sibling not made yet; then
;; each placeholder is patched with its sibling. Nothing runs in between, so
;; no one sees the knot tied. A name used only in calls of itself that are
;; loops is not captured at all.
(define-type patches (listof (pairof int int @k) @k))

;;; ------------------------------------------------------------ signatures

;; What its clients use of it (`compile-programs.fx`).
;; The types it names, from the files that define them.
(define-type k-facts (select check-env-types k-facts))
;; The types it names, from the files that define them.
(hide (define check-types-types (load-module "fx26:check-types-types.fx")))
(define-type k-ids (select check-types-types k-ids))
;; A module's included names, their positions, and the `with`s that bind
;; them (`c-included-names`).
(define-type c-included (productof (1 syms) (2 k-ids) (3 exps)))
(define-type compile-sig
  (moduleof (val c-frozen-define-at
                 (subr (maxeff (read @globals) spin (read @k)) (int int int int) bool))
            (val c-tag
                 (prompt-tag cresult
                             cresult
                             (maxeff (alloc @k)
                                     (read @globals)
                                     (read @k)
                                     (read @t)
                                     (write @k)
                                     spin)
                             @y))
            (val c-op
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (code int)
                       unit))
            (val c-op1
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (code int wcell)
                       unit))
            (val c-lit
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (code wcell)
                       unit))
            (val c-assemble
                 (subr (maxeff (alloc @k) (read @globals) (read @k) (write @k) spin)
                       (code symbol)
                       tword))
            (val c-this-params (ref int @k))
            (val c-genv-index
                 (ref (bloblet (fields (subr pure (symbol) int)
                                       (subr pure (symbol symbol) bool)
                                       (arrayof (listof (pairof symbol c-globals-made @k)
                                                        acyclic)
                                                @k)
                                       int)
                               @k)
                      @k))
            (val c-genv-count (ref int @k))
            (val c-genv (ref int @k))
            (val c-global-find
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (symbol int) c-found))
            (val c-genv-push!
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (symbol int wglobal)
                       unit))
            (val c-find-env (ref cenv @k))
            (val c-find-index (ref (table symbol c-found @k) @k))
            (val c-find-in
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (cenv symbol)
                       c-found))
            (val c-index-into
                 (subr (maxeff (alloc @k) (read @globals) (read @k) (write @k) spin)
                       ((table symbol c-found @k) cenv)
                       unit))
            (val c-index-locals!
                 (subr (maxeff (alloc @k) (read @globals) (read @k) (write @k) spin) (cenv) unit))
            (val c-where
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (cenv symbol)
                       c-found))
            (val c-toplevel-global
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin) (symbol) c-found))
            (val c-set-facts!
                 (subr (maxeff (alloc @k) (goto @y) (read @globals) spin (read @k) (read @t)
                               (write @k))
                       (k-facts numbering)
                       unit))
            (val c-lambda-of
                 (subr (maxeff (alloc @k) (read @globals) spin) (exp) (listof exp @k)))
            (val c-mentions?
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin) (exp symbol) bool))
            (val c-plain-table (ref c-by-at @k))
            (val c-plain-fx-at
                 (subr (maxeff (read @globals) spin (read @k)) (int int int int) bool))
            (val c-call-conv
                 (subr (maxeff (read @globals) spin (read @k)) (exp) k-conv))
            (val c-call-conv-at
                 (subr (maxeff (read @globals) spin (read @k)) (int int int int) k-conv))
            (val c-datum-at
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (int int int int)
                       k-datums))
            (val c-datum-of
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (k-datums int int int int)
                       k-datums))
            (val c-genv-now
                 (subr (maxeff (read (globals c-genv c-genv-count)) (read @k)) () int))
            (val c-count-exps (subr (maxeff (read @globals) spin) (exps) int))
            (val c-count-params (subr (maxeff (read @globals) spin) (c-params) int))
            (val c-registers (ref bool @k))
            (val c-summary-at (subr (maxeff (read @globals) spin (read @k)) (int int int int) int))
            (val c-conversion-at (subr (maxeff (read @globals) spin (read @k)) (exp) int))
            (val c-staged-at (subr (maxeff (read @globals) spin (read @k)) (exp) c-staged-list))
            (val c-quoted
                 (subr (maxeff (read @globals) spin (read @k)) (syn int int int int) wcell))
            (val c-keyed
                 (subr (maxeff (read @globals) spin (read @k)) (datum int int int int) datum))
            (val c-apply-shares-at (subr (maxeff (read @globals) spin (read @k))
                                         (int int int int) bool))
            (val c-equal-at (subr (maxeff (read @globals) spin (read @k)) (int int int int) int))
            (val c-shown-at
                 (subr (maxeff (read @globals) spin (read @k)) (int int int int) c-keys-list))
            (val c-with-at
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k))
                       (int int int int) c-with-names))
            (val c-included? (subr (maxeff (read @globals) spin (read @k)) (int int int int) bool))
            (val c-note-included!
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (mod-items)
                       c-included))
            (val c-with-places-at
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k))
                       (int int int int)
                       (listof k-ids @k)))
            (val c-reshape-at
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k))
                       (exp)
                       (listof k-picks @k)))
            (val c-applied-let
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (exp exps)
                       (listof (productof (1 c-binds) (2 exp)) @k)))
            (val c-length (subr (maxeff (read @globals) (read @k) spin) (syms) int))
            (val c-loops-only
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (exp symbol int bool)
                       bool))
            (val c-lifts
                 (ref (bloblet (fields (subr pure (int) int)
                                       (subr pure (int int) bool)
                                       (arrayof (listof (pairof int c-lift @k) acyclic) @k)
                                       int)
                               @k)
                      @k))
            (val c-spec-made (ref (table k-at c-spec-copies @k) @k))
            (val c-member? (subr (maxeff (read @globals) spin (read @k)) (syms symbol) bool))
            (val c-changed? (subr (maxeff (read @globals) spin (read @k)) (exp) bool))
            (val c-loop? (subr pure (loc) bool))
            (val c-find
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (cenv symbol)
                       c-found))
            (val c-join-memo (ref (table k-at c-join-answer @k) @k))
            (val c-free
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (exp syms syms)
                       syms))
            (val c-join-ok?
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (c-recs exp int)
                       bool))
            (val std-eq-name? (subr pure (string) bool))
            (val c-lifted (ref (table k-at c-lifting @k) @k))
            (val c-this-loc? (subr (maxeff (read @globals) spin) (loc loc) bool))
            (val c-int-hash (subr pure (int) int))
            (val c-int=? (subr pure (int int) bool))
            (val c-span-key (subr pure (int int int int) k-at))
            (val c-at-hash (subr pure (k-at) int))
            (val c-at=? (subr pure (k-at k-at) bool))
            (val c-at-is? (subr pure (k-at int int int int) bool))
            (val c-lift-count (ref int @k))
            (val c-place-name (subr (maxeff (read @globals) spin) (int) string))
            (val c-extend (subr (alloc @k) (symbol loc cenv) cenv))
            (val c-global? (subr pure (loc) bool))
            (val c-bind-params
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (c-params syms) syms))
            (val c-bound-exps
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin) (c-binds) exps))
            (val c-letrec-slots
                 (subr (maxeff (alloc @k) (read @globals) spin) (c-recs cenv int) cenv))
            (val c-letrec-own
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (c-recs cenv int int int exp int)
                       cenv))
            (val c-lifting-added (ref int @k))
            (val c-fail
                 (subr (maxeff (alloc @k)
                               (goto @y)
                               (read @globals) spin
                               (read @k)
                               (read @t)
                               (write @k))
                       (string)
                       void))
            (val c-fresh (subr (maxeff (read @globals) spin (read @k) (write @k)) () int))
            (val c-emit (subr (maxeff (alloc @k) (read @k) (write @k)) (code item) unit))
            (val c-int
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (code int)
                       unit))
            (val c-field
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (code int)
                       unit))
            (val c-prim
                 (subr (maxeff (alloc @k)
                               (goto @y)
                               (read @globals) spin
                               (read @k)
                               (read @t)
                               (write @k))
                       (code string int)
                       unit))
            (val c-native-program (ref bool @k))
            (val compile-conv-native! (subr (maxeff (read @globals) spin (write @k)) (bool) unit))
            (val c-closure-routine (subr (maxeff (read @globals) spin (read @k)) () int))
            (val c-region-closure-prim (subr (maxeff (read @globals) spin (read @k)) () string))
            (val c-capture-routine (subr (maxeff (read @globals) spin (read @k)) (bool) int))
            (val c-one-shot-routine (subr (maxeff (read @globals) spin (read @k)) () int))
            (val c-adapted
                 (subr (maxeff (alloc @k) (goto @y) (read @globals) spin (read @k) (read @t)
                               (write @k))
                       (code)
                       unit))
            (val c-unit-after
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k)) (code) unit))
            (val c-fits
                 (subr (maxeff (alloc @k)
                               (goto @y)
                               (read @globals) spin
                               (read @k)
                               (read @t)
                               (write @k))
                       (code int)
                       unit))
            (val c-this-start (ref int @k))
            (val c-this-added (ref int @k))
            (val c-load
                 (subr (maxeff (alloc @k)
                               (goto @y)
                               (read @globals) spin
                               (read @k)
                               (read @t)
                               (write @k))
                       (code loc)
                       unit))
            (val c-done
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (code bool)
                       unit))
            (val c-unbind
                 (subr (maxeff (alloc @k) (read @globals) (read @k) (write @k) spin)
                       (code int int bool)
                       unit))
            (val c-count-let (subr (maxeff (read @globals) spin) (c-binds) int))
            (val c-letrec-patch
                 (subr (maxeff (alloc @k)
                               (goto @y)
                               (read @globals)
                               (read @k)
                               (read @t)
                               (write @k)
                               spin)
                       ((listof patches @k) int int code)
                       unit))
            (val c-count-letrec (subr (maxeff (read @globals) spin) (c-recs) int))
            (val c-field-set
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k) (write @k))
                       (code int)
                       unit))
            (val c-this-name (ref symbol @k))
            (val c-this-loc (ref loc @k))
            (val c-has-param?
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (c-params symbol) bool))
            (val c-lifted? (subr pure (loc) bool))
            (val c-standard-words (ref (listof c-standard-word @k) @k))
            (val c-adjoin
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (syms symbol) syms))
            (val c-bind-letrec
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (c-recs syms) syms))
            (val c-bind-let
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (c-binds syms) syms))
            (val c-names
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (names syms) syms))
            (val c-module-bound
                 (subr (maxeff (alloc @k) (read @globals) spin (read @k)) (mod-items syms) syms))
            (val c-rec-exps
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin) (c-recs) exps))
            (val c-calls-only-all
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (exps symbol int bool)
                       bool))
            (val c-called-only
                 (subr (maxeff (alloc @k) (read @globals) (read @k) spin)
                       (exp symbol int)
                       bool))))
