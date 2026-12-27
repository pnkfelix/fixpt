;;; The compiler written in FX-26: the middle phase's procedure table
;;; (`docs/research/compiler-middle-phase.md`, step 2), as the Rust
;;; compiler's `cellular/procs.rs`. Before a top-level form is compiled,
;;; each lambda it makes and each `letrec`'s lifting are decided by a walk of
;;; their own, with the stack compiler's scoping, arm for arm, in
;;; environments whose places are only their kinds (a slot, a free value, a
;;; sibling not made yet, a loop, a lifted procedure); the decisions are the
;;; compiler's own (`c-lambda-captured`, `c-lift-plan`, `c-loops-only`), and
;;; the stack code reads them (`c-planned-fv`, `c-planned-lift`). Lambdas
;;; only register code compiles are not in it (step 3). After
;;; `compile-exps.fx`.

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
(let* ((compile-plan-types (load-module "fx26:compile-plan-types.fx"))
       (compile-types (load-module "fx26:compile-types.fx"))
       (compile-lift-types (load-module "fx26:compile-lift-types.fx"))
       (compile-exps-types (load-module "fx26:compile-exps-types.fx"))
       (compile-state-types (load-module "fx26:compile-state-types.fx"))
       (parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p)))
       (table-types (load-module "fx26:table-types.fx"))
       (check-resolve-types (load-module "fx26:check-resolve-types.fx"))
       (check-program-types (load-module "fx26:check-program-types.fx"))
       (check-proofs-types (load-module "fx26:check-proofs-types.fx")))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((compile (select compile-types compile-sig))
           (compile-lift (select compile-lift-types compile-lift-sig))
           (compile-exps (select compile-exps-types compile-exps-sig))
           (check-resolve (select check-resolve-types check-resolve-sig))
           (check-program (select check-program-types check-program-sig))
           (tables (select table-types tables-sig))
           (compile-state (select compile-state-types compile-state-sig))
           (check-proofs (select check-proofs-types check-proofs-sig)))
    (module
(hide (include compile-plan-types) (include compile-types) (include compile-lift-types)
      (include compile-exps-types) (include parser-types))
;; The types it uses of the files before it.
(define-type table (select table-types table))
;; What it uses of the modules it is given: all of each, hidden.
(hide (include compile) (include compile-lift) (include compile-state) (include compile-exps)
      (include check-resolve) (include check-proofs) (include tables))

;;; ------------------------------------------- what calls may become
;;; The globals a call may be inlined as, or specialized as, as the program
;;; loop (`compile-programs.fx`) notes them; the plan reads them (step 3),
;;; and register code.

;; The most parser-tree nodes a body may have to be inlined
;; (`c-inline-room`).
(define c-inline-limit int 20)

(define c-inlines (ref c-inlinables @k) (new nil))
;; The same by name, as a call asks (`TODO.md` §43): kept with `c-inlines`
;; by `c-note-inline!` and `c-forget-inline!`.
(define c-inlines-by-name (ref (table symbol c-inlinables @k) @k)
  (new (make-table symbol-hash symbol=?)))
(define c-inlines-of (->* (symbol) c-inlinables)
  (lambda (n) (table-ref (get c-inlines-by-name) n nil)))
(define c-note-inline! (->* (c-inline) unit)
  (lambda (i)
    (let ((n (extract i 1)))
      (begin (set c-inlines (the c-inlinables (cons i (get c-inlines))))
             (table-set! (get c-inlines-by-name) n (the c-inlinables (cons i (c-inlines-of n))))))))
(define c-forget-inline! (->* (symbol) unit)
  (lambda (n)
    (begin (set c-inlines (c-drop-inline (get c-inlines) n))
           (table-set! (get c-inlines-by-name) n nil))))
;; Small global procedures that call themselves: unrolled where called with
;; a constant list (`r-unrolled`, `TODO.md` §44); by name, as a call asks.
(define c-unrolls (ref (table symbol c-inlinables @k) @k) (new (make-table symbol-hash symbol=?)))
(define c-unrolls-of (->* (symbol) c-inlinables)
  (lambda (n) (table-ref (get c-unrolls) n nil)))

;; The globals whose bodies are being inlined, which are not again.
(define c-inlining (ref syms @k) (new nil))

;; Whether a procedure noted to be inlined or specialized when the globals
;; were `at` long is the one its name means where they are seen as `lim`
;; long (`c-genv`; -1, all of them): as the Rust compiler's `sees`.
(define c-sees? (->* (int int) bool) (lambda (lim at) (or (< lim 0) (<= at lim))))

;; `xs` without `n`'s.
(define c-drop-inline (->* (c-inlinables symbol) c-inlinables)
  (lambda (xs n)
    (cond ((null? xs) xs)
          ((symbol=? (extract (car xs) 1) n) (c-drop-inline (cdr xs) n))
          (else (the c-inlinables (cons (car xs) (c-drop-inline (cdr xs) n)))))))

;; The most a procedure's body may have to be specialized at a lambda
;; (`c-inline-room`).
(define c-special-limit int 60)

(define c-specials (ref c-specializables @k) (new nil))

;; `xs` without `n`'s.
(define c-drop-special (->* (c-specializables symbol) c-specializables)
  (lambda (xs n)
    (cond ((null? xs) xs)
          ((symbol=? (extract (car xs) 1) n) (c-drop-special (cdr xs) n))
          (else (the c-specializables (cons (car xs) (c-drop-special (cdr xs) n)))))))

;; The `k`th of `es`.
(define c-nth (->* (exps int) exp)
  (lambda (es k) (if (= k 0) (car es) (c-nth (cdr es) (- k 1)))))

;; How many of `n` parser-tree nodes are left once `x`'s are counted, as the
;; Rust compiler's `room` counts them: negative, and counted no further,
;; once they run out, or at a form that makes a closure, which an inlined
;; body would have to capture its slots in; a `with` counted as its body if
;; `w` (a fast version's question, `TODO.md` §42), else as such a form. A
;; standard operation called is a node; as a value it is a closure of a
;; word that the stack code of a form inlining the body would not have made
;; (`c-standard-word`), so none.
(define-rec
  ;; `x`'s nodes counted from `n0`: negative, and counted no further, once
  ;; they run out, or at a form that makes a closure; or at an expression
  ;; whose value is changed as it is given, or a `stage`'s code, which its
  ;; form's facts say how to make, and a body kept to inline into later forms
  ;; (`compile-note-inline!`) is compiled with theirs (`TODO.md` §352; Rust's
  ;; `Compiler::room`).
  (c-room (->* (exp int bool) int)
    (lambda (x n0 w)
      (let ((n (- n0 1)))
        (if (or (< n 0) (c-changed? x))
            (if (< n 0) n -1)
            (tagcase x
              (e-lambda (ps body a b abk abkr) -1)
              (e-rlambda (r l a b abk abkr) -1)
              (e-letrec (bs body a b abk abkr) -1)
              (e-prompt (t body h a b abk abkr) -1)
              (e-module (items a b abk abkr) -1)
              (e-with (m body a b abk abkr wrl) (if w (c-room body n w) -1))
              (e-app (f args a b abk abkr)
                (c-room-all args
                            (tagcase f (e-var (v c d cdk cdkr) (- n 1)) (else y (c-room f n w))) w))
              (e-var (v c d cdk cdkr) (if (c-has-standard-value? (§symbol->string v)) -1 n))
              (e-plambda (d body a b abk abkr) (c-room body n w))
              (e-proj (body ds a b abk abkr) (c-room body n w))
              (e-the (d body a b abk abkr) (c-room body n w))
              (e-convention (cnv body a b abk abkr) (c-room body n w))
              (e-letregion (k r i body a b abk abkr) (c-room body n w))
              (e-if (t th el a b abk abkr) (c-room-if el (c-room-if th (c-room t n w) w) w))
              (e-let (bs body a b abk abkr) (c-room-if body (c-room-let bs n w) w))
              (e-begin (es a b abk abkr) (c-room-all es n w))
              (e-bloblet (op i args got a b abk abkr) (c-room-all args n w))
              (e-product (fs a b abk abkr) (c-room-let fs n w))
              (e-extract (p l got a b abk abkr) (c-room p n w))
              (e-sum (t v a b abk abkr) (c-room v n w))
              (e-tagcase (s arms els got a b abk abkr)
                (c-room-else els (c-room-arms arms (c-room s n w) w) w))
              (else y n))))))
  ;; `x`'s nodes counted from `n`, unless none are left.
  (c-room-if (->* (exp int bool) int)
    (lambda (x n w) (if (< n 0) n (c-room x n w))))
  (c-room-all (->* (exps int bool) int)
    (lambda (es n w)
      (if (or (null? es) (< n 0)) n (c-room-all (cdr es) (c-room (car es) n w) w))))
  (c-room-let (->* (c-binds int bool) int)
    (lambda (bs n w)
      (if (or (null? bs) (< n 0))
          n
          (c-room-let (cdr bs) (c-room (extract (car bs) 2) n w) w))))
  (c-room-arms (->* (c-cases int bool) int)
    (lambda (arms n w)
      (if (or (null? arms) (< n 0))
          n
          (c-room-arms (cdr arms) (c-room (extract (car arms) 4) n w) w))))
  (c-room-else (->* (c-binds int bool) int)
    (lambda (els n w) (if (or (null? els) (< n 0)) n (c-room (extract (car els) 2) n w)))))
(define c-inline-room (->* (exp int) int)
  (lambda (x n) (c-room x n #f)))

;;; ------------------------------------------- a module's members inlined
;;; (`TODO.md` §326): a module's member is never redefined, so a call of it
;;; another member makes is of that lambda, inlined unguarded where it is
;;; small and names only globals and standard operations, as the Rust
;;; compiler's `note_members` and `member_calls_in` decide.

;; Each top-level module's members a re-export, or a member importing
;; one, may inline, by its global (`compile-programs.fx`'s
;; `c-keep-members!`).
(define c-modules (ref c-module-list @k) (new nil))
;; The members `m`, a top-level module, has noted, or none.
(define c-members-of (->* (c-module-list symbol) c-inlinables)
  (lambda (ms m)
    (cond ((null? ms) nil)
          ((symbol=? (extract (car ms) 1) m) (extract (car ms) 2))
          (else (c-members-of (cdr ms) m)))))
;; Each such call, by where it is: its member, in a list. Noted as the
;; form's plan is made (`p-note-members!`), for that form.
(define c-member-calls (ref (table k-at (listof c-inline acyclic) @k) @k)
  (new (make-table c-at-hash c-at=?)))
;; Each call's guard, by where it is, of one of an imported member: the
;; global holding its module, in a list (`p-imported`).
(define c-member-guards (ref (table k-at (listof wglobal @k) @k) @k)
  (new (make-table c-at-hash c-at=?)))
;; Call `a`-`b`'s guard, in a list: none for a member of its own module.
(define c-member-guard (->* (int int int int) (listof wglobal @k))
  (lambda (a b abk abkr) (table-ref (get c-member-guards) (c-span-key a b abk abkr) nil)))
;; While a module's calls are noted, its imported members, each with its
;; guard (`p-note-members!`).
(define p-guarded (ref (listof (pairof c-inline wglobal @k) @k) @k) (new nil))
(define p-guard-of (->* (c-inline (listof (pairof c-inline wglobal @k) @k)) (listof wglobal @k))
  (lambda (i gs)
    (cond ((null? gs) nil)
          ((eq? (car (car gs)) i) (the (listof wglobal @k) (cons (cdr (car gs)) nil)))
          (else (p-guard-of i (cdr gs))))))
;; Call `a`-`b`'s member, of name `n`, in a list, unless its body is being
;; inlined on the way here (`inlining`).
(define c-member-call (->* (int int int int symbol syms) (listof c-inline acyclic))
  (lambda (a b abk abkr n inlining)
    (if (c-member? inlining n)
        nil
        (table-ref (get c-member-calls) (c-span-key a b abk abkr) nil))))
;; Whether each of `ns` is, in `e`, a global or a standard operation.
(define p-globals-only? (->* (syms cenv) bool)
  (lambda (ns e)
    (or (null? ns)
        (and (let ((l (c-where e (car ns)))) (or (null? l) (c-global? (car l))))
             (p-globals-only? (cdr ns) e)))))
;; The members of `vs` another's calls may inline, in `all`, the module's
;; scope with its own names: each a definition of a lambda as written,
;; small, not calling itself, not staying cellular, naming only globals and
;; standard operations, so its body means the same wherever it is put.
(define p-members (->* (c-mvals cenv) c-inlinables)
  (lambda (vs all)
    (if (null? vs)
        nil
        (let* ((v (car vs)) (rest (p-members (cdr vs) all)) (l (c-lambda-of (extract v 2))))
          (if (or (not (= (extract v 3) 2)) (null? l))
              rest
              (tagcase (car l)
                (e-lambda (ps body a b abk abkr)
                  (let ((free (c-free body (c-bind-params ps nil) nil)) (n (extract v 1)))
                    (if (and (>= (c-inline-room body c-inline-limit) 0)
                             (and (not (c-member? free n))
                                  (and (not (c-member? free 'stay-cellular))
                                       (p-globals-only? free all))))
                        (the c-inlinables
                          (cons (product (1 n) (3 ps) (4 body) (5 (c-genv-now))) rest))
                        rest)))
                (else y rest)))))))
;; The one of `xs` named `n`, taking `k` arguments, in a list.
(define p-member-named (->* (c-inlinables symbol int) (listof c-inline acyclic))
  (lambda (xs n k)
    (cond ((null? xs) nil)
          ((and (symbol=? (extract (car xs) 1) n) (= (c-count-params (extract (car xs) 3)) k))
           (the (listof c-inline acyclic) (cons (car xs) nil)))
          (else (p-member-named (cdr xs) n k)))))
;; Module `items`'s members (`vs` its values) another's calls may inline, in
;; `e`, the module's scope, `inc` its included names: each call of one by
;; its name, free in an item, noted in `c-member-calls`.
;; And its members imported from a loaded file's module (`p-imported`),
;; each call of one behind its guard (`c-member-guards`).
(define p-note-members! (->* (mod-items c-mvals cenv syms) unit)
  (lambda (items vs e inc)
    (let* ((inside (c-module-bound items inc))
           (imported (p-imported vs vs e inside))
           (found (p-append (p-members vs (p-slots inside e)) (p-firsts imported))))
      (if (null? found)
          #u
          (begin (set p-guarded imported)
                 (p-mcalls-items items (the syms nil) found)
                 (set p-guarded nil))))))
(define p-append (->* (c-inlinables c-inlinables) c-inlinables)
  (lambda (xs ys)
    (if (null? xs) ys (the c-inlinables (cons (car xs) (p-append (cdr xs) ys))))))
(define p-firsts (->* ((listof (pairof c-inline wglobal @k) @k)) c-inlinables)
  (lambda (gs) (if (null? gs) nil (the c-inlinables (cons (car (car gs)) (p-firsts (cdr gs)))))))
;; `x` under its ascriptions.
(define p-peel (->* (exp) exp)
  (lambda (x) (tagcase x (e-the (d body a b abk abkr) (p-peel body)) (else y x))))
;; Of a module's values `all`, those of `vs` imported from a loaded file's
;; module (`TODO.md` §326, stage 2), in `e`, the module's scope, `inside`
;; the names it binds and includes: each `(with m f)`, `m` a global
;; holding a module whose member `f` is kept to be inlined (`c-modules`),
;; or a value of `all` that is such a global. Each as `f`'s, named here,
;; and the global, its guard: a program may define it again. As the Rust
;; compiler's `imported_inlines`.
(define p-imported
  (->* (c-mvals c-mvals cenv syms) (listof (pairof c-inline wglobal @k) @k))
  (lambda (vs all e inside)
    (if (null? vs)
        nil
        (let ((rest (p-imported (cdr vs) all e inside)) (v (car vs)))
          (if (not (= (extract v 3) 2))
              rest
              (tagcase (p-peel (extract v 2))
                (e-with (m body a b abk abkr wrl)
                  (tagcase body
                    (e-var (f fa fb fafbk fafbkr)
                      (let ((i (p-kept (p-global-of m all inside) f e)))
                        (if (null? i)
                            rest
                            (cons (cons (product (1 (extract v 1)) (3 (extract (car (car i)) 3))
                                                 (4 (extract (car (car i)) 4))
                                                 (5 (extract (car (car i)) 5)))
                                        (cdr (car i)))
                                  rest))))
                    (else y rest)))
                (else y rest)))))))
;; `m`, a name `inside`, the global its value in `all` is, in a list, if it
;; is one; else `m` itself, a name from outside.
(define p-global-of (->* (symbol c-mvals syms) syms)
  (lambda (m all inside)
    (cond ((not (c-member? inside m)) (the syms (cons m nil)))
          ((null? all) nil)
          ((and (symbol=? (extract (car all) 1) m) (= (extract (car all) 3) 2))
           (tagcase (p-peel (extract (car all) 2))
             (e-var (g a b abk abkr) (if (c-member? inside g) nil (the syms (cons g nil))))
             (else y nil)))
          (else (p-global-of m (cdr all) inside)))))
;; Member `f` of global `g` (in a list), kept to be inlined, with `g`'s
;; cell, if `g` is a global in `e`.
(define p-kept (->* (syms symbol cenv) (listof (pairof c-inline wglobal @k) @k))
  (lambda (g f e)
    (if (null? g)
        nil
        (let ((l (c-where e (car g))) (ms (c-members-of (get c-modules) (car g))))
          (if (null? l)
              nil
              (tagcase (car l)
                (at-global (cell)
                  (let ((i (p-member-any ms f)))
                    (if (null? i) nil (cons (cons (car i) cell) nil))))
                (else y nil)))))))
;; The one of `xs` named `n`, in a list.
(define p-member-any (->* (c-inlinables symbol) (listof c-inline acyclic))
  (lambda (xs n)
    (cond ((null? xs) nil)
          ((symbol=? (extract (car xs) 1) n) (the (listof c-inline acyclic) (cons (car xs) nil)))
          (else (p-member-any (cdr xs) n)))))
;; The members of a top-level module of `items` a call of a re-export
;; `(define f (with m f))` may inline (`TODO.md` §38, §326): as
;; `p-note-members!` finds them, in the scope of the globals alone.
(define c-module-inlinables (->* (mod-items) c-inlinables)
  (lambda (items)
    (p-members (c-module-values items)
               (p-slots (extract (c-note-included! items) 1)
                        (p-slots (c-module-bound items nil) (the cenv nil))))))
;; The calls in `x` of a member of `found` by its name, not bound again in
;; `bound` or on the way: the binders as `c-free` has them.
(define-rec
  (p-mcalls (->* (exp syms c-inlinables) unit)
    (lambda (x bound found)
      (tagcase x
        (e-app (f args a b abk abkr)
          (begin
            (tagcase f
              (e-var (n fa fb fafbk fafbkr)
                (let ((i (if (c-member? bound n)
                             (the (listof c-inline acyclic) nil)
                             (p-member-named found n (c-count-exps args)))))
                  (if (null? i)
                      #u
                      (let ((k (c-span-key a b abk abkr)) (gd (p-guard-of (car i) (get p-guarded))))
                        (begin (table-set! (get c-member-calls) k i)
                               (if (null? gd) #u (table-set! (get c-member-guards) k gd)))))))
              (else y #u))
            (p-mcalls-all args bound found)
            (p-mcalls f bound found)))
        (e-lambda (ps body a b abk abkr) (p-mcalls body (c-bind-params ps bound) found))
        (e-plambda (d body a b abk abkr) (p-mcalls body bound found))
        (e-letregion (k r i body a b abk abkr) (p-mcalls body (cons r bound) found))
        (e-rlambda (r l a b abk abkr) (begin (p-mcalls l bound found) (p-mcalls r bound found)))
        (e-proj (body ds a b abk abkr) (p-mcalls body bound found))
        (e-the (d body a b abk abkr) (p-mcalls body bound found))
        (e-convention (cnv body a b abk abkr) (p-mcalls body bound found))
        (e-if (t th el a b abk abkr)
          (begin (p-mcalls t bound found) (p-mcalls th bound found) (p-mcalls el bound found)))
        (e-letrec (bs body a b abk abkr)
          (let ((inner (c-bind-letrec bs bound)))
            (begin (p-mcalls-all (c-rec-exps bs) inner found) (p-mcalls body inner found))))
        (e-let (bs body a b abk abkr)
          (begin (p-mcalls-all (c-bound-exps bs) bound found)
                 (p-mcalls body (c-bind-let bs bound) found)))
        (e-begin (es a b abk abkr) (p-mcalls-all es bound found))
        (e-prompt (t body h a b abk abkr)
          (begin (p-mcalls t bound found) (p-mcalls body bound found) (p-mcalls h bound found)))
        (e-bloblet (op i args got a b abk abkr) (p-mcalls-all args bound found))
        (e-product (fs a b abk abkr) (p-mcalls-all (c-bound-exps fs) bound found))
        (e-extract (p l got a b abk abkr) (p-mcalls p bound found))
        (e-sum (t v a b abk abkr) (p-mcalls v bound found))
        (e-tagcase (s arms els got a b abk abkr)
          (begin
            (p-mcalls s bound found)
            (p-mcalls-arms arms bound found)
            (if (null? els)
                #u
                (p-mcalls (extract (car els) 2) (cons (extract (car els) 1) bound) found))))
        (e-module (items a b abk abkr) (p-mcalls-items items (c-module-bound items bound) found))
        (e-with (m body a b abk abkr wrl)
          (cond ((or (string=? (§symbol->string m) "#%fx")
                     (string=? (§symbol->string m) "#%toplevel"))
                 #u)
                ((and (c-included? a b abk abkr) (not (c-member? bound m)))
                 (p-mcalls body bound found))
                (else
                 (let ((ns (c-with-at a b abk abkr)))
                   (p-mcalls body (if (null? ns) bound (c-names (car ns) bound)) found)))))
        (else y #u))))
  (p-mcalls-all (->* (exps syms c-inlinables) unit)
    (lambda (xs bound found)
      (if (null? xs)
          #u
          (begin (p-mcalls (car xs) bound found) (p-mcalls-all (cdr xs) bound found)))))
  (p-mcalls-arms (->* (c-cases syms c-inlinables) unit)
    (lambda (arms bound found)
      (if (null? arms)
          #u
          (begin (p-mcalls (extract (car arms) 4) (c-names (extract (car arms) 3) bound) found)
                 (p-mcalls-arms (cdr arms) bound found)))))
  (p-mcalls-items (->* (mod-items syms c-inlinables) unit)
    (lambda (items bound found)
      (if (null? items)
          #u
          (let ((k (extract (car items) 1)))
            (begin (if (or (= k 0) (= k 2) (= k 3))
                       (p-mcalls-all (extract (car items) 4) bound found)
                       #u)
                   (p-mcalls-items (cdr items) bound found)))))))

(define c-plan-calls (ref (table int c-calls-at @k) @k) (new (make-table c-int-hash c-int=?)))
(define c-plan-inlined (ref (table int c-inlined-at @k) @k) (new (make-table c-int-hash c-int=?)))
;; The copies its calls make, by the procedure's name and where the
;; lambda's body is: each one's context, planned as `r-specialize` compiles
;; it; the next, the lambda's body in it, as `r-spec-lambda` inlines it.
(define c-plan-copies (ref (table int c-copied-at @k) @k) (new (make-table c-int-hash c-int=?)))
(define c-plan-copy-order (ref (listof c-copy-at @k) @k) (new nil))
(define c-plan-contexts (ref int @k) (new 1))
(define c-no-calls (ref c-calls-at @k) (new (make-table c-at-hash c-at=?)))
;; While the plan is made: the context it is in, and the names whose bodies
;; it is inlining on the way there. (While register code is made: the
;; contexts it is in, `c-r-plan-ctx`.)
(define c-plan-now (ref int @k) (new 0))
(define c-plan-inlining (ref syms @k) (new nil))
;; The context `xs` lists for `n` and `k`, or -1.
(define c-plan-find (->* (c-inlined-at symbol int) int)
  (lambda (xs n k)
    (cond ((null? xs) -1)
          ((and (symbol=? (extract (car xs) 1) n) (= (extract (car xs) 2) k)) (extract (car xs) 3))
          (else (c-plan-find (cdr xs) n k)))))
;; Context `c`'s for the body of `n` taking `k` arguments, or -1.
(define c-plan-child (->* (int symbol int) int)
  (lambda (c n k) (c-plan-find (table-ref (get c-plan-inlined) c (the c-inlined-at nil)) n k)))
;; The context `xs` lists for the copy of `n` for the lambda whose body is
;; `key`, or -1.
(define c-copy-find (->* (c-copied-at symbol k-at) int)
  (lambda (xs n key)
    (cond ((null? xs) -1)
          ((and (symbol=? (extract (car xs) 1) n) (c-at=? (extract (car xs) 2) key))
           (extract (car xs) 3))
          (else (c-copy-find (cdr xs) n key)))))
;; Context `c`'s for the copy of `n` made for the lambda whose body is
;; `key`, or -1.
(define c-plan-copy (->* (int symbol k-at) int)
  (lambda (c n key) (c-copy-find (table-ref (get c-plan-copies) c (the c-copied-at nil)) n key)))
;; Lambda `lam`'s body.
(define c-lambda-key (->* (exp) k-at)
  (lambda (lam)
    (tagcase lam
      (e-lambda (ps body a b abk abkr) (exp-at body))
      (else y (c-span-key -1 -1 -1 -1)))))
;; Call `a`-`b` noted as planned, in the context the plan is in.
(define p-note-call (->* (int int int int c-called) unit)
  (lambda (a b abk abkr called)
    (let ((c (get c-plan-now)))
      (begin
        (if (table-has? (get c-plan-calls) c)
            #u
            (table-set! (get c-plan-calls) c (make-table c-at-hash c-at=?)))
        (table-set! (table-ref (get c-plan-calls) c (get c-no-calls)) (c-span-key a b abk abkr)
                    called)))))
;; The one of `xs` that `n`, taking `k` arguments, names, if any.
(define p-inline-named (->* (c-inlinables symbol int int) (listof c-inline acyclic))
  (lambda (xs n k lim)
    (cond ((null? xs) nil)
          ((and (symbol=? (extract (car xs) 1) n) (= (c-count-params (extract (car xs) 3)) k)
                (c-sees? lim (extract (car xs) 5)))
           (the (listof c-inline acyclic) (cons (car xs) nil)))
          (else (p-inline-named (cdr xs) n k lim)))))
(define p-special-named
  (->* (c-specializables symbol int int) (listof c-special acyclic))
  (lambda (xs n k lim)
    (cond ((null? xs) nil)
          ((and (symbol=? (extract (car xs) 1) n) (= (c-count-params (extract (car xs) 3)) k)
                (c-sees? lim (extract (car xs) 5)))
           (the (listof c-special acyclic) (cons (car xs) nil)))
          (else (p-special-named (cdr xs) n k lim)))))
;; `sp` and the lambda argument at its parameter, in a list, when that is a
;; lambda small enough to inline, taking as many arguments as it is called
;; with.
(define p-special-lambda (->* (c-special exps) c-spec-calls)
  (lambda (sp args)
    (let ((lam (c-nth args (extract sp 6))))
      (tagcase lam
        (e-lambda (ps body la lb lalbk lalbkr)
          (if (and (= (c-count-params ps) (extract sp 7))
                   (>= (c-inline-room body c-inline-limit) 0))
              (the c-spec-calls (cons (product (1 sp) (2 lam)) nil))
              nil))
        (else y nil)))))
;; Call `a`-`b` as planned, in a list, where call sites are the plan's: in
;; a planned lambda's register code, or an inlined body's or a copy's in it;
;; a call of no global, planned as neither. None elsewhere, where register
;; code decides.
(define c-planned-call (->* (int int int int) (listof c-called @k))
  (lambda (a b abk abkr)
    (let ((c (if (null? (get c-r-plan-ctx)) 0 (car (get c-r-plan-ctx)))))
      (if (or (not (get c-r-in-plan)) (< c 0))
          nil
          (the (listof c-called @k)
               (cons (table-ref (table-ref (get c-plan-calls) c (get c-no-calls))
                                (c-span-key a b abk abkr)
                                (the c-called (product (1 nil) (2 nil))))
                     nil))))))

;; The names `ns` bound in slots, onto `e`: only their kind counts.
(define p-slots (->* (syms cenv) cenv)
  (lambda (ns e) (if (null? ns) e (p-slots (cdr ns) (c-extend (car ns) (at-slot 0) e)))))
(define p-let-names (->* (c-binds) syms)
  (lambda (bs) (if (null? bs) nil (cons (extract (car bs) 1) (p-let-names (cdr bs))))))
;; Lambda `ps` `body`'s plan noted: its parameters' names, and what it
;; captures.
(define p-note (->* (c-params exp syms) unit)
  (lambda (ps body fv)
    (let ((key (exp-at body)))
      (table-set! (get c-plan-procs) key
                  (cons (product (1 (c-bind-params ps nil)) (2 fv))
                        (table-ref (get c-plan-procs) key (the c-planneds nil)))))))

(define-rec
  (p-exps (->* (exps cenv) unit)
    (lambda (xs e) (if (null? xs) #u (begin (p-exp (car xs) e #f) (p-exps (cdr xs) e)))))
  ;; As `c-exp`: a conversion or a reshaping makes the value as it is, not
  ;; in tail position.
  (p-exp (->* (exp cenv bool) unit)
    (lambda (x e tail0)
      (let ((tail (and tail0 (< (c-conversion-at x) 0) (null? (c-reshape-at x))
                        (null? (c-staged-at x)))))
        (tagcase x
          (e-lambda (ps body a b abk abkr) (p-lambda ps body e (the syms nil)))
          (e-rlambda (r l a b abk abkr)
            (begin (p-exp r e #f)
                   (tagcase l
                            (e-lambda (ps body la lb lalbk lalbkr)
                                      (p-lambda ps body e (the syms nil)))
                     (else y #u))))
          (e-app (f args a b abk abkr)
            (let ((l (c-applied-let f args)))
              (if (null? l)
                  (begin (p-call f args a b abk abkr e)
                         (p-exps args e)
                         ;; A lifted procedure's name, or a standard one's, is
                         ;; not made as a value.
                         (if (and (< (c-lifted-at f e) 0) (string=? (c-standard-name f e) ""))
                             (p-exp f e #f)
                             #u))
                  (p-let (extract (car l) 1) (extract (car l) 2) e tail))))
          (e-plambda (d body a b abk abkr) (p-exp body e tail))
          (e-proj (body ds a b abk abkr) (p-exp body e tail))
          (e-the (d body a b abk abkr) (p-exp body e tail))
          (e-convention (cnv body a b abk abkr) (p-exp body e tail))
          (e-letregion (k r i body a b abk abkr)
            (if (or (= k 0) (= k 3))
                (p-exp body e tail)
                (p-exp body (c-extend r (at-slot 0) e) #f)))
          (e-if (t th el a b abk abkr) (begin (p-exp t e #f) (p-exp th e tail) (p-exp el e tail)))
          (e-let (bs body a b abk abkr) (p-let bs body e tail))
          (e-letrec (bs body a b abk abkr) (p-letrec bs body a b abk abkr e tail))
          (e-begin (es a b abk abkr) (p-begin es e tail))
          (e-prompt (t body h a b abk abkr)
            (begin (p-exp t e #f) (p-exp h e #f)
                   (p-lambda (the c-params nil) body e (the syms nil))))
          (e-bloblet (op i args got a b abk abkr) (p-exps args e))
          (e-product (fs a b abk abkr) (p-exps (c-bound-exps fs) e))
          (e-extract (p l got a b abk abkr) (p-exp p e #f))
          (e-sum (t v a b abk abkr) (p-exp v e #f))
          (e-tagcase (s arms els got a b abk abkr) (begin (p-exp s e #f) (p-arms arms els e tail)))
          (e-module (items a b abk abkr)
            (let* ((vs (c-module-values items)) (inc (extract (c-note-included! items) 1)))
              (begin (p-note-members! items vs e inc)
                     (p-module vs e (c-module-slots vs 0) inc))))
          (e-with (m body a b abk abkr wrl)
            (let ((ns (c-with-at a b abk abkr)))
              (cond ((c-included? a b abk abkr) (p-exp body e tail))
                    ((null? ns) #u)
                    (else (p-exp body (p-slots (car ns) e) tail)))))
          (else y #u)))))
  ;; Call `f` `args` at `a`-`b`, in `e`, planned: as the Rust compiler's
  ;; `plan_call`, and register code's `r-inlined` and `r-specialized`; a body
  ;; it inlines, or a copy it makes, planned too, once in each context.
  (p-call (->* (exp exps int int int int cenv) unit)
    (lambda (f args a b abk abkr e)
      (tagcase f
        (e-var (n fa fb fafbk fafbkr)
          (if (not (null? (table-ref (get c-member-calls) (c-span-key a b abk abkr) nil)))
              (p-member-call a b abk abkr n (c-count-exps args))
          (let ((l (c-where e n)))
            (if (or (null? l) (not (c-global? (car l))))
                #u
                (let* ((k (c-count-exps args))
                       (sp (p-special-named (get c-specials) n k (get c-genv)))
                       (spl (if (null? sp) (the c-spec-calls nil) (p-special-lambda (car sp) args)))
                       ;; Not a body being inlined on the way here.
                       (inl (if (c-member? (get c-plan-inlining) n)
                                (the (listof c-inline acyclic) nil)
                                (p-inline-named (c-inlines-of n) n k (get c-genv)))))
                  (begin
                    (p-note-call a b abk abkr (product (1 inl) (2 spl)))
                    (if (or (null? inl) (>= (c-plan-child (get c-plan-now) n k) 0))
                        #u
                        (p-inlined (car inl) k))
                    (if (null? spl) #u (p-copy-once (car spl) n (car l) e))))))))
        (else y #u))))
  ;; A module's member called by another (`p-note-members!`), `k`
  ;; arguments: inlined, unless its body is on the way here.
  (p-member-call (->* (int int int int symbol int) unit)
    (lambda (a b abk abkr n k)
      (let ((inl (c-member-call a b abk abkr n (get c-plan-inlining))))
        (begin
          (p-note-call a b abk abkr (product (1 inl) (2 nil)))
          (if (or (null? inl) (>= (c-plan-child (get c-plan-now) n k) 0))
              #u
              (p-inlined (car inl) k))))))
  ;; Call `s`'s copy, of `n`, at global `l`, planned unless it is in this
  ;; context.
  (p-copy-once (->* (c-spec-call symbol loc cenv) unit)
    (lambda (s n l e)
      (if (>= (c-plan-copy (get c-plan-now) n (c-lambda-key (extract s 2))) 0)
          #u
          (tagcase l
            (at-global (cell) (p-copy (extract s 1) (extract s 2) cell e))
            (else y #u)))))
  ;; The copy of `sp` made for lambda `lam`, in `e`, planned as
  ;; `r-specialize` compiles it, in a context of its own: the procedure's
  ;; body, its parameters local, in the globals it saw; then, in the next
  ;; context, the lambda's body, its parameters and what its closure
  ;; captures local, in the globals it sees here. Neither makes a closure
  ;; (`c-inline-room`), nor so has a lambda to specialize at.
  ;; In the form's own context, it is noted to be made (`c-form-copies`).
  (p-copy (->* (c-special exp wglobal cenv) unit)
    (lambda (sp lam cell e)
      (tagcase lam
        (e-lambda (lps lbody la lb lalbk lalbkr)
          (let ((c (get c-plan-contexts)) (outer (get c-plan-now))
                (outer-genv (get c-genv)) (lam-genv (c-genv-now))
                (fv (c-lambda-captured lps lbody e)))
            (begin
              (set c-plan-contexts (+ c 2))
              (table-set! (get c-plan-copies) outer
                          (cons (product (1 (extract sp 1)) (2 (c-lambda-key lam)) (3 c))
                                (table-ref (get c-plan-copies) outer (the c-copied-at nil))))
              (if (= outer 0)
                  (set c-plan-copy-order
                       (cons (product (1 sp) (2 lam) (3 cell) (4 fv) (5 lam-genv) (6 c))
                             (get c-plan-copy-order)))
                  #u)
              (set c-plan-now c)
              (set c-genv (extract sp 5))
              (p-exp (extract sp 4) (p-slots (c-bind-params (extract sp 3) nil) (the cenv nil)) #f)
              (set c-plan-now (+ c 1))
              (set c-genv lam-genv)
              (p-exp lbody (p-slots fv (p-slots (c-bind-params lps nil) (the cenv nil))) #f)
              (set c-genv outer-genv)
              (set c-plan-now outer))))
        (else y #u))))
  ;; The body of `i`, taking `k` arguments, planned as `r-inline` compiles
  ;; it: its parameters local, in the globals it saw, its name not inlined in
  ;; it again. (An inlined body makes no closure: `c-inline-room`.)
  (p-inlined (->* (c-inline int) unit)
    (lambda (i k)
      (let ((c (get c-plan-contexts)) (outer (get c-plan-now))
            (outer-inlining (get c-plan-inlining)) (outer-genv (get c-genv)))
        (begin
          (set c-plan-contexts (+ c 1))
          (table-set! (get c-plan-inlined) outer
                      (cons (product (1 (extract i 1)) (2 k) (3 c))
                            (table-ref (get c-plan-inlined) outer (the c-inlined-at nil))))
          (set c-plan-now c)
          (set c-plan-inlining (cons (extract i 1) outer-inlining))
          (set c-genv (extract i 5))
          (p-exp (extract i 4) (p-slots (c-bind-params (extract i 3) nil) (the cenv nil)) #f)
          (set c-genv outer-genv)
          (set c-plan-inlining outer-inlining)
          (set c-plan-now outer)))))
  (p-begin (->* (exps cenv bool) unit)
    (lambda (es e tail)
      (cond ((null? es) #u)
            ((null? (cdr es)) (p-exp (car es) e tail))
            (else (begin (p-exp (car es) e #f) (p-begin (cdr es) e tail))))))
  (p-let (->* (c-binds exp cenv bool) unit)
    (lambda (bs body e tail)
      (begin (p-exps (c-bound-exps bs) e) (p-exp body (p-slots (p-let-names bs) e) tail))))
  (p-arms (->* (c-cases c-binds cenv bool) unit)
    (lambda (arms els e tail)
      (if (null? arms)
          (if (null? els)
              #u
              (p-exp (extract (car els) 2) (c-extend (extract (car els) 1) (at-slot 0) e) tail))
          (let ((arm (car arms)))
            (begin
              (p-exp (extract arm 4)
                     (if (extract arm 2)
                         (p-slots (extract arm 3) e)
                         (c-extend (car (extract arm 3)) (at-slot 0) e))
                     tail)
              (p-arms (cdr arms) els e tail))))))
  ;; As `c-letrec-or-lift`: lifted, each member's lambda in what it knows
  ;; (the lifted procedures), taking its added names first; else each
  ;; closure made with its siblings pending.
  (p-letrec (->* (c-recs exp int int int int cenv bool) unit)
    (lambda (bs body a b abk abkr e tail)
      (let ((plan (c-lift-plan bs body e tail)))
        (begin
          (table-set! (get c-plan-lifts) (c-span-key a b abk abkr) plan)
          (if (null? plan)
              (begin (p-rec-lambdas bs bs e 0) (p-exp body (c-letrec-slots bs e 0) tail))
              (let ((ks (c-lift-closures bs (car plan) 0)))
                (begin (p-lifted bs (car plan) ks (c-bind-lifted bs ks (c-lifted-entries e)) 0)
                       (p-exp body (c-bind-lifted bs ks e) tail))))))))
  (p-rec-lambdas (->* (c-recs c-recs cenv int) unit)
    (lambda (all bs e i)
      (if (null? bs)
          #u
          (begin
            (tagcase (car (c-lambda-of (extract (car bs) 3)))
              (e-lambda (ps body a b abk abkr)
                (p-lambda ps body (c-letrec-own all e 0 0 i body (c-count-params ps))
                          (the syms (cons (extract (car bs) 1) nil))))
              (e-rlambda (r l a b abk abkr)
                (tagcase l
                  (e-lambda (ps body la lb lalbk lalbkr)
                    (let ((own (c-letrec-own all e 0 0 i body (c-count-params ps))))
                      (begin (p-exp r own #f)
                             (p-lambda ps body own (the syms (cons (extract (car bs) 1) nil))))))
                  (else y #u)))
              (else y #u))
            (p-rec-lambdas all (cdr bs) e (+ i 1))))))
  (p-lifted (->* (c-recs c-added (listof int @k) cenv int) unit)
    (lambda (bs added ks known i)
      (if (null? bs)
          #u
          (begin
            (tagcase (car (c-lambda-of (extract (car bs) 3)))
              (e-lambda (ps lbody la lb lalbk lalbkr)
                (let* ((name (extract (car bs) 1))
                       (own (if (c-loops-only lbody name (c-count-params ps) #t)
                                (the syms (cons name nil))
                                (the syms nil))))
                  (p-lambda (c-added-params (array-ref added i) ps) lbody known own)))
              (else y #u))
            (p-lifted (cdr bs) added (cdr ks) known (+ i 1))))))
  ;; As `c-module-make`: each value made in order, a lambda naming an item
  ;; not made yet capturing it as a `letrec`'s sibling is; the included
  ;; names, `inc`, after the first.
  (p-module (->* (c-mvals cenv c-mslots syms) unit)
    (lambda (vs e later inc)
      (if (null? vs)
          #u
          (let* ((v (car vs)) (n (extract v 1)) (x (extract v 2)))
            (begin
              (if (and (extract v 4) (c-names-any? x later))
                  (p-module-lambda n x e later)
                  (p-exp x e #f))
              (p-module (cdr vs) (p-slots inc (c-extend n (at-slot 0) e)) (cdr later)
                        (the syms nil)))))))
  (p-module-lambda (->* (symbol exp cenv c-mslots) unit)
    (lambda (n x e later)
      (tagcase (car (c-lambda-of x))
        (e-lambda (ps body a b abk abkr)
          (p-lambda ps body (c-module-own n e later body (c-count-params ps))
                    (the syms (cons n nil))))
        (e-rlambda (r l a b abk abkr)
          (tagcase l
            (e-lambda (ps body la lb lalbk lalbkr)
              (let ((own (c-module-own n e later body (c-count-params ps))))
                (begin (p-exp r own #f) (p-lambda ps body own (the syms (cons n nil))))))
            (else y #u)))
        (else y #u))))
  ;; As `c-lambda-word-in`: what its closure captures in `e`, noted; then
  ;; its body, in the scope its word has, in tail position.
  (p-lambda (->* (c-params exp cenv syms) unit)
    (lambda (ps body e own0)
      (let* ((fv (c-lambda-captured ps body e))
             (own (c-own-of ps own0)))
        (begin
          (p-note ps body fv)
          (p-exp body (c-inner-env fv e (c-param-env ps 0 (c-own-scope own fv e)) 0) #t))))))

;; The plan of top-level form `x`, compiled next, in no scope. The lifted
;; procedures it would make are counted as the compile will make them, and
;; forgotten after. Not in register code, whatever a failed compile left.
(define c-plan-top (->* (exp) unit)
  (lambda (x)
    (let ((count (get c-lift-count)))
      (begin (set c-plan-procs (make-table c-at-hash c-at=?))
             (set c-plan-lifts (make-table c-at-hash c-at=?))
             (set c-plan-calls (make-table c-int-hash c-int=?))
             (set c-member-calls (make-table c-at-hash c-at=?))
             (set c-member-guards (make-table c-at-hash c-at=?))
             (set c-plan-inlined (make-table c-int-hash c-int=?))
             (set c-plan-copies (make-table c-int-hash c-int=?))
             (set c-plan-copy-order nil)
             (set c-plan-contexts 1)
             (set c-plan-now 0)
             (set c-plan-inlining nil)
             (set c-r-plan-ctx nil)
             (set c-planning #t)
             (set c-form-made nil)
             ;; None of a form whose compile failed.
             (set c-twins nil)
             (set c-standard-twins nil)
             (set c-twin-depth 0)
             (p-exp x (the cenv nil) #f)
             (set c-lift-count count)))))
;; The `k`th of parameters `ps`' names.
(define p-nth-param (->* (c-params int) symbol)
  (lambda (ps k) (if (= k 0) (extract (car ps) 1) (p-nth-param (cdr ps) (- k 1)))))
;; The one of `cs` made of procedure word `w` for a lambda capturing `fv` in
;; globals `genv`, in a list; none if none was.
(define c-spec-copy-find (->* (c-spec-copies tword syms int) c-spec-copies)
  (lambda (cs w fv genv)
    (cond ((null? cs) nil)
          ((let ((c (car cs)))
             (and (eq? (extract c 1) w) (k-syms=? (extract c 2) fv) (= (extract c 3) genv)))
           (the c-spec-copies (cons (car cs) nil)))
          (else (c-spec-copy-find (cdr cs) w fv genv)))))
;; The copy `c` says, unless it is made already (`c-spec-made`): its
;; procedure's body compiled again, in the globals it saw, and named for the
;; procedure and the lambda; its twin, made with the others, is the
;; specialized one, in the copy's context (step 4).
(define c-make-copy (->* (c-copy-at) unit)
  (lambda (c)
    (let ((sp (extract c 1)))
      (tagcase (extract c 2)
        (e-lambda (lps lbody la lb lalbk lalbkr)
          (let* ((key (exp-at lbody))
                 (cs (table-ref (get c-spec-made) key (the c-spec-copies nil))))
            (if (null? (c-spec-copy-find cs (extract sp 2) (extract c 4) (extract c 5)))
                (c-make-copy-of c sp lps lbody key cs)
                #u)))
        (else y #u)))))
(define c-make-copy-of
  (->* (c-copy-at c-special c-params exp k-at c-spec-copies) unit)
  (lambda (c sp lps lbody key cs)
    (let ((spec (the c-spec
                  (product (1 (extract sp 1)) (2 (extract c 3)) (3 (extract sp 2))
                           (4 (extract sp 6)) (5 (p-nth-param (extract sp 3) (extract sp 6)))
                           (6 (c-count-params (extract sp 3))) (7 (extract sp 7))
                           (8 lps) (9 lbody) (10 (extract c 4)) (11 (extract c 5)))))
          (outer-spec (get c-spec-now)) (outer-genv (get c-genv))
          (outer-made (get c-form-made)) (twins (get c-twins)))
      (begin
        (set c-spec-now (the (listof c-spec @k) (cons spec nil)))
        (set c-genv (extract sp 5))
        (set c-twins nil)
        (set c-word-name
             (the (listof string @k)
               (cons (string-append (§symbol->string (extract sp 1))
                                    "@lambda@" (c-place-name (exp-start lbody)))
                     nil)))
        (let ((made (c-lambda-word (extract sp 3) (extract sp 4) (the cenv nil) (the syms nil))))
          (begin
            (set c-spec-now outer-spec) (set c-genv outer-genv) (set c-form-made outer-made)
            ;; Its body makes no lambda (`c-inline-room`): its own twin, if
            ;; any, is the one.
            (set c-twins
                 (if (null? (get c-twins))
                     twins
                     (cons (c-copy-twin (car (get c-twins)) spec (extract c 6) (extract sp 5))
                           twins)))
            (table-set! (get c-spec-made) key
                        (cons (product (1 (extract sp 2)) (2 (extract c 4)) (3 (extract c 5))
                                       (4 (extract made 1)) (5 (extract made 2)))
                              cs))))))))
;; Each of `cs`, last first, made in order.
(define c-make-copies (->* ((listof c-copy-at @k)) unit)
  (lambda (cs) (if (null? cs) #u (begin (c-make-copies (cdr cs)) (c-make-copy (car cs)))))))))
