;;; Register code for a lambda, in FX-26 (PLAN.md 13h′ (e)): what the Rust
;;; compiler's `cellular/regcode.rs` makes, instruction for instruction, as
;;; the lambda's word's twin: the MacScheme machine's instructions
;;; (`layout::regcode`, the `rop-` numbers), made from the same trees.
;;;
;;; A leaf (a procedure that neither calls nor calls out, loops aside, and
;;; plain calls in tail position, made by moving the arguments into place:
;;; `r-leaf-tail-call`) keeps
;;; its parameters, its `let`s and its temporaries in registers; any other
;;; keeps its parameters and `let`s in a frame made on entry, since a call or
;;; a call-out may collect, and then only the frame holds values. What this
;;; compiler does not do, it declines, and the lambda keeps its stack code
;;; alone: it notes that it declined (`r-declined`) and goes on, making
;;; nothing anyone keeps, where the Rust compiler returns `None`.
;;;
;;; The twin phase calls it (`compile-twins.fx`), after a form's words; it
;;; calls no stack compiler.

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
(let* ((regcode-types (load-module "fx26:regcode-types.fx"))
       (compile-types (load-module "fx26:compile-types.fx"))
       (parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p)))
       (check-resolve-types (load-module "fx26:check-resolve-types.fx"))
       (compile-exps-types (load-module "fx26:compile-exps-types.fx"))
       (compile-state-types (load-module "fx26:compile-state-types.fx"))
       (compile-lift-types (load-module "fx26:compile-lift-types.fx"))
       (compile-plan-types (load-module "fx26:compile-plan-types.fx"))
       (table-types (load-module "fx26:table-types.fx"))
       (layout-types (load-module "fx26:layout-types.fx"))
       (standard-types (load-module "fx26:standard-types.fx"))
       (eager-reader-types ((proj (load-module "fx26:eager-reader-types.fx") @s @e @m @c))))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((compile (select compile-types compile-sig))
           (compile-exps (select compile-exps-types compile-exps-sig))
           (compile-lift (select compile-lift-types compile-lift-sig))
           (compile-plan (select compile-plan-types compile-plan-sig))
           (check-resolve (select check-resolve-types check-resolve-sig))
           (tables (select table-types tables-sig))
           (layout (select layout-types layout-sig))
           (standard (select standard-types standard-sig))
           (compile-state (select compile-state-types compile-state-sig)))
    (module
(import eager-reader-types atom lst dotted vec)
(import regcode-types r-cell r-label r-branch r-brancht r-frame r-guard-to r-pos rc-int rc-bool
        rc-char rc-nil rc-data rc-sym rc-pair rc-quoted rl-reg rl-slot rl-free rl-global rl-loop
        rl-pending
        rl-const rl-join rl-lifted rl-test a-e a-v a-thunk a-slot a-lexical a-name a-as-is s-op2
        s-op1 s-op2imm s-field s-prim s-pure s-cellular s-identity s-set s-special s-apply s-list
        s-none
        (type bools wcells rints rthis ritem ritems rconst rconsts r-const-global r-const-list
              r-const-list-table r-member-const r-module-const r-members-at rloc rlocs renv rarg
              rargs rstd rgen rmove rmoves rlate rleaf rtest)
        (effect rreads rscans rbuilds emits rcompiles))
;; The types it uses of the files before it.
(hide (include compile-types) (include parser-types) (include check-resolve-types))
;; What it uses of the modules it is given: all of each, hidden.
(hide (include compile) (include compile-state) (include compile-lift) (include compile-plan)
      (include check-resolve) (include tables) (include layout) (include standard))

(define r-const-globals (ref r-const-list @k) (new nil))
(define r-const-lists (ref r-const-list-table @k) (new (make-table symbol-hash symbol=?)))
(define r-module-consts (ref (listof r-module-const @k) @k) (new nil))
(define r-consts-now (ref r-const-list @k) (new nil))
;; Global `g`'s constant in `cs`, in a list; none if it has none.
(define r-const-in (->* (r-const-list wglobal) rconsts)
  (lambda (cs g)
    (cond ((null? cs) nil)
          ((wglobal=? (car (car cs)) g) (the rconsts (cons (cdr (car cs)) nil)))
          (else (r-const-in (cdr cs) g)))))
(define r-module-consts-of (->* ((listof r-module-const @k) wglobal) r-members-at)
  (lambda (ms g)
    (cond ((null? ms) nil)
          ((wglobal=? (car (car ms)) g) (the r-members-at (cons (cdr (car ms)) nil)))
          (else (r-module-consts-of (cdr ms) g)))))
;; Member `f`'s literal of `cs`, in a list; none if it is not one.
(define r-member-in (->* ((listof r-member-const @k) symbol) rconsts)
  (lambda (cs f)
    (cond ((null? cs) nil)
          ((symbol=? (car (car cs)) f) (the rconsts (cons (cdr (car cs)) nil)))
          (else (r-member-in (cdr cs) f)))))
;; Member `f`'s literal of the module global `g` holds, in a list; none if
;; it has none.
(define r-member-const (->* (wglobal symbol) rconsts)
  (lambda (g f)
    (let ((cs (r-module-consts-of (get r-module-consts) g)))
      (if (null? cs) nil (r-member-in (car cs) f)))))

;; Whether the register code being made has been declined.
(define r-declined (ref bool @k) (new #f))
(define r-decline (->* () unit)
  (lambda () (set r-declined #t)))

(define r-emit (->* (rgen ritem) unit)
  (lambda (g i) (let ((items (extract g items))) (set items (cons i (get items))))))
(define r-op0 (->* (rgen int) unit)
  (lambda (g op) (r-emit g (r-cell (wcell-int op)))))
(define r-op1 (->* (rgen int wcell) unit)
  (lambda (g op x) (begin (r-op0 g op) (r-emit g (r-cell x)))))
(define r-op2 (->* (rgen int wcell wcell) unit)
  (lambda (g op x y) (begin (r-op1 g op x) (r-emit g (r-cell y)))))
(define r-opn (->* (rgen int int) unit)
  (lambda (g op n) (r-op1 g op (wcell-int n))))
(define r-opnn (->* (rgen int int int) unit)
  (lambda (g op n m) (r-op2 g op (wcell-int n) (wcell-int m))))
;; RESULT := a closure of word `w` over REG1…REGn (`lambda`), made on a
;; cellular machine as the stack code's are (`c-closure-routine`).
(define r-lambda-op (->* (rgen wcell int) unit)
  (lambda (g w n)
    (begin (r-op2 g rop-lambda w (wcell-int n))
           (r-emit g (r-cell (wcell-int (c-closure-routine)))))))
;; RESULT := the closure in RESULT, made by `lambda` for a patch: in a
;; program whose convention is native, the cellular closure its adapter
;; calls (`%fx26-adapted`; natively, nothing).
(define r-adapted (->* (rgen) unit)
  (lambda (g)
    (if (get c-native-program)
        (r-op1 g rop-prim1 (wcell-int (runtime-primitive "%fx26-adapted")))
        #u)))
(define r-new-label (->* (rgen) int)
  (lambda (g) (let* ((l (extract g labels)) (n (get l))) (begin (set l (+ n 1)) n))))
(define r-reg (->* (rgen) int)
  (lambda (g)
    (let* ((r (extract g nreg)) (n (+ (get r) 1)))
      (begin (set r n) (if (> n register-regs) (r-decline) #u) n))))
(define r-slot (->* (rgen) int)
  (lambda (g)
    (let* ((s (extract g nslot)) (n (get s)) (m (extract g mslot)))
      (begin (set s (+ n 1)) (if (> (+ n 1) (get m)) (set m (+ n 1)) #u) n))))
;; Pop the frame, if there is one, before leaving.
(define r-leave (->* (rgen) unit)
  (lambda (g) (if (extract g leaf) #u (begin (r-op0 g rop-pop) (r-emit g (r-frame))))))
(define r-done (->* (rgen bool) unit)
  (lambda (g tail) (if tail (begin (r-leave g) (r-op0 g rop-return)) #u)))

(define r-reverse (->* (ritems ritems) ritems)
  (lambda (xs acc) (if (null? xs) acc (r-reverse (cdr xs) (cons (car xs) acc)))))
(define r-size (->* (ritem) int)
  (lambda (i)
    (tagcase i
      (r-cell (x) 1)
      (r-label (n) 0)
      (r-branch (f n) 2)
      (r-brancht (n) 2)
      (r-frame () 1)
      (r-guard-to (c w n) 4)
      (r-pos (p) 0))))
;; Where each expression's code starts in the cells `r-assemble` last made,
;; as `Gen::places`: at each cell where the place changes, its index and the
;; place, flat.
(define r-placed (ref rints @k) (new nil))
(define r-rev-ints (->* (rints rints) rints)
  (lambda (xs acc) (if (null? xs) acc (r-rev-ints (cdr xs) (cons (car xs) acc)))))
;; Each label's cell placed, from the items oldest first, `pos` the cell
;; reached; and the places (`r-placed`), `cur` the place there, `last` the
;; one last noted (-2 for none), `acc` those noted, newest first. The end.
(define r-place (->* (ritems (arrayof int @k) int int int rints) int)
  (lambda (xs at pos cur last acc)
    (if (null? xs)
        (begin (set r-placed (r-rev-ints acc nil)) pos)
        (let ((n (r-size (car xs))))
          (tagcase (car xs)
            (r-label (l) (begin (array-set! at l pos) (r-place (cdr xs) at pos cur last acc)))
            (r-pos (p) (r-place (cdr xs) at pos p last acc))
            (else x
              (if (and (> n 0) (not (= cur last)))
                  (r-place (cdr xs) at (+ pos n) cur cur (cons cur (cons pos acc)))
                  (r-place (cdr xs) at (+ pos n) cur last acc))))))))
;; The offset to label `n`, placed at `at`, from the cell after an item of
;; `size` cells at `pos`, as a cell.
(define r-offset (->* ((arrayof int @k) int int int) wcell)
  (lambda (at n pos size) (wcell-int (- (array-ref at n) (+ pos size)))))
;; Item `i`'s cells, at `pos`, onto `acc`: a branch's offset resolved, the
;; frame's size in place.
(define r-item-cells (->* (ritem (arrayof int @k) int int wcells) wcells)
  (lambda (i at pos frame acc)
    (tagcase i
      (r-cell (x) (cons x acc))
      (r-label (n) acc)
      (r-pos (p) acc)
      (r-frame () (cons (wcell-int frame) acc))
      (r-branch (f n)
        (cons (wcell-int (if f rop-branchf rop-branch)) (cons (r-offset at n pos 2) acc)))
      (r-brancht (n) (cons (wcell-int rop-brancht) (cons (r-offset at n pos 2) acc)))
      (r-guard-to (c w n)
        (cons (wcell-int rop-global-guard) (cons c (cons w (cons (r-offset at n pos 4) acc))))))))
;; The cells, branches resolved (an offset counts from the cell after it),
;; and the frame's size in place: from the items newest first, each ending
;; at `end`, onto those after it, in a loop, however long the code.
(define r-cells (->* (ritems (arrayof int @k) int int wcells) wcells)
  (lambda (xs at end frame acc)
    (if (null? xs)
        acc
        (let ((pos (- end (r-size (car xs)))))
          (r-cells (cdr xs) at pos frame (r-item-cells (car xs) at pos frame acc))))))
(define r-assemble (->* (rgen) wcells)
  (lambda (g)
    (let* ((items (get (extract g items)))
           (at (the (arrayof int @k) (make-array (+ 1 (get (extract g labels))) 0)))
           (end (r-place (r-reverse items nil) at 0 -1 -2 nil)))
      (r-cells items at end (get (extract g mslot)) nil))))

;; The place of the expression whose code is being made (`exp-start`), -1
;; for none: marked among the items where it changes (`r-pos`), for a
;; debugger's lines; as the Rust compiler's `Gen::at`.
(define r-at (ref int @k) (new -1))
;; Whether `x` is a variable or a constant, whose code is its parent's: its
;; place not marked.
(define r-leaf? (->* (exp) bool)
  (lambda (x)
    (tagcase x
      (e-var (n a b abk abkr) #t) (e-int (n a b abk abkr) #t) (e-bool (v a b abk abkr) #t)
      (e-char (v a b abk abkr) #t) (e-str (s a b abk abkr) #t) (e-float (v a b abk abkr) #t)
      (e-sym (s a b abk abkr) #t) (e-quote (s a b abk abkr) #t) (e-unit (a b abk abkr) #t)
      (else y #f))))
;; `x`'s code to come: its place marked, unless it is the one already, or
;; `x` a leaf; the place before, for `r-leave-place!`.
(define r-enter-place! (->* (rgen exp) int)
  (lambda (g x)
    (let ((outer (get r-at)))
      (if (r-leaf? x)
          outer
          (let ((here (r-place-of (exp-start x))))
            (begin (if (= here outer) #u (begin (set r-at here) (r-emit g (r-pos here))))
                   outer))))))

;;; ------------------------------------------------------------- provenance

;; Where code a macro made comes from, as the Rust compiler's `place_of`
;; records it (`docs/research/macro-provenance.md`): a part a template made
;; has a key of the expander's for its place (`macros-procedural.fx`'s
;; `source-key`, from `source-base`), and its code is placed at the id of
;; its provenance, its template's place, then each expansion's use site,
;; out (`provenance-id`). What the expander keeps of each key and each
;; expansion is in its own region, so the conductor copies what this needs
;; here as each parse ends (`r-key-given!`, `r-use-given!`): a key's
;; template place and expansion, by its number; an expansion's use site,
;; by its number (0, none).
(define r-source-base int 1125899906842624)
(define r-key-places (ref (arrayof int @k) @k) (new (make-array 64 0)))
(define r-key-mades (ref (arrayof int @k) @k) (new (make-array 64 0)))
(define r-nkeys (ref int @k) (new 0))
(define r-uses (ref (arrayof int @k) @k) (new (make-array 64 0)))
(define r-nuses (ref int @k) (new 1))
;; How many keys, and expansions, have been given (the next one's number).
(define r-keys-known (->* () int) (lambda () (get r-nkeys)))
(define r-uses-known (->* () int) (lambda () (get r-nuses)))
;; Key number `i`'s template place `p` and expansion `made`, the next.
(define r-key-given! (->* (int int) unit)
  (lambda (p made)
    (let ((i (get r-nkeys)))
      (begin
        (if (= i (array-length (get r-key-places)))
            (begin (set r-key-places (r-ints-grown (get r-key-places)))
                   (set r-key-mades (r-ints-grown (get r-key-mades))))
            #u)
        (array-set! (get r-key-places) i p)
        (array-set! (get r-key-mades) i made)
        (set r-nkeys (+ i 1))))))
;; Expansion number `n`'s use site `at` (its numbers given in order, each
;; the next).
(define r-use-given! (->* (int int) unit)
  (lambda (n at)
    (begin
      (if (>= n (array-length (get r-uses))) (set r-uses (r-ints-grown (get r-uses))) #u)
      (array-set! (get r-uses) n at)
      (set r-nuses (+ n 1)))))
(define r-ints-grown (->* ((arrayof int @k)) (arrayof int @k))
  (lambda (a)
    (let ((b (the (arrayof int @k) (make-array (* 2 (array-length a)) 0))))
      (letrec ((copied (subr (maxeff (read @k) (write @k) spin) (int) unit)
                       (lambda (i)
                         (if (= i (array-length a))
                             #u
                             (begin (array-set! b i (array-ref a i)) (copied (+ i 1)))))))
        (begin (copied 0) b)))))
;; Whether place `p` is a key given.
(define r-key? (->* (int) bool)
  (lambda (p) (and (>= p r-source-base) (< p (+ r-source-base (get r-nkeys))))))
;; Place `p` as code records it: a key, its provenance's id; else itself.
(define r-place-of (->* (int) int)
  (lambda (p) (if (r-key? p) (provenance-id (r-chain p)) p)))
;; Key `k`'s provenance: its template place (a key's itself, if a template
;; wrote the template: what that one's has), then its expansion's use
;; site's, out.
(define r-chain (->* (int) rints)
  (lambda (k)
    (let ((i (- k r-source-base)))
      (cons (r-written (array-ref (get r-key-places) i))
            (r-uses-of (array-ref (get r-key-mades) i))))))
(define r-written (->* (int) int)
  (lambda (p)
    (if (r-key? p) (r-written (array-ref (get r-key-places) (- p r-source-base))) p)))
(define r-uses-of (->* (int) rints)
  (lambda (made)
    (if (or (<= made 0) (>= made (get r-nuses)))
        nil
        (let ((at (array-ref (get r-uses) made)))
          (if (r-key? at) (r-chain at) (cons at nil))))))
;; `x`'s code made: the place before it marked again, if it changed.
(define r-leave-place! (->* (rgen int) unit)
  (lambda (g outer)
    (if (= (get r-at) outer) #u (begin (set r-at outer) (r-emit g (r-pos outer))))))
;;; ------------------------------------------------------------- variables

;; Where global `n` is, in a list; none if it is no global.
(define r-global-loc (->* (symbol) rlocs)
  (lambda (n)
    (let ((l (c-where (the cenv nil) n)))
      (if (null? l)
          nil
          (tagcase (car l)
            ;; A constant a fast version folds (`r-fast-code`).
            (at-global (g)
              (let ((k (r-const-in (get r-consts-now) g)))
                (the rlocs (cons (if (null? k) (rl-global g) (rl-const (car k))) nil))))
            (else y nil))))))
(define r-where (->* (renv symbol) rlocs)
  (lambda (env n)
    (cond ((null? env) (r-global-loc n))
          ((symbol=? (car (car env)) n) (the rlocs (cons (cdr (car env)) nil)))
          (else (r-where (cdr env) n)))))
;; `env` with `n` at `l`.
(define r-bind (->* (symbol rloc renv) renv)
  (lambda (n l env) (the renv (cons (cons n l) env))))
;; Where the variable `f` is, in a list; none if `f` is no variable, or
;; not bound.
(define r-var-loc (->* (renv exp) rlocs)
  (lambda (env f) (tagcase f (e-var (n a b abk abkr) (r-where env n)) (else y nil))))
;; The same, if `f` is not converted either.
(define r-plain-var-loc (->* (renv exp) rlocs)
  (lambda (env f) (if (c-changed? f) nil (r-var-loc env f))))
;; The global the variable `f` is, in a list; none if it is no global.
(define r-var-global (->* (renv exp) (listof wglobal @k))
  (lambda (env f)
    (let ((l (r-var-loc env f)))
      (if (null? l)
          nil
          (tagcase (car l) (rl-global (c) (the (listof wglobal @k) (cons c nil))) (else y nil))))))

;; A let-bound name in the cellular environment: a local, captured as such.
(define r-local (->* (cenv symbol) cenv)
  (lambda (te n) (the cenv (cons (cons n (at-slot -1)) te))))

;; Whether `x` needs no register code of its own to be had: a constant, or
;; a variable not named as a standard operation is (which may be one made a
;; value, a closure); and not converted.
(define r-simple? (->* (exp) bool)
  (lambda (x)
    (and (not (c-changed? x))
         (tagcase x
           (e-var (n a b abk abkr) (not (c-has-standard-value? (§symbol->string n))))
           (e-int (n a b abk abkr) #t) (e-bool (v a b abk abkr) #t) (e-char (v a b abk abkr) #t)
           (e-sym (v a b abk abkr) #t) (e-unit (a b abk abkr) #t) (e-str (v a b abk abkr) #t)
           (e-float (v a b abk abkr) #t) (e-quote (v a b abk abkr) #t)
           (else y #f)))))

;; A constant's cell.
(define r-const-cell (->* (rconst) wcell)
  (lambda (c)
    (tagcase c
      (rc-int (n) (wcell-int n))
      (rc-bool (v) (wcell-bool v))
      (rc-char (v) (wcell-char v))
      (rc-nil () (wcell-nil))
      (rc-data (w) w)
      (rc-sym (s) (wcell-symbol s))
      (rc-pair (a d) (wcell-pair (r-const-cell a) (r-const-cell d)))
      (rc-quoted (w s) w))))
;; What quoted datum `s` is made of, as constants: a list's pairs, each
;; integer, symbol, boolean, character and `()`; any other part its datum's
;; cell (`rc-quoted`).
(define r-quoted-shape (->* (syn) rconst)
  (lambda (s)
    (letrec ((items (->* ((listof syn acyclic) rconst) rconst)
                      (lambda (xs tail)
                        (if (null? xs)
                            tail
                            (rc-pair (r-quoted-shape (car xs)) (items (cdr xs) tail))))))
      (tagcase s
        (atom (d a b k)
          (cond ((datum-int? d) (rc-int d)) ((symbol? d) (rc-sym d)) ((bool? d) (rc-bool d))
                ((char? d) (rc-char d)) (else (rc-data (wcell-datum d)))))
        (lst (xs d a b k) (items xs (rc-nil)))
        (dotted (xs tail d a b k) (items xs (r-quoted-shape tail)))
        (vec (xs d a b k) (rc-data (wcell-datum d)))))))
;; Constants' cells, in order.
(define r-const-cells (->* (rconsts) wcells)
  (lambda (cs) (if (null? cs) nil (cons (r-const-cell (car cs)) (r-const-cells (cdr cs))))))
;; Constant `c`, known: in a list of one.
(define r-known-as (->* (rconst) rconsts)
  (lambda (c) (the rconsts (cons c nil))))
;; Whether a constant is #f.
(define r-const-false? (->* (rconst) bool)
  (lambda (c) (tagcase c (rc-bool (v) (not v)) (else y #f))))
;; Whether integer `n` is under 2^30 in size.
(define r-small? (->* (int) bool)
  (lambda (n) (and (< n 1073741824) (> n -1073741824))))
;; An integer under 2^30 in size, in a list, if `c` is one.
(define r-const-small (->* (rconst) (listof int @k))
  (lambda (c)
    (tagcase c
      (rc-int (n) (if (r-small? n) (the (listof int @k) (cons n nil)) nil))
      (else y nil))))
;; Whether constant `c` (in a list) is `when` (true: anything but #f).
(define r-holds? (->* (rconsts bool) bool)
  (lambda (c when) (if (r-const-false? (car c)) (not when) when)))

(define r-this-name? (->* (rthis symbol int) bool)
  (lambda (this n nargs)
    (and (not (null? this))
         (let ((t (car this)))
           (and (symbol=? n (extract t 1)) (= (+ (extract t 4) nargs) (extract t 3)))))))
;; How many of the running procedure's parameters, first, a lifting added.
(define r-this-added (->* (rgen) int)
  (lambda (g) (let ((this (extract g this))) (if (null? this) 0 (extract (car this) 4)))))
;; The members' `c-lifts` indices, in a list of one, if the `letrec` at
;; `a`–`b` was lifted by its stack code (`c-lift`); none if not, or if it
;; is in a body inlined or specialized here, which another program's text
;; may have spans in common with.
(define r-lifted (->* (int int int int) (listof (listof int @k) @k))
  (lambda (a b abk abkr)
    (if (and (null? (get c-inlining)) (null? (get c-spec-now)))
        (table-ref (get c-lifted) (c-span-key a b abk abkr) (the (listof (listof int @k) @k) nil))
        nil)))
;; `bs`' names bound to the lifted procedures `ks`, onto `env`.
(define r-bind-lifted (->* (exp-letrec-bs (listof int @k) renv) renv)
  (lambda (bs ks env)
    (if (null? bs)
        env
        (r-bind-lifted (cdr bs) (cdr ks) (r-bind (extract (car bs) 1) (rl-lifted (car ks)) env)))))
;; The index in `c-lifts` of the procedure `f` names, if a lifted one; else -1.
(define r-lifted-at (->* (renv exp) int)
  (lambda (env f)
    (let ((l (r-var-loc env f)))
      (if (null? l) -1 (tagcase (car l) (rl-lifted (k) k) (else y -1))))))
;; `names` as arguments, their values wherever they are, then `rest`.
(define r-name-args (->* (syms rargs) rargs)
  (lambda (names rest)
    (if (null? names) rest (the rargs (cons (a-name (car names)) (r-name-args (cdr names) rest))))))
;; Whether a move of `ms` but the `k`th reads register `d`.
(define r-read-by-other? (->* (rmoves int int int) bool)
  (lambda (ms d k i)
    (cond ((null? ms) #f)
          ((and (not (= i k)) (= (car (car ms)) d)) #t)
          (else (r-read-by-other? (cdr ms) d k (+ i 1))))))
;; The index of the first move of `ms` (from the `k`th of `all`) whose
;; destination no other move reads; -1 if none.
(define r-free-move (->* (rmoves rmoves int) int)
  (lambda (all ms k)
    (cond ((null? ms) -1)
          ((r-read-by-other? all (cdr (car ms)) k 0) (r-free-move all (cdr ms) (+ k 1)))
          (else k))))
(define r-nth-move (->* (rmoves int) rmove)
  (lambda (ms k) (if (= k 0) (car ms) (r-nth-move (cdr ms) (- k 1)))))
(define r-drop-move (->* (rmoves int int) rmoves)
  (lambda (ms k i)
    (cond ((null? ms) nil)
          ((= i k) (cdr ms))
          (else (cons (car ms) (r-drop-move (cdr ms) k (+ i 1)))))))
;; `ms`, those reading register `d` reading RESULT instead.
(define r-reread (->* (rmoves int) rmoves)
  (lambda (ms d)
    (if (null? ms)
        nil
        (let ((m (car ms)))
          (cons (if (= (car m) d) (the rmove (cons 0 (cdr m))) m) (r-reread (cdr ms) d))))))
;; Move `m` made: its source register, or RESULT, into its destination.
(define r-move (->* (rgen rmove) unit)
  (lambda (g m)
    (if (= (car m) 0) (r-opn g rop-setreg (cdr m)) (r-opnn g rop-movereg (car m) (cdr m)))))
;; Register moves made so that none overwrites what another has yet to
;; read, as the Rust compiler's `r_par_moves`: the first whose destination
;; no other reads, in order; else, the rest a cycle, the first's
;; destination kept in RESULT, and read from there.
(define r-par-moves (->* (rgen rmoves) unit)
  (lambda (g ms)
    (if (null? ms)
        #u
        (let ((k (r-free-move ms ms 0)))
          (if (>= k 0)
              (begin (r-move g (r-nth-move ms k))
                     (r-par-moves g (r-drop-move ms k 0)))
              (let ((d (cdr (car ms))))
                (begin (r-opn g rop-reg d) (r-par-moves g (r-reread ms d)))))))))
;; The moves of each free value of `fv` (from the `j`th) in a register into
;; REGj+1, where it is not there already.
(define r-reg-moves (->* (syms renv int) rmoves)
  (lambda (fv env j)
    (if (null? fv)
        nil
        (let ((l (r-where env (car fv))) (rest (r-reg-moves (cdr fv) env (+ j 1))))
          (if (null? l)
              rest
              (tagcase (car l)
                (rl-reg (r) (if (= r (+ j 1)) rest (cons (the rmove (cons r (+ j 1))) rest)))
                (else y rest)))))))

;; A leaf's tail call's arguments, sorted.
(define r-rleaf (->* (rmoves rlate) rleaf)
  (lambda (ms late) (product (moves ms) (late late))))
;; `rest` with the move of `s` to REGk first, or the simple argument `a`.
(define r-leaf-move (->* (rleaf int int) rleaf)
  (lambda (rest s k)
    (let ((m (the rmove (cons s k)))) (r-rleaf (cons m (extract rest moves)) (extract rest late)))))
(define r-leaf-late (->* (rleaf int exp) rleaf)
  (lambda (rest k a) (r-rleaf (extract rest moves) (cons (cons k a) (extract rest late)))))
;; The register `l` is, or 0 if it is none.
(define r-reg-of (->* (rlocs) int)
  (lambda (l) (if (null? l) 0 (tagcase (car l) (rl-reg (r) r) (else y 0)))))
;; Whether register moves form a cycle: some left when every move whose
;; destination no other reads is taken away. As `r_moves_cycle`.
(define r-moves-cycle? (->* (rmoves) bool)
  (lambda (ms)
    (and (not (null? ms))
         (let ((k (r-free-move ms ms 0)))
           (or (< k 0) (r-moves-cycle? (r-drop-move ms k 0)))))))
;; Whether a move of `ms`, or a simple argument of `late`, writes REGk.
(define r-written? (->* (int rmoves rlate) bool)
  (lambda (k ms late)
    (cond ((not (null? ms)) (or (= (cdr (car ms)) k) (r-written? k (cdr ms) late)))
          ((null? late) #f)
          (else (or (= (car (car late)) k) (r-written? k ms (cdr late)))))))
;; `ms` with the move of `s` to `d` last.
(define r-moves-snoc (->* (rmoves int int) rmoves)
  (lambda (ms s d)
    (if (null? ms)
        (the rmoves (cons (the rmove (cons s d)) nil))
        (cons (car ms) (r-moves-snoc (cdr ms) s d)))))

;; Whether `f` is the procedure running, called with its arity: its own
;; name, still bound where the procedure knows itself to be.
(define r-self-known? (->* (rgen exp int cenv) bool)
  (lambda (g f nargs te)
    (tagcase f
      (e-var (n a b abk abkr)
        (and (r-this-name? (extract g this) n nargs)
             (let ((l (c-find te n)) (at (extract (car (extract g this)) 2)))
               (and (not (null? l)) (c-this-loc? (car l) at)))))
      (else y #f))))

;;; ------------------------------------------------------ standard names

;; Whether runtime primitive `name` never collects (`fixpt_runtime::never_collects`): FX-26's
;; `*`, `quotient`, `remainder` and `modulo`, the fixed-width integers' and floats' operations,
;; and a flat array's element and length, a blobref's read, owner, offset, step, fit and length
;; and a flat sum's tag (`TODO.md` §77), and an eqtable's operations of one or two, which
;; register code calls with its values in registers.
(define r-never-collects? (->* (string) bool)
  (lambda (name)
    (case name
      (("%fx26-mul" "%fx26-quotient" "modulo" "%fx26-arithmetic-shift" "%bloblet-fields"
        "%fx26-string->f64" "%fx26-remainder"
        "%fx26-flatarray-ref"
        "%fx26-flatarray-length" "char->integer" "integer->char" "string-length" "string-ref"
        "%string-hash" "%symbol-hash" "%fx26-string-compare" "%fx26-symbol-compare"
        "%fx26-string<?" "%fx26-string<=?" "%fx26-string>?" "%fx26-string>=?"
        "%fx26-char<?" "%fx26-char<=?" "%fx26-char>?" "%fx26-char>=?"
        "null?" "pair?" "exact-integer?" "char?" "boolean?" "string?" "symbol?" "%fx26-procedure?"
        "%fx26-array?" "%fx26-f32?" "%fx26-box?" "%fx26-sum?" "%fx26-product?"
        "%fx26-keyword?" "%fx26-keyword->symbol"
        "%fx26-suffix-ref-get" "%suffix-ref-owner" "%suffix-ref-offset" "%suffix-ref+"
        "%suffix-ref" "%fx26-flat-tag" "%fx26-flat-no-arm" "bytevector-length" "bytevector-u8-ref"
        "%fx26-suffix-ref-length" "%fx26-suffix-fits"
        ;; UTF-8 text looked at (`TODO.md` §306), as `never_collects` has it.
        "%fx26-unit?" "%fx26-utf8?" "%fx26-utf8-length" "%fx26-utf8-byte-length" "%fx26-utf8-ref"
        "%fx26-utf8-next" "%fx26-utf8=?"
        ;; Views read (`TODO.md` §310).
        "%fx26-bytes-length" "%fx26-bytes-u8-ref" "%fx26-bytes=?" "%fx26-str-length"
        "%fx26-str-ref" "%fx26-str=?" "%fx26-str<?"
        ;; Two data compared, or two values as keys (`TODO.md` §321, §322).
        "%fx26-equal?" "%fx26-eqv-by?")
       #t)
      (else (or (r-eqtable-quick? name) (r-fixed-width-op? name))))))
;; Runtime primitive `name` as a call-out, when it is one and `n` = `k`; in line, if it never
;; collects and takes one or two.
(define r-prim-std (->* (string int int) rstd)
  (lambda (name n k)
    (let ((p (runtime-primitive name)))
      (cond ((not (and (>= p 0) (= n k))) (s-none))
            ((and (<= n 2) (r-never-collects? name)) (s-pure p))
            (else (s-prim p))))))

;; Whether `name` is an equality `op2 eq` does (`std-eq-name?`).
(define r-eq-name? (->* (string) bool) (lambda (name) (std-eq-name? name)))
;; Whether `name` makes a box: a prompt tag (an escape-only one too) or a mark key.
(define r-box-name? (->* (string) bool)
  (lambda (name)
    (or (or (string=? name "make-continuation-prompt-tag") (string=? name "make-escape-tag"))
        (string=? name "make-continuation-mark-key"))))
;; Whether `name` is a runtime primitive of that name to the cellular
;; compiler, one register code calls out to as well.
(define r-prim-name? (->* (string) bool)
  (lambda (name)
    (or (string=? name "modulo")
        (string=? name "char->integer") (string=? name "integer->char")
        (string=? name "string-append") (string=? name "string-length")
        (string=? name "string-ref") (string=? name "substring")
        (string=? name "string=?") (string=? name "string->symbol")
        (string=? name "symbol->string"))))
;; Whether `name` is `+` or `-`.
(define r-add-name? (->* (string) bool)
  (lambda (name) (or (string=? name "+") (string=? name "-"))))

;; Whether `name`, applied to `n` arguments, is a standard operation register
;; code does, and how: as the Rust compiler's `r_standard`, whose last case
;; is what the cellular compiler does with one runtime primitive.
(define r-standard (->* (string int) rstd)
  (lambda (name n)
    (let ((is (lambda ((s string) (k int)) (and (string=? name s) (= n k)))))
      (cond ((is "+" 2) (s-op2 routine-int-add #f #f))
            ((is "-" 2) (s-op2 routine-int-sub #f #f))
            ((is "<" 2) (s-op2 routine-int-less #f #f))
            ((is ">" 2) (s-op2 routine-int-less #t #f))
            ((is "<=" 2) (s-op2 routine-int-less #t #t))
            ((is ">=" 2) (s-op2 routine-int-less #f #t))
            ((is "=" 2) (s-op2 routine-int-eq #f #f))
            ((and (r-eq-name? name) (= n 2)) (s-op2 routine-eq #f #f))
            ((is "not" 1) (s-op2imm routine-eq (wcell-bool #f)))
            ((is "null?" 1) (s-op2imm routine-eq (wcell-nil)))
            ((is "car" 1) (s-op1 routine-pair-car))
            ((is "cdr" 1) (s-op1 routine-pair-cdr))
            ((is "get" 1) (s-field 2))
            ((is "cons" 2) (s-cellular routine-cons))
            ((is "set" 2) (s-set))
            ((or (is "abort-current-continuation" 2) (is "escape" 2)) (s-cellular routine-abort))
            ((is "call-with-composable-continuation" 2) (s-cellular (c-capture-routine #f)))
            ((is "call-with-oneshot-continuation" 2) (s-cellular (c-one-shot-routine)))
            ((is "cwcc" 1) (s-cellular (c-capture-routine #t)))
            ((is "with-mark" 3) (s-cellular routine-withmark))
            ((is "first-mark" 2) (s-cellular routine-firstmark))
            ((is "current-marks" 1) (s-cellular routine-currentmarks))
            ((is "marks-of" 2) (s-cellular routine-marksof))
            ((is "array-ref" 2) (s-special "array-ref"))
            ((is "array-set!" 3) (s-special "array-set!"))
            ((is "array-length" 1) (s-special "array-length"))
            ((is "make-array" 2) (s-special "make-array"))
            ((is "apply" 2) (s-apply))
            ((string=? name "list") (s-list))
            ((and (r-box-name? name) (= n 0)) (s-special "make-box"))
            ;; What the cellular compiler does as one runtime primitive
            ;; (`c-standard-on`), register code does too.
            ((or (is "set-car!" 2) (is "set-cdr!" 2)) (s-special name))
            ((string=? name "new") (r-prim-std "%make-box" n 1))
            ((string=? name "char->string") (r-prim-std "string" n 1))
            ((r-prim-name? name) (r-prim-std name n n))
            (else
             (let ((p (standard-primitive name)))
               (case p (("%fx26-identity") (if (= n 1) (s-identity) (s-none)))
                       (("") (s-none))
                       (else (r-prim-std p n n)))))))))
;; The operator under the type abstractions, projections, ascriptions and
;; conversions, which compile to nothing: `((proj car @r) xs)` is `car`
;; applied.
(define r-operator (->* (exp) exp)
  (lambda (f)
    (tagcase f
      (e-plambda (d body a b abk abkr) (r-operator body))
      (e-proj (body ds a b abk abkr) (r-operator body))
      (e-the (d body a b abk abkr) (r-operator body))
      (e-convention (cnv body a b abk abkr) (r-operator body))
      (else y y))))
(define r-standard-name (->* (renv exp) string)
  (lambda (env f)
    (tagcase (r-operator f)
      (e-var (n a b abk abkr) (if (null? (r-where env n)) (§symbol->string n) ""))
      (e-with (m body a b abk abkr wrl) (c-fx-name m body))
      (else y ""))))
;; Whether `e` is a `+` or `-` of two.
(define r-adds? (->* (renv exp) bool)
  (lambda (env e)
    (tagcase e
      (e-app (f args a b abk abkr)
        (and (= (c-count-exps args) 2) (r-add-name? (r-standard-name env f))))
      (else y #f))))
(define r-rev-consts (->* (rconsts rconsts) rconsts)
  (lambda (xs acc) (if (null? xs) acc (r-rev-consts (cdr xs) (cons (car xs) acc)))))
(define c-length-consts (->* (rconsts) int)
  (lambda (xs) (if (null? xs) 0 (+ 1 (c-length-consts (cdr xs))))))
;; Whether constant `c` is an integer that fits the fixed-width type `name` converts to
;; (`int->u32`, and so on): then it is its own conversion, the type's value the fixnum.
(define r-fits-fixed? (->* (string rconst) bool)
  (lambda (name c)
    (tagcase c
      (rc-int (n)
        (case name (("int->i8") (and (>= n -128) (<= n 127)))
                   (("int->u8") (and (>= n 0) (<= n 255)))
                   (("int->i32") (and (>= n -2147483648) (<= n 2147483647)))
                   (("int->u32") (and (>= n 0) (<= n 4294967295)))
                   (("int->i64") #t)
                   (("int->u64") (>= n 0))
                   (else #f)))
      (else y #f))))
;; Constant `c`, a quoted one as what it is made of.
(define r-unquoted (->* (rconst) rconst)
  (lambda (c) (tagcase c (rc-quoted (w s) s) (else y c))))
;; Standard operation `name` on constants `vs`, folded, if it is one that
;; folds.
(define r-fold (->* (string rconsts) rconsts)
  (lambda (name vs)
    (let* ((two (and (not (null? vs)) (and (not (null? (cdr vs))) (null? (cdr (cdr vs))))))
           (one (and (not (null? vs)) (null? (cdr vs))))
           (a (if two (r-const-small (car vs)) (the (listof int @k) nil)))
           (b (if two (r-const-small (car (cdr vs))) (the (listof int @k) nil)))
           (ints (and (not (null? a)) (not (null? b))))
           (int (lambda ((n int)) (the rconsts (cons (rc-int n) nil))))
           (bool (lambda ((v bool)) (the rconsts (cons (rc-bool v) nil)))))
      (cond ((and ints (string=? name "+")) (int (+ (car a) (car b))))
            ((and ints (string=? name "-")) (int (- (car a) (car b))))
            ((and ints (string=? name "<")) (bool (< (car a) (car b))))
            ((and ints (string=? name ">")) (bool (> (car a) (car b))))
            ((and ints (string=? name "<=")) (bool (<= (car a) (car b))))
            ((and ints (string=? name ">=")) (bool (>= (car a) (car b))))
            ((and ints (string=? name "=")) (bool (= (car a) (car b))))
            ((and ints (string=? name "*"))
             (let ((p (* (car a) (car b))))
               (if (r-small? p) (int p) nil)))
            ((and one (string=? name "not")) (bool (r-const-false? (car vs))))
            ((and one (string=? name "null?")) (bool (tagcase (car vs) (rc-nil () #t) (else y #f))))
            ;; A constant list is at a region nothing writes: its parts are
            ;; constants too.
            ((and one (string=? name "car"))
             (tagcase (r-unquoted (car vs))
               (rc-pair (x d) (the rconsts (cons x nil))) (else y nil)))
            ((and one (string=? name "cdr"))
             (tagcase (r-unquoted (car vs))
               (rc-pair (x d) (the rconsts (cons d nil))) (else y nil)))
            ((and two (string=? name "char=?"))
             (tagcase (car vs)
               (rc-char (x) (tagcase (car (cdr vs)) (rc-char (y) (bool (char=? x y))) (else z nil)))
               (else z nil)))
            ((and one (r-fits-fixed? name (car vs))) vs)
            (else nil)))))
(define-rec
  ;; `x`'s value, if it is a constant that needs no allocation when it
  ;; runs, as the Rust compiler's `r_const` says: a literal, a name bound to
  ;; one, `nil`, a standard operation on constants folded (`+` and `-` on
  ;; integers under 2^30 in size, which cannot overflow; comparisons; `not`;
  ;; `null?`; `char=?`; `int->u32` and its kin of an integer that fits), or a
  ;; sum or product of constants, made now, once.
  (r-known (->* (renv exp) rconsts)
    (lambda (env x)
      (tagcase x
        (e-int (n a b abk abkr) (r-known-as (rc-int n)))
        (e-bool (v a b abk abkr) (r-known-as (rc-bool v)))
        (e-char (v a b abk abkr) (r-known-as (rc-char v)))
        (e-quote (v a b abk abkr)
          (r-known-as (rc-quoted (c-quoted v a b abk abkr) (r-quoted-shape v))))
        (e-var (n a b abk abkr)
          (let ((l (r-where env n)))
            (if (null? l)
                (if (std-nil-name? (§symbol->string n)) (r-known-as (rc-nil)) nil)
                (tagcase (car l) (rl-const (c) (r-known-as c)) (else y nil)))))
        (e-the (d body a b abk abkr) (r-known env body))
        (e-plambda (d body a b abk abkr) (r-known env body))
        (e-proj (body ds a b abk abkr) (r-known env body))
        (e-sum (t v a b abk abkr)
          (let ((c (r-known env v)))
            (if (null? c) nil (r-known-as (rc-data (wcell-sum t (r-const-cell (car c))))))))
        (e-product (fs a b abk abkr)
          (let ((vs (r-known-fields env fs nil)))
            (if (null? vs) nil (r-known-as (rc-data (wcell-product (r-const-cells (car vs))))))))
        (e-app (f args a b abk abkr)
          (let* ((name (r-standard-name env f))
                 (decided (if (r-test-name? name) (r-known-test env x) (the rconsts nil))))
            (cond
              ((not (null? decided)) decided)
              ((string=? name "") nil)
              (else
                (let ((vs (r-knowns env args nil)))
                  (if (or (null? vs) (not (= (c-length-consts (car vs)) (c-count-exps args))))
                      nil
                      (r-fold name (car vs))))))))
        (else y nil))))
  ;; Test `x`'s value, where an `if` around has decided it (`r-knowing`),
  ;; as a constant: compared with each test decided, by name and operands.
  ;; As the Rust compiler's `r_known_test`.
  (r-known-test (->* (renv exp) rconsts)
    (lambda (env x)
      (if (not (r-tests-in? env))
          nil
          (let ((d (r-test-desc env x)))
            (if (null? d) nil (r-decided env (car d)))))))
  ;; What test `x` is, to know it again: its comparison's name and each
  ;; operand, a place (a register, frame slot or free value) or literal
  ;; constant, in a list; none if it is not such a test.
  (r-test-desc (->* (renv exp) (listof rtest @k))
    (lambda (env x)
      (tagcase x
        (e-app (f args a b abk abkr)
          (let ((name (r-standard-name env f)))
            (if (not (r-test-name? name))
                nil
                (let ((ops (r-test-operands env args)))
                  (if (null? ops) nil (cons (cons name (car ops)) nil))))))
        (else y nil))))
  ;; Each operand's place or constant, in order, in a list; none if one is
  ;; neither.
  (r-test-operands (->* (renv exps) (listof rlocs @k))
    (lambda (env args)
      (if (null? args)
          (cons (the rlocs nil) nil)
          (let ((one (r-test-operand env (car args))) (rest (r-test-operands env (cdr args))))
            (if (or (null? one) (null? rest)) nil (cons (cons (car one) (car rest)) nil))))))
  (r-test-operand (->* (renv exp) rlocs)
    (lambda (env a)
      (let ((k (r-known env a)))
        (if (null? k)
            (let ((l (r-plain-var-loc env a)))
              (if (null? l)
                  nil
                  (tagcase (car l)
                    (rl-reg (i) l) (rl-slot (i) l) (rl-free (i) l)
                    (else y nil))))
            (tagcase (car k)
              (rc-pair (x d) nil)
              (rc-data (w) nil)
              (rc-quoted (w s) nil)
              (else y (cons (rl-const (car k)) nil)))))))
  ;; Each of `es`' constants, in order, onto `acc` reversed, in a list; none
  ;; if one is not a constant.
  (r-knowns (->* (renv exps rconsts) (listof rconsts @k))
    (lambda (env es acc)
      (if (null? es)
          (the (listof rconsts @k) (cons (r-rev-consts acc nil) nil))
          (let ((c (r-known env (car es))))
            (if (null? c) nil (r-knowns env (cdr es) (cons (car c) acc)))))))
  ;; The same for a product's fields.
  (r-known-fields (->* (renv exp-let-bs rconsts) (listof rconsts @k))
    (lambda (env fs acc)
      (if (null? fs)
          (the (listof rconsts @k) (cons (r-rev-consts acc nil) nil))
          (let ((c (r-known env (extract (car fs) 2))))
            (if (null? c) nil (r-known-fields env (cdr fs) (cons (car c) acc))))))))

;; Whether a test an `if` decided is in scope in `env`.
(define r-tests-in? (->* (renv) bool)
  (lambda (env)
    (and (not (null? env))
         (or (tagcase (cdr (car env)) (rl-test (n o v) #t) (else y #f)) (r-tests-in? (cdr env))))))
;; The value of the test `d` describes, if one in `env` is it, the newest.
(define r-decided (->* (renv rtest) rconsts)
  (lambda (env d)
    (if (null? env)
        nil
        (tagcase (cdr (car env))
          (rl-test (n ops v)
            (if (and (string=? n (car d)) (r-same-operands? ops (cdr d)))
                (r-known-as (rc-bool v))
                (r-decided (cdr env) d)))
          (else y (r-decided (cdr env) d))))))
(define r-same-operands? (->* (rlocs rlocs) bool)
  (lambda (xs ys)
    (cond ((null? xs) (null? ys))
          ((null? ys) #f)
          (else (and (r-same-operand? (car xs) (car ys)) (r-same-operands? (cdr xs) (cdr ys)))))))
(define r-same-operand? (->* (rloc rloc) bool)
  (lambda (x y)
    (tagcase x
      (rl-reg (i) (tagcase y (rl-reg (j) (= i j)) (else z #f)))
      (rl-slot (i) (tagcase y (rl-slot (j) (= i j)) (else z #f)))
      (rl-free (i) (tagcase y (rl-free (j) (= i j)) (else z #f)))
      (rl-const (c) (tagcase y (rl-const (d) (r-same-const? c d)) (else z #f)))
      (else z #f))))
(define r-same-const? (->* (rconst rconst) bool)
  (lambda (c d)
    (tagcase c
      (rc-int (n) (tagcase d (rc-int (m) (= n m)) (else z #f)))
      (rc-bool (v) (tagcase d (rc-bool (w) (eq? v w)) (else z #f)))
      (rc-char (v) (tagcase d (rc-char (w) (char=? v w)) (else z #f)))
      (rc-nil () (tagcase d (rc-nil () #t) (else z #f)))
      (rc-sym (v) (tagcase d (rc-sym (w) (symbol=? v w)) (else z #f)))
      (else z #f))))
;; Whether `name` is a comparison a test's key may be of.
(define r-test-name? (->* (string) bool)
  (lambda (name)
    (or (or (or (string=? name "<") (string=? name ">"))
            (or (string=? name "<=") (string=? name ">=")))
        (or (or (string=? name "=") (string=? name "eq?"))
            (or (or (string=? name "symbol=?") (string=? name "char=?"))
                (or (string=? name "null?") (string=? name "pair?")))))))
;; Whether `a` and `b` are the same expression: their identities.
(define r-same-exp? (->* (exp exp) bool)
  (lambda (a b)
    (and (= (exp-kth a) (exp-kth b)) (= (exp-reading a) (exp-reading b)))))
;;; ---------------------------------------------------------------- lists

(define r-count-args (->* (rargs) int)
  (lambda (xs) (if (null? xs) 0 (+ 1 (r-count-args (cdr xs))))))
(define r-exp-args (->* (exps) rargs)
  (lambda (es) (if (null? es) nil (cons (a-e (car es)) (r-exp-args (cdr es))))))
(define r-arg-simple? (->* (rarg) bool)
  (lambda (a) (tagcase a (a-e (x) (r-simple? x)) (a-thunk (b) #f) (a-as-is (x) #f) (else y #t))))
;; The last argument that is not simple, or -1.
(define r-last-hard (->* (rargs int int) int)
  (lambda (xs i found)
    (if (null? xs) found (r-last-hard (cdr xs) (+ i 1) (if (r-arg-simple? (car xs)) found i)))))
(define r-nth-arg (->* (rargs int) rarg)
  (lambda (xs i) (if (= i 0) (car xs) (r-nth-arg (cdr xs) (- i 1)))))
(define r-in-reg? (->* (rlocs) bool)
  (lambda (l) (and (not (null? l)) (tagcase (car l) (rl-reg (r) #t) (else y #f)))))
;; Whether `x` is a variable, not converted, whose value is in a register.
(define r-var-in-reg? (->* (renv exp) bool)
  (lambda (env x) (r-in-reg? (r-plain-var-loc env x))))
;; Whether an argument may wait until its value is needed, as
;; `r-arg-simple?` says; past `register-regs`, a list of the rest is made
;; first, which may collect, so then not one in a register.
(define r-arg-simple-here? (->* (rarg renv bool) bool)
  (lambda (a env many)
    (and (r-arg-simple? a)
         (or (not many)
             (tagcase a
               (a-e (x) (not (r-var-in-reg? env x)))
               (a-name (n) (not (r-in-reg? (r-where env n))))
               (else y #t))))))
;; A lifted procedure's added name's value into RESULT: a value in a place.
(define r-name (->* (rgen symbol renv) unit)
  (lambda (g n env)
    (let ((l (r-where env n)))
      (if (null? l)
          (r-decline)
          (tagcase (car l)
            (rl-slot (s) (r-opn g rop-stack s))
            (rl-reg (r) (r-opn g rop-reg r))
            (rl-free (j) (r-opn g rop-lexical j))
            (rl-const (c) (r-op1 g rop-const (r-const-cell c)))
            (else y (r-decline)))))))
(define r-nth-int (->* ((listof int @k) int) int)
  (lambda (xs i) (if (= i 0) (car xs) (r-nth-int (cdr xs) (- i 1)))))
(define r-nth-exp (->* (exps int) exp)
  (lambda (es i) (if (= i 0) (car es) (r-nth-exp (cdr es) (- i 1))))))))
