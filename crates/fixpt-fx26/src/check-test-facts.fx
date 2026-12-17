;;; The checker, in FX-26: what a test says of sizes, in each branch of an
;;; `if` on a comparison, a `null?` or a length (`sizes.rs`).
;;; Part of the checker, `check-types.fx` first (PLAN.md §11, step 10).

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
(let* ((check-test-facts-types (load-module "fx26:check-test-facts-types.fx"))
       (check-types-types (load-module "fx26:check-types-types.fx"))
       (check-subst-types (load-module "fx26:check-subst-types.fx"))
       (check-infer-types (load-module "fx26:check-infer-types.fx"))
       (check-binders-types (load-module "fx26:check-binders-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx"))
       (check-terminate-types (load-module "fx26:check-terminate-types.fx"))
       (check-sc-graphs-types (load-module "fx26:check-sc-graphs-types.fx"))
       (check-print-types (load-module "fx26:check-print-types.fx"))
       (check-print-parts-types (load-module "fx26:check-print-parts-types.fx"))
       (check-calls-types (load-module "fx26:check-calls-types.fx"))
       (check-logic-types (load-module "fx26:check-logic-types.fx"))
       (check-resolve-types (load-module "fx26:check-resolve-types.fx"))
       (check-subtype-types (load-module "fx26:check-subtype-types.fx"))
       (check-reps-types (load-module "fx26:check-reps-types.fx")))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((check-infer (select check-infer-types check-infer-sig))
           (check-types (select check-types-types check-types-sig))
           (check-env (select check-env-types check-env-sig))
           (check-terminate (select check-terminate-types check-terminate-sig))
           (check-print (select check-print-types check-print-sig))
           (check-calls (select check-calls-types check-calls-sig))
           (check-sc-graphs (select check-sc-graphs-types check-sc-graphs-sig))
           (check-binders (select check-binders-types check-binders-sig))
           (check-print-parts (select check-print-parts-types check-print-parts-sig))
           (check-logic (select check-logic-types check-logic-sig))
           (check-resolve (select check-resolve-types check-resolve-sig))
           ;; Subtyping, and substitution, for where a bound may stand
           ;; (`k-monotone-in?`).
           (check-subtype (select check-subtype-types check-subtype-sig))
           (check-subst (select check-subst-types check-subst-sig))
           ;; Types as reps, for what a `stage` is checked against.
           (check-reps (select check-reps-types check-reps-sig)))
    (module
(hide (include check-test-facts-types) (include check-types-types) (include check-subst-types))
;; The types it uses of the files before it.
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-binders) (include check-types) (include check-env) (include check-sc-graphs)
      (include check-print-parts) (include check-calls) (include check-logic))
(import check-resolve k-at-of k-start k-end)
(import check-subtype k-subtype)
(import check-subst k-subst)
(import check-env-types n-staged n-shown n-eqv-plan)
;; A rep's digest, for the fact that holds it (`n-staged`).
(define readings ((proj (load-module "fx26:readings.fx") @s @e @m @c)))
(define k-rep-digest (->* ((bytevectorof @t)) int)
  (lambda (bytes) ((with readings fold-rep) 0 bytes)))

(define k-branch-facts-of (->* (k-fact-list k-fact-list) k-branch-facts)
  (lambda (yes no) (the k-branch-facts (cons yes no))))
;; The fact `lin ≥ 0`, or `lin = 0`, alone.
(define k-ge-fact (->* (k-size) k-fact-list)
  (lambda (lin) (the k-fact-list (cons (product (1 lin) (2 #f)) nil))))
(define k-eq-fact (->* (k-size) k-fact-list)
  (lambda (lin) (the k-fact-list (cons (product (1 lin) (2 #t)) nil))))
;; `x < y`, as `y - x - 1 ≥ 0`; `x ≤ y`, as `y - x ≥ 0`.
(define k-lt-fact (->* (k-size k-size) k-fact-list)
  (lambda (x y) (k-ge-fact (k-size-plus (k-size-add-scaled y x -1) -1))))
(define k-le-fact (->* (k-size k-size) k-fact-list)
  (lambda (x y) (k-ge-fact (k-size-add-scaled y x -1))))
;; Whether `z` is no size in particular: a plain `nat`'s.
(define k-size-any? (->* (k-size) bool)
  (lambda (z) (tagcase z (sz-finite () #t) (else w #f))))
(define k-one-size (->* (k-size) k-maybe-size) (lambda (z) (the k-maybe-size (cons z nil))))
;; The size of a natural of type `t`, if it is one (none or one).
(define k-nat-ty-size (->* (int) k-maybe-size)
  (lambda (t) (tagcase (k-get (k-resolve t)) (ty-nat (z) (k-one-size z)) (else y nil))))
;; The size an argument is, when a natural literal or a variable of type
;; `(nat s)` (none or one).
(define k-nat-size (->* (kx) k-maybe-size)
  (lambda (x)
    (tagcase x
      (x-const (ty k a b abk abkr) (if (and (= ty k-int) (>= k 0)) (k-one-size (k-size-lit k)) nil))
      (x-var (v a b abk abkr)
        (let ((t (k-lookup v)))
          (if (< t 0) nil (k-nat-ty-size t))))
      ;; A variable's array's length (`TODO.md` §77): its size, where known.
      (x-app (f args a b abk abkr)
        (if (and (string=? (k-std-op f) "array-length") (= (k-length args) 1))
            (tagcase (car args)
              (x-var (v va vb vavbk vavbkr)
                     (let ((t (k-lookup v))) (if (< t 0) nil (k-array-size t))))
              (else y nil))
            nil))
      ;; A variable's flat array's length (`TODO.md` §77): its size, where it
      ;; is one array's, not `finite`.
      (x-bloblet (o i xs a b abk abkr)
        (if (and (symbol=? o 'blobref-length) (= (k-length xs) 1))
            (tagcase (car xs)
              (x-var (v va vb vavbk vavbkr)
                (let ((t (k-lookup v))) (if (< t 0) nil (k-blobref-array-size t))))
              (else y nil))
            nil))
      (else y nil))))
;; The length of an array of type `t`, where it is not `finite` (none or
;; one).
(define k-array-size (->* (int) k-maybe-size)
  (lambda (t)
    (tagcase (k-get (k-resolve t))
      (ty-array (e z r) (tagcase z (sz-finite () nil) (else y (k-one-size z))))
      (else y nil))))
;; Call `op` on `args`, its type and effect `te`, as arrays' lengths say
;; (`Checker::array_sized`): a `make-array` of a natural's length is an
;; array of that length.
(define k-array-sized (->* (string kxs k-te) k-te)
  (lambda (op args te)
    (cond ((and (string=? op "make-array") (= (k-length args) 2)) (k-array-of-length (car args) te))
          ((and (string=? op "rmake-array") (= (k-length args) 3))
           (k-array-of-length (car (cdr args)) te))
          (else te))))
(define k-array-of-length (->* (kx k-te) k-te)
  (lambda (n te)
    (let ((z (k-nat-size n)))
      (if (null? z)
          te
          (tagcase (k-get (k-resolve (extract te 1)))
            (ty-array (e nz r)
              (tagcase nz
                (sz-finite () (k-te (k-ty-new (ty-array e (car z) r)) (extract te 2)))
                (else y te)))
            (else y te))))))
;; `x`, of type and effect `te`, as arrays' lengths say, if a call; of a
;; call, and of `(the t x)`, which keeps a `make-array`'s length. And a
;; call of `native-procedure` (`TODO.md` §97), which makes a native
;; closure: the type stated is of the native convention, or `fx`. And
;; `stage`'s (`k-staged`).
(define k-sized (->* (kx k-te) k-te)
  (lambda (x te)
    (tagcase x
      (x-app (f args a b abk abkr)
        (let ((op (k-std-op f)))
          (cond ((string=? op "native-procedure") (k-made-native te a b))
                ((not (string=? (k-stage-op f) "")) (k-staged (k-stage-op f) args te))
                (else (k-array-sized op args te)))))
      (else y te))))
;; Which of `stage`'s operators `f` is, `(proj %stage E R)` or a session's:
;; `%stage` or `%session-check`; or evidence's, `%reify-effect`,
;; `%reify-region` or `%reify-type`; or "".
(define k-stage-op (->* (kx) string)
  (lambda (f)
    (let ((op (tagcase f (x-proj (body ds a b abk abkr) (k-std-op body)) (else y (k-std-op f)))))
      (if (or (string=? op "%stage") (string=? op "%session-check") (string=? op "%reify-effect")
              (string=? op "%reify-region") (string=? op "%reify-type"))
          op
          ""))))
;; `stage` (`docs/research/eval.md`): `((proj %stage E R) m code)`, `m` a
;; module's name, its call's type `te`, `(sumof (ok (subr E () R)) …)`; or
;; a session's, `s` a session's name, `M` its type's, and a definition's
;; `(sumof (ok (pending E r)) …)`. `M`, `E` and `R` (none for a definition)
;; noted at the code, printed with no `define-type` named, for the
;; compilers to give the checker that runs then (`n-staged`).
(define k-staged (->* (string kxs k-te) k-te)
  (lambda (op args te)
    (if (string=? (substring op 0 2) "%r")
        (k-reified op (car args) te)
        (k-staged-code op args te))))
(define k-staged-code (->* (string kxs k-te) k-te)
  (lambda (op args te)
    (let* ((m (car args)) (code (car (cdr args))) (given (car (cdr (cdr args))))
           (form (substring op 1 (string-length op)))
           (what (if (string=? op "%stage") "a module" "a session")))
      (tagcase m
        (x-var (n a b abk abkr)
          (let* ((mt (k-resolve (k-lookup n)))
                 (wrong (lambda ()
                          (k-fail (string-append "`" form "` takes " what ", not a "
                                                 ((with check-print k-show-ty) mt))
                                  a b))))
            (tagcase (k-get mt)
              (ty-module (abs ds vs)
                (if (string=? op "%stage")
                    (begin (k-note-staged (k-at-of code) mt (extract te 1) given form) te)
                    (wrong)))
              (ty-named (g ds)
                (cond ((or (string=? op "%stage") (not (= g 15)) (null? ds)) (wrong))
                      (else (tagcase (car ds)
                              (dt (t) (begin (k-note-staged (k-at-of code) t (extract te 1) given
                                                            form)
                                             te))
                              (else z (wrong))))))
              (else y (wrong)))))
        (else y (k-fail (string-append "`" form "` takes " what " by its name")
                        (k-start m) (k-end m)))))))
;; `M`, `E` and `R` of `stage`'s call of type `t`, noted at the code: `(sumof
;; (ok X) …)`, `X` `(subr E () R)`, or a session's `(sumof (expression (subr E
;; () R)) …)`.
(define k-note-staged (->* (k-at int int kx string) unit)
  (lambda (at mt t given form)
    (let* ((ok (k-staged-part t 'ok))
           (x (if (< ok 0) -1 (let ((e (k-staged-part ok 'expression))) (if (< e 0) ok e)))))
      (if (< x 0)
          #u
          (tagcase (k-get (k-resolve x))
            (ty-subr (e ps r cv spc)
              (let* (;; What the code is checked as, `(subr pure (M) (subr E () R))`,
                     ;; as a rep, its holes the variables it names.
                     (checked (k-ty-new (ty-subr nil (list mt) (k-ty-new (ty-subr e nil r cv nil))
                                                 cv nil)))
                     (rep (k-staged-rep checked))
                     (free ((with check-reps k-rep-holes)))
                     (names (k-given-names given free checked #t form))
                     (n (n-staged "" names (extract rep 1) (extract rep 2))))
                (set k-extracts (cons (product (1 at) (2 n)) (get k-extracts)))))
            (else y #u))))))
;; What a `stage`'s code is checked as, type `checked`, as a rep, for the
;; checker that runs then to import, not read (`docs/research/heap-types.md`,
;; step 3), its holes the variables it names, which the evidence fills as
;; the program runs (`fixpt-reps`'s `fill`); `#f` if a rep does not take
;; all of it, and that checker refuses the code.
(define k-staged-rep (->* (int) (productof (1 wcell) (2 int)))
  (lambda (checked)
    (let ((bytes ((with check-reps k-ty-rep) checked)))
      (if ((with check-reps k-rep-declined?))
          (product (1 (wcell-bool #f)) (2 0))
          (product (1 (rep-cell bytes)) (2 (k-rep-digest bytes)))))))
;; A `reify-…`'s call, `op`, of `given`, the evidence it is given, of type
;; `te`, its `(effectrep E)`, `(regionrep r)` or `(typerep T)`: what it is
;; of, as evidence's rep (`k-evidence-rep`), noted at `given`, filled as the
;; program runs by the evidence it is given; a region a variable names, of
;; no evidence, one of its own (`fresh`), its rep made then.
(define k-reified (->* (string kx k-te) k-te)
  (lambda (op given te)
    (tagcase (k-get (k-resolve (extract te 1)))
      (ty-named (g ds)
        (if (null? ds)
            te
            (let* ((d (car ds))
                   ;; What it is of, as evidence's rep, its holes the
                   ;; variables it names.
                   (bytes ((with check-reps k-evidence-rep) d))
                   (declined ((with check-reps k-rep-declined?)))
                   (free ((with check-reps k-rep-holes)))
                   (region (string=? op "%reify-region"))
                   (form (substring op 1 (string-length op)))
                   (names (k-given-names given free -1 (not region) form))
                   (fresh (if (and region (string=? names "")
                                   (not (null? free)))
                              "fresh"
                              ""))
                   (none (or declined (string=? fresh "fresh")))
                   (rep (if none (wcell-bool #f) (rep-cell bytes)))
                   (n (n-staged fresh names rep (if none 0 (k-rep-digest bytes)))))
              (begin (set k-extracts (cons (product (1 (k-at-of given)) (2 n)) (get k-extracts)))
                     te))))
      (else y te))))
;; The names, as printed, of the variables of which `given`, `(product (1
;; g) …)`, each `g` a variable, is the evidence, in order, apart by spaces;
;; each of `free` one of them, if `needed`, or `form` refused. A bound may
;; be of less than its variable, so `checked`, the type the code is checked
;; as (-1 for none), must be monotone in it; and a `reify-…`, which makes
;; exact evidence, is given none (`Checker::evidence`).
(define k-given-names (->* (kx k-ids int bool string) string)
  (lambda (given free checked needed form)
    (let ((of (tagcase given
                (x-product (fs a b abk abkr) (k-given-vars fs form))
                (else y (the k-given nil)))))
      (begin (if needed (k-given-all free of form given) #u)
             (k-given-bounds of checked form given)
             (k-given-text of "")))))
;; What each piece of evidence is of: a variable, its name, and whether it
;; is a bound; or a region a `letregion` makes (-1) and its.
(define-type k-given (listof (productof (1 int) (2 string) (3 bool)) acyclic))
;; Each bound of `of` where it may stand in `checked`, in a form that takes
;; one; else `form` refused, at `given`.
(define k-given-bounds (->* (k-given int string kx) unit)
  (lambda (of checked form given)
    (if (null? of)
        #u
        (let ((v (extract (car of) 1)) (n (extract (car of) 2)))
          (cond ((not (extract (car of) 3)) (k-given-bounds (cdr of) checked form given))
                ((and (>= (string-length form) 6) (string=? (substring form 0 6) "reify-"))
                 (k-fail (string-append "`" form "` makes exact evidence, so it is given exact "
                                        "evidence, and this is a bound of `" n "`")
                         (k-start given) (k-end given)))
                ((or (< checked 0) (k-monotone-in? checked v))
                 (k-given-bounds (cdr of) checked form given))
                (else
                 (k-fail (string-append "`" form "` is given a bound of `" n "`, which may be of "
                                        "less than `" n "` is: `" n "` may stand only where less "
                                        "is safe, in the effect, and in what is given, not taken; "
                                        "or give its exact evidence")
                         (k-start given) (k-end given))))))))
;; Whether type `t` is monotone in `v`, an effect's or a type's variable,
;; rigid: a supertype of itself with `v` the least there is, `pure` or
;; `void` (`Checker::monotone_in`). Each place `v` is taken, or compared
;; exactly, then asks `v` to be within the least, which it is not.
(define k-monotone-in? (->* (int int) bool)
  (lambda (t v)
    (let ((least (if (= (k-dvar-kind v) 1) (de nil) (dt (k-ty-new (ty-void))))))
      (k-subtype (k-subst t (list (cons v least))) t))))
;; The variable of which each of fields `fs` is the evidence.
(define k-given-vars (->* ((listof (productof (1 symbol) (2 kx)) acyclic) string) k-given)
  (lambda (fs form)
    (if (null? fs)
        nil
        (let* ((x (extract (car fs) 2))
               (v (tagcase x
                    (x-var (n a b abk abkr) (k-rep-var (k-lookup n)))
                    (else y nil))))
          (if (null? v)
              (k-fail (string-append "`" form "` is given evidence of a variable, an `(effectrep "
                                     "e)`, a `(regionrep r)`, a `(typerep t)`, an `(effectbound "
                                     "e)` or a `(typebound t)`")
                      (k-start x) (k-end x))
              (cons (car v) (k-given-vars (cdr fs) form)))))))
;; The variable type `t` is the evidence of, its name, and whether it is a
;; bound (generative types 20 and 21), in a list of one; none if none.
(define k-rep-var (->* (int) k-given)
  (lambda (t)
    (let* ((g (tagcase (k-get (k-resolve t)) (ty-named (g ds) g) (else y -1)))
           (var (lambda ((v int))
                  (list (product (1 v) (2 (symbol->string (k-dvar-name v))) (3 (>= g 20)))))))
      (tagcase (k-get (k-resolve t))
        (ty-named (g ds)
          (if (or (null? ds) (< g 17) (> g 21))
              nil
              (tagcase (car ds)
                (dt (x) (tagcase (k-get (k-resolve x)) (ty-var (v) (var v)) (else y nil)))
                (de (e) (if (= (k-length e) 1) (tagcase (car e) (a-var (v) (var v)) (else y nil))
                            nil))
                (dr (r) (tagcase r
                          (r-var (v) (var v))
                          (else y nil)))
                (else y nil))))
        (else y nil)))))
;; Each of `free` among `of`, or `form` refused, at `given`.
(define k-given-all (->* (k-ids k-given string kx) unit)
  (lambda (free of form given)
    (cond ((null? free) #u)
          ((k-given-member? (car free) of) (k-given-all (cdr free) of form given))
          (else
           (let* ((v (car free)) (n (symbol->string (k-dvar-name v)))
                  (k (k-dvar-kind v))
                  (rep (cond ((= k 0) "regionrep") ((= k 1) "effectrep") (else "typerep")))
                  (make (cond ((= k 0) "reify-region") ((= k 1) "reify-effect")
                              (else "reify-type"))))
             (k-fail (string-append "`" form "`'s code is checked, as the program runs, against `"
                                    n "`, a variable: give it its evidence, a `(" rep " " n
                                    ")` (`" make "`), in `(given …)`")
                     (k-start given) (k-end given)))))))
;; The names of `vs`, apart by spaces, after `acc`.
(define k-given-text (->* (k-given string) string)
  (lambda (vs acc)
    (if (null? vs)
        acc
        (k-given-text (cdr vs) (string-append acc (if (string=? acc "") "" " ")
                                              (extract (car vs) 2))))))
(define k-given-member? (->* (int k-given) bool)
  (lambda (v vs)
    (and (not (null? vs)) (or (= (extract (car vs) 1) v) (k-given-member? v (cdr vs))))))
;; Sum type `t`'s part labelled `l`, or -1.
(define k-staged-part (->* (int symbol) int)
  (lambda (t l)
    (tagcase (k-get (k-resolve t))
      (ty-sum (parts prg) (k-part-find parts l))
      (else y -1))))
(define k-made-native (->* (k-te int int) k-te)
  (lambda (te a b)
    (tagcase (k-get (extract te 1))
      (ty-subr (e ps res cv spc)
        (tagcase cv
          (cv-native () te)
          (cv-fx () te)
          (cv-held () te)
          (else z (k-fail (string-append "`native-procedure` makes a native procedure: "
                                         "state `(conv native)` in its type, or a convention "
                                         "a `define-convention` names")
                          a b))))
      (else y (k-fail (string-append "`native-procedure` makes a procedure, of the type stated: "
                                     "`(the (subr …) (native-procedure c))`")
                      a b)))))
;; The length of the flat array a blobref of type `t` points to (generative
;; types 5 and 6), where it is one array's, not `finite` (none or one).
(define k-blobref-array-size (->* (int) k-maybe-size)
  (lambda (t)
    (tagcase (k-get (k-resolve t))
      (ty-named (g ds)
        (if (and (= g 5) (= (k-length ds) 2))
            (tagcase (car (cdr ds))
              (dt (f)
                (tagcase (k-get (k-resolve f))
                  (ty-named (h es)
                    (if (and (= h 6) (= (k-length es) 2))
                        (tagcase (car (cdr es))
                          (dz (z) (tagcase z (sz-finite () nil) (else y (k-one-size z))))
                          (else y nil))
                        nil))
                  (else y nil)))
              (else y nil))
            nil))
      (else y nil))))
;; What a specification says a test proves, which a branch on it trusts:
;; why a `lambda`, whose body is not checked to prove it, may not claim it,
;; or nothing.
(define k-claimed (->* (k-specs) string)
  (lambda (sp)
    (if (null? sp)
        ""
        (let* ((ens (extract (car sp) 4))
               (th (k-ensures-latent ens #t)) (el (k-ensures-latent ens #f)))
          (if (and (null? th) (null? el))
              ""
              (k-cat5 "what a test proves, " (k-show-props "then" th) " "
                      (k-show-props "else" el) ", a `lambda` is not checked to prove"))))))
(define k-latent-props (->* (kx) k-latent)
  (lambda (p)
    (tagcase p
      (x-app (f args a b abk abkr)
        (let* ((g (k-under f)) (op (k-std-op g))
               (t (if (string=? op "")
                      (tagcase g (x-var (s sa sb sasbk sasbkr) (k-lookup s)) (else y -1))
                      (k-std-type (string->symbol op)))))
          (if (< t 0)
              nil
              (tagcase (k-get (extract (k-binders-of t) 2))
                (ty-subr (e ps r cv spc)
                  (if (null? spc)
                      nil
                      (let* ((ens (extract (car spc) 4))
                             (th (k-ensures-latent ens #t)) (el (k-ensures-latent ens #f)))
                        (if (and (null? th) (null? el))
                            nil
                            (the k-latent (cons (product (1 th) (2 el) (3 args)) nil))))))
                (else y nil)))))
      (else y nil))))
;; Argument `i` of `args` (none or one).
(define k-arg-at (->* (kxs int) kxs)
  (lambda (args i)
    (cond ((null? args) nil)
          ((= i 0) (the kxs (cons (car args) nil)))
          (else (k-arg-at (cdr args) (- i 1))))))
;; The type of argument `i` of `args`, if a variable, or -1.
(define k-arg-type (->* (kxs int) int)
  (lambda (args i)
    (let ((x (k-arg-at args i)))
      (if (null? x) -1 (tagcase (car x) (x-var (v va vb vavbk vavbkr) (k-lookup v)) (else y -1))))))
;; A term's size, of `args`, if known and not just `finite` (none or one):
;; an argument's as a natural, its `nlist`'s length, a natural.
(define k-term-size (->* (k-term kxs) k-maybe-size)
  (lambda (t args)
    (let ((z (tagcase t
               (tm-lit (k) (k-one-size (k-size-lit k)))
               (tm-param (i)
                 (let ((x (k-arg-at args i)))
                   (if (null? x) (the k-maybe-size nil) (k-nat-size (car x)))))
               (tm-length (i)
                 (let ((vt (k-arg-type args i)))
                   (if (< vt 0)
                       (the k-maybe-size nil)
                       (tagcase (k-get (k-resolve vt))
                         (ty-nlist (e z r) (k-one-size z))
                         (else y (the k-maybe-size nil)))))))))
      (if (or (null? z) (k-size-any? (car z))) nil z))))
(define k-facts-then (->* (k-fact-list k-fact-list) k-fact-list)
  (lambda (xs ys) (if (null? xs) ys (the k-fact-list (cons (car xs) (k-facts-then (cdr xs) ys))))))
;; The fact relation `o` of sizes `xs` and `ys` is, if both are known:
;; `x < y`, `x ≤ y`, `x = y`, or `x ≠ y` of a natural and 0.
(define k-rel-fact
  (->* (int k-maybe-size k-maybe-size) k-fact-list)
  (lambda (o xs ys)
    (if (or (null? xs) (null? ys))
        nil
        (let ((x (car xs)) (y (car ys)))
          (case o
            ((0) (k-lt-fact x y))
            ((1) (k-le-fact x y))
            ((2) (k-eq-fact (k-size-add-scaled x y -1)))
            (else (cond ((= (k-size-as-lit y) 0) (k-ge-fact (k-size-plus x -1)))
                        ((= (k-size-as-lit x) 0) (k-ge-fact (k-size-plus y -1)))
                        (else nil))))))))
;; The size facts relations `props` are, of `args` (`sizes.rs`'s `rel_facts`).
(define k-rel-facts (->* (k-props kxs) k-fact-list)
  (lambda (props args)
    (if (null? props)
        nil
        (let ((here (tagcase (car props)
                      (pr-rel (o a b) (k-rel-fact o (k-term-size a args) (k-term-size b args)))
                      (else y (the k-fact-list nil)))))
          (k-facts-then here (k-rel-facts (cdr props) args))))))
;; What `p` shows of sizes where it holds and where not, as its callee's
;; type says.
(define k-latent-facts (->* (kx) k-branch-facts)
  (lambda (p)
    (let ((l (k-latent-props p)))
      (if (null? l)
          (k-branch-facts-of nil nil)
          (let* ((x (car l)) (args (extract x 3)))
            (k-branch-facts-of (k-rel-facts (extract x 1) args)
                               (k-rel-facts (extract x 2) args)))))))
;; Argument `i` of `args`, if a variable, as the binding it is (none or one).
(define k-arg-binding (->* (kxs int) k-named)
  (lambda (args i)
    (let ((x (k-arg-at args i)))
      (if (null? x)
          nil
          (tagcase (car x)
            (x-var (v va vb vavbk vavbkr) (the k-named (cons (cons v (k-binding-depth v)) nil)))
            (else y nil))))))
(define k-cert-in (->* (k-props int kxs) k-named)
  (lambda (ps which args)
    (if (null? ps)
        nil
        (let* ((i (tagcase (car ps)
                    (pr-acyclic (i) (if (= which 0) i -1))
                    (pr-nat (i) (if (= which 1) i -1))
                    (else y -1)))
               (v (if (< i 0) (the k-named nil) (k-arg-binding args i))))
          (if (null? v) (k-cert-in (cdr ps) which args) v)))))
;; What `p` certifies where it holds, as its callee's type says: the first
;; `(acyclic i)` (`which` 0) or `(nat i)` (1) of its, as the binding it is.
(define k-latent-cert (->* (kx int) k-named)
  (lambda (p which)
    (let ((l (k-latent-props p)))
      (if (null? l) nil (k-cert-in (extract (car l) 1) which (extract (car l) 3))))))
;; `v` and `k` of `(length-is? v k)` or `(certify-length v k)`: the
;; variable, its binding, and the length, a natural literal or a variable
;; of type `(nat s)` (none or one).
(define k-length-arg (->* (kx kx) k-cert-lens)
  (lambda (a n)
    (tagcase a
      (x-var (v va vb vavbk vavbkr)
        (if
         (tagcase n (x-const (ty k ka kb kakbk kakbkr) #t) (x-var (w wa wb wawbk wawbkr) #t)
                  (else y #f))
            (let ((z (k-nat-size n)))
              (if (null? z)
                  nil
                  (the k-cert-lens (cons (product (1 v) (2 (k-binding-depth v)) (3 (car z))) nil))))
            nil))
      (else y nil))))
;; Whether `c` and `d` confirm the same.
(define k-cert-len=? (->* (k-cert-len k-cert-len) bool)
  (lambda (c d)
    (and (symbol=? (extract c 1) (extract d 1))
         (= (extract c 2) (extract d 2))
         (k-size=? (extract c 3) (extract d 3)))))
(define k-cert-len-has? (->* (k-cert-lens k-cert-len) bool)
  (lambda (cs c)
    (and (not (null? cs))
         (or (k-cert-len=? (car cs) c) (k-cert-len-has? (cdr cs) c)))))
(define k-length-in (->* (k-props kxs) k-cert-lens)
  (lambda (ps args)
    (if (null? ps)
        nil
        (let ((found (tagcase (car ps)
                       (pr-length (i j)
                         (let ((a (k-arg-at args i)) (n (k-arg-at args j)))
                           (if (or (null? a) (null? n))
                               (the k-cert-lens nil)
                               (k-length-arg (car a) (car n)))))
                       (else y (the k-cert-lens nil)))))
          (if (null? found) (k-length-in (cdr ps) args) found)))))
;; What `p` certifies of a length where it holds, as its callee's type
;; says (`(length i j)`, `length-is?`): the variable, its binding, and the
;; length (none or one).
(define k-length-test (->* (kx) k-cert-lens)
  (lambda (p)
    (let ((l (k-latent-props p)))
      (if (null? l) nil (k-length-in (extract (car l) 1) (extract (car l) 3))))))
;; Whether operation `n` may give a natural of a size by itself: `+`, `-` or a length.
(define k-sizing-op? (->* (string) bool)
  (lambda (n)
    (or (k-op-either? n "+" "-")
        (string=? n "length")
        (k-op-either? n "string-length" "array-length"))))
;; Whether `x` may be a natural of a size without being told what it is: an
;; integer literal, a variable, or a `+`, `-` or `length`.
(define k-natural-by-itself? (->* (kx) bool)
  (lambda (x)
    (tagcase x
      (x-const (ty k a b abk abkr) (= ty k-int))
      (x-var (v a b abk abkr) #t)
      (x-app (f args a b abk abkr) (k-sizing-op? (k-std-op f)))
      (else y #f))))
;; The size an operand of `+` or `-` of type `t` is: a natural literal's,
;; or a `(nat s)`'s (none or one).
(define k-operand-size (->* (kx int) k-maybe-size)
  (lambda (x t)
    (let ((lit (tagcase x
                 (x-const (ty k a b abk abkr) (if (and (= ty k-int) (>= k 0)) k -1))
                 (else y -1))))
      (if (>= lit 0) (k-one-size (k-size-lit lit)) (k-nat-ty-size t)))))
;; `(+ a b)` and `(- a b)` of naturals of sizes `za` and `zb`, where known: the sum, and the
;; difference where the facts show it no less than 0 (none or one).
(define k-nat-arith-size (->* (string k-maybe-size k-maybe-size) k-maybe-size)
  (lambda (op za zb)
    (if (or (null? za) (null? zb))
        nil
        (let ((a (car za)) (b (car zb)))
          (cond ((string=? op "+") (k-one-size (k-size-add-scaled a b 1)))
                ((and (not (k-size-any? a)) (k-size-nonneg? (k-size-add-scaled a b -1)))
                 (k-one-size (k-size-add-scaled a b -1)))
                (else nil))))))
;;; ------------------------------------------------------------ identity-of

;; `(identity-of T)` (`TODO.md` §317), read as `((proj %identity-of T))`, call
;; `x` of no operand: how a table compares keys of type `T`, a description
;; (`fixpt_runtime::eqtable` says how it is written) noted at the call, which the
;; compilers give it first (`n-shown`), so that no program writes it (§358); and
;; the writes of the call, `f`: of each region of a part compared by identity
;; (`TODO.md` §324), so that no witness compares frozen data so. As Rust's
;; `keys.rs`, and alike.
(define-type k-resolver
  (subr (maxeff (alloc @t) (read @globals) (read @t) (write @t) (read @s) (goto @z) spin)
        (int int int)
        int))
(define k-identity-of (->* (kx kx kxs k-resolver) k-eff)
  (lambda (x f args resolve)
    (tagcase f
      (x-proj (body ds a b abk abkr)
        (let ((op (k-std-op body)) (n (k-length ds)) (at (k-at-of x)))
          (cond ((and (= n 1) (string=? op "%identity-of"))
                 (k-identity-made (car ds) at args resolve a b))
                ((and (= n 1) (or (string=? op "%data->bytes") (string=? op "%bytes->data")))
                 (k-data-made op ds 1 at args resolve a b))
                ((and (= n 2) (string=? op "%mmap-mapping-file"))
                 (k-data-made op ds 1 at args resolve a b))
                ((and (= n 2) (string=? op "%mapping->file"))
                 (k-data-made op ds 2 at args resolve a b))
                ((and (= n 2) (or (string=? op "%mapping-store-add!")
                                  (string=? op "%mapping-store-commit!")))
                 (k-data-made op ds 3 at args resolve a b))
                ((and (= n 2) (or (string=? op "%mmap-mapping-store")
                                  (string=? op "%mapping-store-merge!")))
                 (k-data-made op ds 1 at args resolve a b))
                (else nil))))
      (else y nil))))
;; `(data->bytes T x)`, `(bytes->data T b)` (`TODO.md` §337, 3), read as
;; `((proj %data->bytes T) x)`: `T`'s data description noted at the call, `at`,
;; as `k-identity-made` notes a description; no writes. A mapping's file (§337,
;; 5), of `K` and `V`: the pair of theirs, `(7 k v)`. `n` operands. As `keys.rs`.
(define k-data-made (->* (string k-descs int k-at kxs k-resolver int int) k-eff)
  (lambda (op ds n at args resolve a b)
    (if (not (= (k-length args) n))
        (k-fail (k-data-usage op) a b)
        (let* ((what (set k-key-what (substring op 1 (string-length op))))
               (ps (k-data-parts ds resolve a b)))
          (begin
            (set k-extracts
                 (cons (product (1 at)
                                (2 (n-shown (if (null? (cdr ps)) (car ps) (k-key-list 7 ps a b)))))
                       (get k-extracts)))
            nil)))))
(define k-data-parts (->* (k-descs k-resolver int int) (listof datum acyclic))
  (lambda (ds resolve a b)
    (if (null? ds)
        nil
        (tagcase (car ds)
          (dt (t0) (let* ((t (resolve t0 a b)) (p (k-key-desc t t nil nil a b)))
                     (cons (extract p 1) (k-data-parts (cdr ds) resolve a b))))
          (else y (k-data-parts (cdr ds) resolve a b))))))
(define k-data-usage (->* (string) string)
  (lambda (op)
    (case op
      (("%data->bytes") "`(data->bytes type value)`")
      (("%bytes->data") "`(bytes->data type bytes)`")
      (("%mmap-mapping-file") "`(mmap-mapping-file key-type value-type path)`")
      (("%mmap-mapping-store") "`(mmap-mapping-store key-type value-type directory)`")
      (("%mapping-store-add!")
       "`(mapping-store-add! key-type value-type directory changes removed)`")
      (("%mapping-store-merge!") "`(mapping-store-merge! key-type value-type directory)`")
      (("%mapping-store-commit!")
       "`(mapping-store-commit! key-type value-type snapshot changes removed)`")
      (else "`(mapping->file key-type value-type mapping path)`"))))
;; Whether a data description is being derived: atoms by kind, nothing mutable or
;; abstract, a product's fields labeled.
(define k-key-data? (->* () bool)
  (lambda ()
    (let ((w (get k-key-what)))
      (or (string=? w "data->bytes") (string=? w "bytes->data") (string=? w "mapping->file")
          (string=? w "mmap-mapping-file") (string=? w "mmap-mapping-store")
          (string=? w "mapping-store-add!") (string=? w "mapping-store-merge!")
          (string=? w "mapping-store-commit!")))))
;; A data description's atom kinds (`fixpt_runtime::data`), 11 on; -1 for none.
(define k-key-kind (->* (string) int)
  (lambda (n)
    (k-key-kind-in n (list "int" "i8" "u8" "i32" "u32" "i64" "u64" "nat" "f64" "f32" "char" "bool"
                           "false" "unit" "symbol" "keyword" "nil")
                   11)))
(define k-key-kind-in (->* (string (listof string @t) int) int)
  (lambda (n ks k)
    (cond ((null? ks) -1) ((string=? (car ks) n) k) (else (k-key-kind-in n (cdr ks) (+ k 1))))))
;; `(eqv? a b)`, read as `(%eqv? a b)`, call `x`: noted at it the description of
;; `k`, the type the call is instantiated at, given first as `identity-of`'s
;; (§358), made its plan; the code it compares whole by, -1 a compound's. As
;; Rust's `eqv_keys`.
(define k-eqv-keys (->* (kx int) int)
  (lambda (x k)
    (tagcase x
      (x-app (f args a b abk abkr)
        (let ((p (begin (set k-key-what "eqv?") (k-key-desc k k nil nil a b)))
              (at (k-at-of x)))
          (begin
            (set k-extracts (cons (product (1 at) (2 (n-shown (extract p 1))))
                                  (cons (product (1 at) (2 (n-eqv-plan))) (get k-extracts))))
            (extract p 4))))
      (else y -1))))
;; What a description is derived for, as its refusals name it.
(define k-key-what (ref string @t) (new "identity-of"))
;; Of `(proj %identity-of T)`, `d` `T`: its description noted at the call, `at`,
;; and the writes of each region of a part compared by identity.
(define k-identity-made (->* (k-desc k-at kxs k-resolver int int) k-eff)
  (lambda (d at args resolve a b)
    (tagcase d
      (dt (t0)
        (if (not (null? args))
            (k-fail "`(identity-of type)`" a b)
            (let* ((t (resolve t0 a b)) (what (set k-key-what "identity-of"))
                   (p (k-key-desc t t nil nil a b)))
              (begin
                (set k-extracts
                     (cons (product (1 at) (2 (n-shown (extract p 1))))
                           (get k-extracts)))
                (k-identity-writes (extract p 3))))))
      (else y nil))))
(define k-identity-writes (->* (k-key-region) k-eff)
  (lambda (rg)
    (if (null? rg) nil (cons (a-write (extract (car rg) 1)) (k-identity-writes (cdr rg))))))
;; `#:identity-via-rep` (`TODO.md` §324), as Rust's `generative_via_rep`: the
;; generative type `g` just made, at `a`…`b`, its values compared as its
;; representation's, wherever the type is seen; so its representation must
;; be compared, no part by identity, and it of no parameters.
(define k-generative-via-rep (->* (int int int) unit)
  (lambda (g a b)
    (let ((gen (k-gen-of g)))
      (if (not (null? (extract gen 2)))
          (k-fail "`#:identity-via-rep`: a generative type of parameters, not yet" a b)
          (begin (k-via-rep-checked (extract gen 4) a b)
                 (set k-via-gens (cons g (get k-via-gens))))))))
;; Components `ds` of a module's type, with `(%keys-t rep)` for each of its
;; abstract types `abs` said `#:identity-via-rep` (`k-keyed`, noted as its items
;; were read), each checked, at `a`…`b`: as Rust's `abs_via_rep`.
(define k-with-keys (->* (k-parts k-parts int int) k-parts)
  (lambda (abs ds a b)
    (if (null? abs)
        ds
        (let* ((rest (k-with-keys (cdr abs) ds a b)) (r (k-keyed-of (extract (car abs) 2))))
          (if (< r 0)
              rest
              (begin
                (tagcase (k-get (k-resolve r))
                  (ty-lam (bs body)
                    (k-fail "`#:identity-via-rep`: a generative type of parameters, not yet" a b))
                  (else y (k-via-rep-checked r a b)))
                (cons (product (1 (string->symbol (string-append "%keys-" (symbol->string
                                                                           (extract (car abs) 1)))))
                               (2 r))
                      rest)))))))
;; That `rep` is compared, no part by identity.
(define k-via-rep-checked (->* (int int int) unit)
  (lambda (rep a b)
    (let* ((what (set k-key-what "#:identity-via-rep")) (p (k-key-desc rep rep nil nil a b)))
      (if (null? (extract p 3))
          #u
          (k-fail (string-append "`#:identity-via-rep`: a part compared by identity, not yet (an "
                                 "importer would write its region)")
                  a b)))))
;; A region, and the first part at it compared by identity.
(define-type k-key-at (productof (1 k-region) (2 int)))
(define-type k-key-region (listof k-key-at acyclic))
;; A part's description; the levels it names of the types it is inside (each
;; named by its depth among them, from 0); the region of the parts compared by
;; identity (none or one); and its code if compared whole, else -1.
(define-type k-key-part (productof (1 datum) (2 k-ids) (3 k-key-region) (4 int)))
(define-type k-key-parts (productof (1 (listof datum acyclic)) (2 k-ids) (3 k-key-region)))
(define k-key-num (->* (int int int) datum) (lambda (n a b) (the datum n)))
(define k-key-list (->* (int (listof datum acyclic) int int) datum)
  (lambda (head items a b) (the datum (cons (the datum head) items))))
(define k-key-whole (->* (int k-key-region int int) k-key-part)
  (lambda (c rg a b) (product (1 (k-key-num c a b)) (2 (the k-ids nil)) (3 rg) (4 c))))
(define k-key-region=? (->* (k-region k-region) bool)
  (lambda (p q)
    (tagcase p
      (r-const (s) (tagcase q (r-const (u) (symbol=? s u)) (else y #f)))
      (r-var (v) (tagcase q (r-var (w) (= v w)) (else y #f)))
      (r-frozen (v f) (tagcase q (r-frozen (w g) (and (= v w) (bool=? f g))) (else y #f)))
      (r-heap () (tagcase q (r-heap () #t) (else y #f)))
      (else y #f))))
(define k-key-frozen? (->* (k-region) bool)
  (lambda (r) (tagcase r (r-frozen (v f) #t) (else y #f))))
;; `t`'s level among `inside` (newest first, `n` of them), or -1.
(define k-key-level (->* (int k-ids int) int)
  (lambda (t inside n)
    (cond ((null? inside) -1)
          ((= (car inside) t) (- n 1))
          (else (k-key-level t (cdr inside) (- n 1))))))
;; Keys of type `whole` refused, `t` the part that cannot be compared.
(define k-key-refused (->* (int int string int int) void)
  (lambda (t whole why a b)
    (let ((w ((with check-print k-show-ty) whole)) (p ((with check-print k-show-ty) t)))
      (k-fail (string-append "`" (get k-key-what)
                             (if (k-key-data?) "`: no bytes hold data of type `"
                                 "`: no table compares keys of type `")
                             w
                             (if (string=? w p) (string-append "`, " why)
                                 (string-append "`: `" p "` is " why)))
              a b))))
;; The description of keys of type `t0`, a part of keys of type `whole`.
(define k-key-desc (->* (int int k-ids k-key-region int int) k-key-part)
  (lambda (t0 whole inside rg a b)
    (let* ((t (k-resolve t0)) (lvl (k-key-level t inside (k-length inside))))
      (if (>= lvl 0)
          (product (1 (k-key-list 10 (list (k-key-num lvl a b)) a b)) (2 (the k-ids (list lvl)))
                   (3 rg) (4 -1))
          (k-key-of t whole inside rg a b)))))
(define k-key-of (->* (int int k-ids k-key-region int int) k-key-part)
  (lambda (t whole inside rg a b)
    (let* ((no (lambda ((why string)) (k-key-refused t whole why a b)))
           (data (k-key-data?))
           (ident (lambda ((r k-region)) (if data (no "mutable") (k-key-identity t r rg a b)))))
      (tagcase (k-get t)
        (ty-base (s) (k-key-base t s whole rg a b))
        (ty-nat (z) (cond ((not data) (k-key-whole 1 rg a b))
                          ((tagcase z (sz-finite () #t) (else y #f)) (k-key-whole 18 rg a b))
                          (else (no "a natural of a size, which no bytes hold yet"))))
        (ty-nil () (k-key-whole (if data 27 1) rg a b))
        (ty-false () (k-key-whole (if data 23 1) rg a b))
        (ty-named (g ds)
          (cond ((and (or (= g 14) (= g 8)) (not (null? ds)))
                 (tagcase (car ds)
                   (dr (r) (if (k-key-frozen? r)
                               (k-key-whole (if (= g 14) 2 4) rg a b)
                               (ident r)))
                   (else y (no "of no comparison yet"))))
                ((or (= g 14) (= g 8)) (no "of no comparison yet"))
                (data (no "abstract, which bytes may not make"))
                ;; Said `#:identity-via-rep`: as its representation.
                ((and (null? ds) (k-has-id? (get k-via-gens) g))
                 (k-key-desc (extract (k-gen-of g) 4) whole inside rg a b))
                (else (no "abstract, or of no comparison yet"))))
        (ty-ref (e r) (k-key-mutable t r whole rg a b))
        (ty-icell (e r) (k-key-mutable t r whole rg a b))
        (ty-array (e z r) (k-key-mutable t r whole rg a b))
        (ty-pair (h tl r n)
          (if (k-key-frozen? r)
              (k-key-compound 7 t (list h tl) nil whole inside rg a b)
              (ident r)))
        (ty-nlist (e z r) (k-key-nlist t e whole inside rg a b))
        (ty-product (ps prg)
          (k-key-compound 5 t (k-key-types ps) (if data (k-key-tags ps) nil) whole inside rg a b))
        (ty-sum (ps prg) (k-key-compound 6 t (k-key-types ps) (k-key-tags ps) whole inside rg a b))
        (ty-union (ms) (if data
                           (k-key-kinds t ms whole inside rg nil a b)
                           (k-key-union t ms whole inside rg a b)))
        (ty-subr (e ps r c sp) (no "a procedure"))
        (ty-allof (ms) (no "a procedure"))
        (ty-comp (x y e r o) (no "a procedure"))
        ;; Abstract, said `#:identity-via-rep`: as its representation.
        (ty-var (v)
          (let ((r (k-keyed-of v)))
            (cond (data (no "abstract, which bytes may not make"))
                  ((< r 0) (no "a type variable"))
                  (else (k-key-desc r whole inside rg a b)))))
        (else y (no "of no comparison yet"))))))
(define k-key-types (->* (k-parts) k-ids)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 2) (k-key-types (cdr ps))))))
(define k-key-tags (->* (k-parts) (listof symbol acyclic))
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 1) (k-key-tags (cdr ps))))))
(define k-key-base (->* (int symbol int k-key-region int int) k-key-part)
  (lambda (t s whole rg a b)
    (case (if (and (k-key-data?) (>= (k-key-kind (symbol->string s)) 0)) "" (symbol->string s))
      (("") (k-key-whole (k-key-kind (symbol->string s)) rg a b))
      (("int" "bool" "char" "unit" "symbol" "keyword" "f64" "f32" "i8" "u8" "i32" "u32" "i64"
        "u64")
       (k-key-whole 1 rg a b))
      (("string") (k-key-whole 2 rg a b))
      (("utf8") (k-key-whole 3 rg a b))
      (("bytevector") (k-key-whole 4 rg a b))
      (else (k-key-refused t whole "of no comparison yet" a b)))))
(define k-key-mutable (->* (int k-region int k-key-region int int) k-key-part)
  (lambda (t r whole rg a b)
    (cond ((k-key-frozen? r) (k-key-refused t whole "of no comparison yet" a b))
          ((k-key-data?) (k-key-refused t whole "mutable" a b))
          (else (k-key-identity t r rg a b)))))
;; A part `t` at region `r` compared by identity: `r` noted among `rg`.
(define k-key-identity (->* (int k-region k-key-region int int) k-key-part)
  (lambda (t r rg a b)
    (k-key-whole 0 (if (k-key-noted? r rg) rg (cons (product (1 r) (2 t)) rg)) a b)))
(define k-key-noted? (->* (k-region k-key-region) bool)
  (lambda (r rg)
    (and (not (null? rg))
         (or (k-key-region=? (extract (car rg) 1) r) (k-key-noted? r (cdr rg))))))
;; The parts `ts` described in order, inside `inside`.
(define k-key-all (->* (k-ids int k-ids k-key-region int int) k-key-parts)
  (lambda (ts whole inside rg a b)
    (if (null? ts)
        (product (1 (the (listof datum acyclic) nil)) (2 (the k-ids nil)) (3 rg))
        (let* ((p (k-key-desc (car ts) whole inside rg a b))
               (rest (k-key-all (cdr ts) whole inside (extract p 3) a b)))
          (product (1 (cons (extract p 1) (extract rest 1)))
                   (2 (append (extract p 2) (extract rest 2))) (3 (extract rest 3)))))))
;; Each of `ds` as `(tag d)`, a sum's arm, `tags` theirs.
(define k-key-arms
  (->* ((listof symbol acyclic) (listof datum acyclic) int int) (listof datum acyclic))
  (lambda (tags ds a b)
    (if (null? ds)
        nil
        (cons (the datum (list (the datum (car tags)) (car ds)))
              (k-key-arms (cdr tags) (cdr ds) a b)))))
(define k-key-without (->* (int k-ids) k-ids)
  (lambda (n xs)
    (cond ((null? xs) nil)
          ((= (car xs) n) (k-key-without n (cdr xs)))
          (else (cons (car xs) (k-key-without n (cdr xs)))))))
;; Compound `t` of code `c`, of the parts `ts` (a sum's, of `tags`): named by
;; its level if a part within it is it again.
(define k-key-compound
  (->* (int int k-ids (listof symbol acyclic) int k-ids k-key-region int int) k-key-part)
  (lambda (c t ts tags whole inside rg a b)
    (let* ((lvl (k-length inside))
           (ps (k-key-all ts whole (cons t inside) rg a b))
           (items (if (or (= c 6) (and (= c 5) (k-key-data?))) (k-key-arms tags (extract ps 1) a b)
                      (extract ps 1)))
           (d (k-key-list c items a b))
           (named (not (null? (k-key-only lvl (extract ps 2))))))
      (product (1 (if named (k-key-list 9 (list (k-key-num lvl a b) d) a b) d))
               (2 (k-key-without lvl (extract ps 2))) (3 (extract ps 3)) (4 -1)))))
(define k-key-only (->* (int k-ids) k-ids)
  (lambda (n xs)
    (cond ((null? xs) nil)
          ((= (car xs) n) (cons n nil))
          (else (k-key-only n (cdr xs))))))
;; A frozen list of `e`: `(9 n (7 e (10 n)))`, `n` its level.
(define k-key-nlist (->* (int int int k-ids k-key-region int int) k-key-part)
  (lambda (t e whole inside rg a b)
    (let* ((lvl (k-length inside))
           (p (k-key-desc e whole (cons t inside) rg a b))
           (back (k-key-list 10 (list (k-key-num lvl a b)) a b))
           (pair (k-key-list 7 (list (extract p 1) back) a b)))
      (product (1 (k-key-list 9 (list (k-key-num lvl a b) pair) a b))
               (2 (k-key-without lvl (extract p 2))) (3 (extract p 3)) (4 -1)))))
;; In data, a union of atoms, each one's kind: `(8 k …)`, in the order written.
(define k-key-kinds
  (->* (int k-ids int k-ids k-key-region (listof datum acyclic) int int) k-key-part)
  (lambda (t ms whole inside rg ks a b)
    (if (null? ms)
        (product (1 (k-key-list 8 (reverse ks) a b)) (2 (the k-ids nil)) (3 rg) (4 8))
        (let ((p (k-key-desc (car ms) whole inside rg a b)))
          (if (>= (extract p 4) 11)
              (k-key-kinds t (cdr ms) whole inside (extract p 3) (cons (extract p 1) ks) a b)
              (k-key-refused t whole "a union of more than atoms" a b))))))
;; A union of atoms, by value, as `eqv?` tells them apart.
(define k-key-union (->* (int k-ids int k-ids k-key-region int int) k-key-part)
  (lambda (t ms whole inside rg a b)
    (if (null? ms)
        (k-key-whole 1 rg a b)
        (let ((p (k-key-desc (car ms) whole inside rg a b)))
          (if (= (extract p 4) 1)
              (k-key-union t (cdr ms) whole inside (extract p 3) a b)
              (k-key-refused t whole "a union of more than atoms" a b))))))
)))
