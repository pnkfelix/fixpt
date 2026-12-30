;;; The checker, in FX-26: specifications in procedure types, read, as
;;; `specs.rs` reads them: `(subr E ((x int) …) Q (requires p) (ensures r
;;; q))`, propositions of the procedure's own `int`s, `nat`s and `bool`s.
;;; After `check-read-helpers.fx`, before the types' reader, which reads
;;; with it; `check-logic.fx` shows and compares them.

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
(let* ((eager-reader-types ((proj (load-module "fx26:eager-reader-types.fx") @s @e @m @c)))
       (parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p)))
       (check-types-types (load-module "fx26:check-types-types.fx"))
       (check-read-types (load-module "fx26:check-read-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx"))
       (check-syntax-types (load-module "fx26:check-syntax-types.fx"))
       (check-read-helpers-types (load-module "fx26:check-read-helpers-types.fx"))
       (check-effects-types (load-module "fx26:check-effects-types.fx"))
       (check-holds-types (load-module "fx26:check-holds-types.fx"))
       (check-print-parts-types (load-module "fx26:check-print-parts-types.fx"))
       (reader-types (load-module "fx26:reader-types.fx")))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((check-types (select check-types-types check-types-sig))
           (check-env (select check-env-types check-env-sig))
           (check-read (select check-read-types check-read-sig))
           (check-syntax (select check-syntax-types check-syntax-sig))
           (check-read-helpers (select check-read-helpers-types check-read-helpers-sig))
           (check-effects (select check-effects-types check-effects-sig))
           (check-holds (select check-holds-types check-holds-sig))
           (check-print-parts (select check-print-parts-types check-print-parts-sig))
           (parser (select reader-types parser-sig)))
    (module

;; The types it uses of the files before it.
(hide (include eager-reader-types) (include parser-types) (include check-types-types)
      (include check-read-types))
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-types) (include check-env) (include check-read) (include check-syntax)
      (include parser))
(import check-read-helpers k-param-name k-no-name)
(import check-effects k-effect-le? k-atom-region k-kills? k-open-regions)
(import check-holds k-frozen?)
(import check-print-parts k-show-effect)

;; `#t`, `#f` and `#u`, as the FX-26 reader gives them: symbols.
;; What a proposition may name: each name, what it names (`sx-param i`,
;; `sx-result`), and its type. With them, the procedure's effect; whether
;; in an `ensures`; whether what is read is as it was on entry, as in an
;; `(old …)` there, and in all of a `requires`; and whether it has been said
;; which, by `old` or `new`, or for being in a `requires` (`specs.rs`'s
;; `Names`).
(define-type k-sname-list (listof (productof (1 symbol) (2 k-sx) (3 int)) acyclic))
(define-type k-snames (productof (1 k-sname-list) (2 k-eff) (3 bool) (4 bool) (5 bool)))
(define k-sprop-usage string
  (string-append "a proposition: `(< a b)`, `(<= a b)`, `(= a b)`, `(> a b)`, `(>= a b)`, "
                 "`(not p)`, `(and p …)`, `(or p …)`, `(implies p q)`, `#t`, `#f`, "
                 "or a `bool` named"))
(define k-sexpr-usage string
  (string-append "an integer: a literal, an `int` or `nat` named, `(+ a …)`, `(- a b …)` "
                 "or `(* a …)`"))
;; What the clauses say: the `requires` and the `ensures` (none or one each),
;; the result's name.
(define-type k-spec-parts (productof (1 k-sfs) (2 k-sfs) (3 symbol)))
(define k-clauses-usage string
  (string-append "a specification is `(requires proposition)`, then "
                 "`(ensures name proposition)`, each at most once"))

;; Whether `s` is a specification's clause: `(requires …)` or `(ensures …)`.
(define k-spec-clause? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (lst (items d a b xpn)
        (and (not (null? items)) (syn-symbol? (car items))
             (or (string=? (syn-name (car items)) "requires")
                 (string=? (syn-name (car items)) "ensures"))))
      (else x #f))))
(define k-spec-int? (->* (int) bool)
  (lambda (t)
    (let ((r (k-resolve t))) (or (= r k-int) (tagcase (k-get r) (ty-nat (n) #t) (else y #f))))))
(define k-spec-bool? (->* (int) bool)
  (lambda (t)
    (= (k-resolve t) k-bool)))
;; The first of `names` named `x`, or none.
(define k-sname-find (->* (k-snames symbol) k-sname-list)
  (lambda (names x) (k-sname-in (extract names 1) x)))
(define k-sname-in (->* (k-sname-list symbol) k-sname-list)
  (lambda (ns x)
    (cond ((null? ns) nil)
          ((symbol=? (extract (car ns) 1) x) ns)
          (else (k-sname-in (cdr ns) x)))))
(define k-sname-missing (->* (syn) void)
  (lambda (s) (k-sfail (k-cat3 "`" (syn-name s) "` names no parameter or result here") s)))
;; `s` as a boolean literal, read as one or as `#t` or `#f`: 1, 0, or -1 if
;; it is none (the parser's `case-bool`).
(define k-syn-bool (->* (syn) int)
  (lambda (s)
    (tagcase s
      (atom (d a b xpn)
        (typecase d
          (bool x (if x 1 0))
          (else y -1)))
      (else x -1))))
(define k-syn-literal-int? (->* (syn) bool)
  (lambda (s) (tagcase s (atom (d a b xpn) (datum-int? d)) (else x #f))))
(define k-syn-literal-int (->* (syn) int)
  (lambda (s) (tagcase s (atom (d a b xpn) (if (datum-int? d) d 0)) (else x 0))))
;; The items of `s`, a list, or the error `usage`.
(define k-spec-items (->* (syn string) k-syns)
  (lambda (s usage) (tagcase s (lst (items d a b xpn) items) (else x (k-sfail usage s)))))
;; The name a list's first item is, or "".
(define k-spec-head (->* (k-syns) string)
  (lambda (items)
    (if (and (not (null? items)) (syn-symbol? (car items))) (syn-name (car items)) "")))

;; Of `(get c)`, `(old (get c))` or `(new (get c))`, what it names and the
;; type of what the cell holds; none of another form (`Checker::spec_get`).
(define-type k-spec-got (listof (productof (1 k-sx) (2 int)) acyclic))
(define k-spec-get (->* (syn k-snames) k-spec-got)
  (lambda (s names)
    (let* ((items (tagcase s (lst (items d a b xpn) items) (else x nil))) (hd (k-spec-head items)))
      (cond ((k-spec-callee? items) nil)
            ((k-spec-when-word? hd)
             (begin
               (k-shape (= (k-length items) 2) (k-cat3 "`(" hd " e)`") s)
               (k-spec-get (k-nth items 1) (k-spec-when s hd names))))
            ((string=? hd "get")
             (begin
               (k-shape (= (k-length items) 2) "`(get c)`" s)
               (cons (k-spec-cell s (k-nth items 1) names) nil)))
            (else nil)))))
(define k-sget-usage string
  (string-append "a specification's `(get c)`: `c` a parameter or a top-level "
                 "definition, named, that is a `ref`"))
;; `s`, `(get c)`: `c`, a parameter or a global, a `ref` whose reading the
;; procedure's effect says.
(define k-spec-cell (->* (syn syn k-snames) (productof (1 k-sx) (2 int)))
  (lambda (s c names)
    (begin
      (k-shape (syn-symbol? c) k-sget-usage c)
      (let* ((x (syn-head c)) (found (k-sname-find names x)) (old (extract names 4)))
        (if (null? found)
            (begin
              (k-shape (and (>= (k-lookup-raw x) 0) (k-global? x)) k-sget-usage s)
              (k-spec-ref s c names (k-lookup-raw x) (k-one (a-read (r-global x)))
                          (sx-get-global x old)))
            (tagcase (extract (car found) 2)
              (sx-param (i) (k-spec-ref s c names (extract (car found) 3) nil (sx-get i old)))
              (else z (k-sfail k-sget-usage s))))))))
;; Of cell `c`, of type `t`, `x`, with what it holds; `reads` and its
;; region's reading being in the procedure's effect.
(define k-spec-ref (->* (syn syn k-snames int k-eff k-sx) (productof (1 k-sx) (2 int)))
  (lambda (s c names t reads x)
    (tagcase (k-get (k-resolve t))
      (ty-ref (held r)
        (begin
          (k-spec-reads s c names reads)
          (k-spec-reads s c names (if (k-frozen? r) nil (k-one (a-read r))))
          ;; One the procedure may change is of two moments.
          (k-shape (or (extract names 5)
                       (not (k-kills? (extract names 2) (k-spec-through r reads))))
                   (k-cat5 "`" (syn-name c)
                           "` may change while this procedure runs, so its specification says "
                           "which it means: `(old (get c))`, as on entry, or "
                           "`(new (get c))`, as on return")
                   s)
          (product (1 x) (2 held))))
      (else z (k-sfail k-sget-usage s)))))
;; The regions a cell at `r` is read through, those not frozen; `reads` of
;; the global that is the cell, if it is one.
(define k-spec-through (->* (k-region k-eff) k-regions)
  (lambda (r reads)
    (k-open-regions
      (cons r (if (null? reads) nil (the k-regions (cons (k-atom-region (car reads)) nil)))))))
(define k-spec-reads (->* (syn syn k-snames k-eff) unit)
  (lambda (s c names reads)
    (k-shape (k-effect-le? reads (extract names 2))
             (k-cat5 "a specification that reads `" (syn-name c)
                     "` is of a procedure whose effect says " (k-show-effect reads) "")
             s)))
;; What `s`, `(old …)` or `(new …)` as `hd` says, says its operand of:
;; `names`, on entry or on return.
(define k-spec-when (->* (syn string k-snames) k-snames)
  (lambda (s hd names)
    (let ((old (string=? hd "old")))
      (begin
        (k-shape (extract names 3)
                 (if old
                     "`old` is what was so on entry, so only an `ensures` says it"
                     "`new` is what is so on return, so only an `ensures` says it")
                 s)
        (k-shape (not (extract names 5))
                 "`old` and `new` are each of one moment, so neither is said within one" s)
        (product (1 (extract names 1)) (2 (extract names 2)) (3 #t) (4 old) (5 #t))))))
(define k-spec-when-word? (->* (string) bool)
  (lambda (hd) (or (string=? hd "old") (string=? hd "new"))))
;; Whether `items` is `(old e)` or `(new e)`.
(define k-spec-when? (->* (k-syns) bool)
  (lambda (items)
    (and (= (k-length items) 2) (k-spec-when-word? (k-spec-head items))
         (not (k-spec-callee? items)))))
;; Whether a proposition says `old`: `specs.rs`'s `gets`.
(define k-sx-old? (->* (k-sx) bool)
  (lambda (x)
    (tagcase x
      (sx-get (i o) o)
      (sx-get-global (f o) o)
      (sx-add (a b) (or (k-sx-old? a) (k-sx-old? b)))
      (sx-sub (a b) (or (k-sx-old? a) (k-sx-old? b)))
      (sx-mul (a b) (or (k-sx-old? a) (k-sx-old? b)))
      (sx-call (f xs) (k-sxs-old? xs))
      (else z #f))))
(define k-sxs-old? (->* (k-sxs) bool)
  (lambda (xs) (and (not (null? xs)) (or (k-sx-old? (car xs)) (k-sxs-old? (cdr xs))))))
(define k-sf-old? (->* (k-sf) bool)
  (lambda (f)
    (tagcase f
      (sf-rel (r x y) (or (k-sx-old? x) (k-sx-old? y)))
      (sf-holds (a) (k-sx-old? a))
      (sf-not (p) (k-sf-old? p))
      (sf-and (ps) (k-sfs-old? ps))
      (sf-or (ps) (k-sfs-old? ps))
      (sf-implies (p q) (or (k-sf-old? p) (k-sf-old? q)))
      (else z #f))))
(define k-sfs-old? (->* (k-sfs) bool)
  (lambda (ps) (and (not (null? ps)) (or (k-sf-old? (car ps)) (k-sfs-old? (cdr ps))))))
;; Whether what effect `e` is of returns once, as far as `e` says
;; (`Checker::old_returns_once`).
(define k-once? (->* (k-eff) bool)
  (lambda (e)
    (or (null? e)
        (and (tagcase (car e) (a-comefrom (r) #f) (a-var (v) #f) (a-app (f ds) #f) (else y #t))
             (k-once? (cdr e))))))
(define k-once-usage string
  (string-append "an `ensures` that says `old` is of a procedure that returns once: "
                 "its effect may have no `comefrom`, nor an effect variable"))

;; An integer: a literal, a name of an `int` or a `nat`, `(+ a …)`, `(- a)`,
;; `(- a b …)`, `(* a …)`.
(define k-spec-expr (->* (syn k-snames) k-sx)
  (lambda (s names)
    (cond ((k-syn-literal-int? s) (sx-lit (k-syn-literal-int s)))
          ((syn-symbol? s)
           (let ((found (k-sname-find names (syn-head s))))
             (cond ((null? found) (k-sname-missing s))
                   ((k-spec-int? (extract (car found) 3)) (extract (car found) 2))
                   (else (k-sfail (k-cat3 "`" (syn-name s) "` is not an `int`") s)))))
          ((not (null? (k-spec-get s names)))
           (let ((got (car (k-spec-get s names))))
             (begin
               (k-shape (k-spec-int? (extract got 2))
                        "this cell holds no `int` or `nat`, so is no integer" s)
               (extract got 1))))
          ((k-spec-when? (k-spec-items s k-sexpr-usage))
           (let ((items (k-spec-items s k-sexpr-usage)))
             (k-spec-expr (k-nth items 1) (k-spec-when s (k-spec-head items) names))))
          ((k-spec-calls? (k-spec-items s k-sexpr-usage))
           (k-spec-call s (k-spec-items s k-sexpr-usage) names #f))
          (else
           (let* ((items (k-spec-items s k-sexpr-usage)) (hd (k-spec-head items))
                  (args (k-spec-exprs (if (null? items) nil (cdr items)) names))
                  (n (k-length args)))
             (cond ((and (string=? hd "+") (>= n 1)) (k-sx-fold args 0))
                   ((and (string=? hd "*") (>= n 1)) (k-sx-fold args 2))
                   ((and (string=? hd "-") (= n 1)) (sx-sub (sx-lit 0) (car args)))
                   ((and (string=? hd "-") (>= n 2)) (k-sx-fold args 1))
                   (else (k-sfail k-sexpr-usage s))))))))
(define k-spec-exprs (->* (k-syns k-snames) k-sxs)
  (lambda (xs names)
    (if (null? xs)
        nil
        (let* ((x (k-spec-expr (car xs) names)) (rest (k-spec-exprs (cdr xs) names)))
          (cons x rest)))))
;; `xs` folded from the left by `+` (0), `-` (1) or `*` (2).
(define k-sx-fold (->* (k-sxs int) k-sx)
  (lambda (xs op) (k-sx-fold-onto (car xs) (cdr xs) op)))
(define k-sx-fold-onto (->* (k-sx k-sxs int) k-sx)
  (lambda (a xs op)
    (if (null? xs)
        a
        (k-sx-fold-onto (case op ((0) (sx-add a (car xs))) ((1) (sx-sub a (car xs)))
                          (else (sx-mul a (car xs))))
                        (cdr xs) op))))

;; A proposition: `(< a b)`, `(<= a b)`, `(= a b)`, `(> a b)`, `(>= a b)` of
;; integers; `(not p)`, `(and p …)`, `(or p …)`, `(implies p q)`; `#t`,
;; `#f`; or a name of a `bool`.
(define k-spec-prop (->* (syn k-snames) k-sf)
  (lambda (s names)
    (cond ((= (k-syn-bool s) 1) (sf-true))
          ((= (k-syn-bool s) 0) (sf-false))
          ((syn-symbol? s)
           (let ((found (k-sname-find names (syn-head s))))
             (cond ((null? found) (k-sname-missing s))
                   ((k-spec-bool? (extract (car found) 3)) (sf-holds (extract (car found) 2)))
                   (else
                    (k-sfail (k-cat3 "`" (syn-name s) "` is not a `bool`, so not a proposition")
                             s)))))
          ((not (null? (k-spec-get s names)))
           (let ((got (car (k-spec-get s names))))
             (begin
               (k-shape (k-spec-bool? (extract got 2))
                        "this cell holds no `bool`, so is no proposition" s)
               (sf-holds (extract got 1)))))
          ((k-spec-when? (k-spec-items s k-sprop-usage))
           (let ((items (k-spec-items s k-sprop-usage)))
             (k-spec-prop (k-nth items 1) (k-spec-when s (k-spec-head items) names))))
          (else
           (let* ((items (k-spec-items s k-sprop-usage)) (hd (k-spec-head items))
                  (args (if (null? items) nil (cdr items))) (n (k-length args)))
             (cond ((string=? hd "<") (k-spec-rel s hd args names 0 #f))
                   ((string=? hd "<=") (k-spec-rel s hd args names 1 #f))
                   ((string=? hd "=") (k-spec-rel s hd args names 2 #f))
                   ((string=? hd ">") (k-spec-rel s hd args names 0 #t))
                   ((string=? hd ">=") (k-spec-rel s hd args names 1 #t))
                   ((string=? hd "not")
                    (begin (k-shape (= n 1) "`(not p)`" s) (sf-not (k-spec-prop (car args) names))))
                   ((string=? hd "and") (sf-and (k-spec-props args names)))
                   ((string=? hd "or") (sf-or (k-spec-props args names)))
                   ((string=? hd "implies")
                    (begin
                      (k-shape (= n 2) "`(implies p q)`" s)
                      (let* ((p (k-spec-prop (car args) names))
                             (q (k-spec-prop (k-nth args 1) names)))
                        (sf-implies p q))))
                   ((k-spec-callee? items) (sf-holds (k-spec-call s items names #t)))
                   (else (k-sfail k-sprop-usage s))))))))
;; Of an integer's `(f a …)`, whether it is a call: `f` no arithmetic.
(define k-spec-calls? (->* (k-syns) bool)
  (lambda (items)
    (let ((hd (k-spec-head items)))
      (and (not (string=? hd "+")) (not (string=? hd "-")) (not (string=? hd "*"))
           (k-spec-callee? items)))))
;; Of `(f a …)`, whether `f`'s innermost binding is a global's (a top-level
;; definition's) (`Checker::spec_callee`).
(define k-spec-callee? (->* (k-syns) bool)
  (lambda (items)
    (and (not (null? items)) (syn-symbol? (car items))
         (>= (k-lookup-raw (syn-head (car items))) 0) (k-global? (syn-head (car items))))))
;; Whether what a procedure of effect `e` gives is a function of its
;; arguments alone: `pure`, or reading only the globals of generative types'
;; conversions, each the identity (`Checker::logic_effect`).
(define k-logic-effect? (->* (k-eff) bool)
  (lambda (e)
    (or (null? e)
        (and (tagcase (car e)
               (a-read (r) (tagcase r (r-global (g) (k-conversion-name? g)) (else y #f)))
               (else y #f))
             (k-logic-effect? (cdr e))))))
;; `(f a …)`, a logic function's value at its arguments (`Checker::spec_call`):
;; `f` a global procedure, `pure` (`k-logic-effect?`), of a `bool` result (`want-bool`) or an
;; `int`'s or `nat`'s; each argument an integer, where `f` takes one, or else
;; a parameter or the result, named.
(define k-spec-call (->* (syn k-syns k-snames bool) k-sx)
  (lambda (s items names want-bool)
    (let* ((f (syn-head (car items))) (fname (§symbol->string f)) (args (cdr items)))
      (tagcase (k-get (k-resolve (k-lookup-raw f)))
        (ty-subr (e ps r cv sp)
          (begin
            (k-shape (k-logic-effect? e)
                     (k-cat3 "`" fname "` is called in a specification, so must be `pure`") s)
            (if want-bool
                (k-shape (k-spec-bool? r)
                         (k-cat3 "`" fname "` gives no `bool`, so is no proposition") s)
                (k-shape (k-spec-int? r)
                         (k-cat3 "`" fname "` gives no `int` or `nat`, so is no integer") s))
            (k-shape (= (k-length ps) (k-length args))
                     (k-cat5 "`" fname "` takes " (int->string (k-length ps))
                             (string-append " arguments, not " (int->string (k-length args))))
                     s)
            (sx-call f (k-spec-args args ps names fname))))
        (else y
          (k-sfail (k-cat3 "`" fname "` is called in a specification, and is no procedure") s))))))
(define k-spec-args (->* (k-syns k-ids k-snames string) k-sxs)
  (lambda (xs ps names fname)
    (if (null? xs)
        nil
        (let* ((x (k-spec-arg (car xs) (car ps) names fname))
               (rest (k-spec-args (cdr xs) (cdr ps) names fname)))
          (cons x rest)))))
(define k-spec-arg (->* (syn int k-snames string) k-sx)
  (lambda (a p names fname)
    (if (k-spec-int? p)
        (k-spec-expr a names)
        (let ((got (k-spec-get a names))
              (found (if (syn-symbol? a)
                         (k-sname-find names (syn-head a))
                         nil)))
          (cond ((not (null? got)) (extract (car got) 1))
                ((null? found)
                 (k-sfail (k-cat3 "an argument of `" fname
                                  (string-append "` in a specification: a parameter or the "
                                                 "result, named, or `(get c)`"))
                          a))
                (else (extract (car found) 2)))))))
(define k-spec-props (->* (k-syns k-snames) k-sfs)
  (lambda (ps names)
    (if (null? ps)
        nil
        (let* ((p (k-spec-prop (car ps) names)) (rest (k-spec-props (cdr ps) names)))
          (cons p rest)))))
;; `(hd a b)`, relation `r`, its operands the other way round if `swap`.
(define k-spec-rel (->* (syn string k-syns k-snames int bool) k-sf)
  (lambda (s hd args names r swap)
    (begin
      (k-shape (= (k-length args) 2) (k-cat3 "`(" hd " a b)`") s)
      (let* ((x (k-spec-expr (car args) names)) (y (k-spec-expr (k-nth args 1) names)))
        (if swap (sf-rel r y x) (sf-rel r x y))))))

;; Each written parameter's name, `k-no-name` for one not named.
(define k-spec-pnames (->* (k-syns) k-names)
  (lambda (ps)
    (if (null? ps)
        nil
        (let ((n (k-param-name (car ps))))
          (cons (if (null? n) k-no-name (car n)) (k-spec-pnames (cdr ps)))))))
;; The parameters named, from `i`, with their types `ts`.
(define k-spec-snames (->* (k-names k-ids int) k-sname-list)
  (lambda (ns ts i)
    (cond ((or (null? ns) (null? ts)) nil)
          ((symbol=? (car ns) k-no-name) (k-spec-snames (cdr ns) (cdr ts) (+ i 1)))
          (else (cons (product (1 (car ns)) (2 (sx-param i)) (3 (car ts)))
                      (k-spec-snames (cdr ns) (cdr ts) (+ i 1)))))))
(define k-snames-snoc (->* (k-sname-list symbol int) k-sname-list)
  (lambda (ns r t)
    (if (null? ns)
        (cons (product (1 r) (2 (sx-result)) (3 t)) nil)
        (cons (car ns) (k-snames-snoc (cdr ns) r t)))))
;; The clauses `cs` read, onto what is read so far: `req` and `ens` (none
;; or one each), the result's name `rn`.
(define k-spec-clauses (->* (k-syns k-snames int k-sfs k-sfs symbol) k-spec-parts)
  (lambda (cs names result req ens rn)
    (if (null? cs)
        (product (1 req) (2 ens) (3 rn))
        (let* ((c (car cs)) (items (k-spec-items c k-clauses-usage)) (hd (k-spec-head items))
               (n (- (k-length items) 1)))
          (cond ((and (string=? hd "requires") (= n 1) (null? req) (null? ens))
                 (let ((p (k-spec-prop (k-nth items 1) names)))
                   (k-spec-clauses (cdr cs) names result (cons p nil) ens rn)))
                ((and (string=? hd "ensures") (= n 2) (null? ens))
                 (let ((r (k-nth items 1)))
                   (if (syn-symbol? r)
                       (let* ((named (product (1 (k-snames-snoc (extract names 1) (syn-head r)
                                                                result))
                                              (2 (extract names 2)) (3 #t) (4 #f) (5 #f)))
                              (q (k-spec-prop (k-nth items 2) named)))
                         (k-shape (or (not (k-sf-old? q)) (k-once? (extract names 2)))
                                  k-once-usage c)
                         (k-spec-clauses (cdr cs) names result req (cons q nil) (syn-head r)))
                       (k-sfail "the result's name: `(ensures name proposition)`" r))))
                (else (k-sfail k-clauses-usage c)))))))
;; The one of `fs`, none or one, or `#t`.
(define k-sf-one (->* (k-sfs) k-sf) (lambda (fs) (if (null? fs) (sf-true) (car fs))))
;; `t`, a `subr` type just read from `params` (its parameters as written)
;; and `clauses`, with the specification they say (`Checker::specified`).
(define k-specified (->* (int syn k-syns) int)
  (lambda (t params clauses)
    (tagcase (k-get t)
      (ty-subr (e ps r cv sp)
        (let* ((pnames (k-spec-pnames (k-items-or-nil params "parameter types")))
               (got (k-spec-clauses clauses
                                    (product (1 (k-spec-snames pnames ps 0)) (2 e) (3 #f)
                                             (4 #t) (5 #t))
                                    r nil nil k-no-name))
               ;; What a `(bool …)` result proves, first.
               (ens (cond ((null? sp) (k-sf-one (extract got 2)))
                          ((null? (extract got 2)) (extract (car sp) 4))
                          (else (sf-and (list (extract (car sp) 4) (car (extract got 2)))))))
               (spec (product (1 pnames) (2 (extract got 3)) (3 (k-sf-one (extract got 1)))
                              (4 ens))))
          (k-ty-new (ty-subr e ps r cv (cons spec nil)))))
      (else y t))))
;; The module, the lambda given its modules, and the loads, closed.
)))
