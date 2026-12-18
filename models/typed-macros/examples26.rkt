#lang racket
;; The examples of examples.rkt, written against the library declared in
;; μFX-26 (macro26.rkt), and run under every setting of the switches: which
;; of FX-26's extensions each needs (EMBEDDING.md, "In the Redex model").
;;
;; Each example says what μFX (the built-in design) does with it: a value,
;; or a refusal.  The matrix marks, per setting, whether μFX-26 does the
;; same.
;;
;; Run: racket examples26.rkt         the matrix
;;      raco test examples26.rkt      the checks at the settings named

(require rackunit "fx26.rkt" "macro26.rkt")
(provide (all-defined-out))

(define (outcome p)
  (with-handlers ([exn:fail? (λ (x) (list 'refused (exn-message x)))])
    (match-define (list _ v _) (go26 p))
    (list 'value v)))

;; ------------------------------------------------------------ the macros

(define w2 '((s world) (s1 world (above s))))
(define w3 '((s world) (s1 world (above s)) (s2 world (above s1))))

(define let1
  `(define-syntax let1 (poly ,w2 (subr pure ((binder s s1) (code s) (code s1)) (code s)))
     (plambda ,w2 (lambda (x init body) (c-let x init body)))))
(define let1-wrong
  `(define-syntax let1 (poly ,w2 (subr pure ((binder s s1) (code s) (code s1)) (code s)))
     (plambda ,w2 (lambda (x init body) (c-let x body init)))))

(define (my-or-with body)
  `(define-syntax my-or (poly ((s world)) (subr pure ((code s) (code s)) (code s)))
     (plambda ((s world))
       (lambda (a b)
         ((proj fresh s (code s) pure)
          (plambda ((s1 world (above s))) (lambda (t) ,body)))))))
(define my-or (my-or-with '(c-let t a (c-if (c-ref t) (c-ref t) b))))
(define my-or-escapes (my-or-with '(c-ref t)))

(define (forms-macro name body [P2 '(code s)])
  `(define-syntax ,name
     (poly ,w3 (subr pure ((binder s s1) (binder s1 s2) (code s) ,P2) (form s s2)))
     (plambda ,w3 (lambda (a b e1 e2) ,body))))
(define define-two (forms-macro 'define-two '(c-seq (c-define a e1) (c-define b e2))))
(define define-two-wrong (forms-macro 'define-two '(c-seq (c-define b e2) (c-define a e1))))
(define define-chain (forms-macro 'define-chain '(c-seq (c-define a e1) (c-define b e2)) '(code s1)))
(define define-self
  `(define-syntax def1 (poly ,w2 (subr pure ((binder s s1) (code s1)) (form s s1)))
     (plambda ,w2 (lambda (a e) (c-define a e)))))

(define (let1-shaped name body)
  `(define-syntax ,name (poly ,w2 (subr pure ((binder s s1) (code s) (code s1)) (code s)))
     (plambda ,w2 (lambda (x i b) ,body))))
(define contract-broken (let1-shaped 'm '(c-plus b (c-let x i b))))
(define rebind (let1-shaped 'rebind '(c-let x i (c-let x (c-lit 0) b))))
(define rebind-via-let (let1-shaped 'rebind '(let ((c (c-let x i b))) (c-let x i c))))
(define rebind-via-call
  (let1-shaped 'rebind '((lambda ((p (binder s s1)) (q (binder s s1))) (c-let p i (c-let q i b))) x x)))
(define both-arms
  `(define-syntax both-arms
     (poly ,w2 (subr pure ((binder s s1) (code s) (code s) (code s1)) (code s)))
     (plambda ,w2 (lambda (x t i b) (c-if t (c-let x i b) (c-let x (c-plus i (c-lit 1)) b))))))
(define rebind-rewritten
  (let1-shaped 'incr-let
    '((proj fresh s (code s) pure)
      (plambda ((w world (above s)))
        (lambda (t) (c-let t i (c-let x (c-plus (c-ref t) (c-lit 1)) b)))))))
(define impure
  `(define-syntax m (poly ((s world)) (subr pure ((code s)) (code s)))
     (plambda ((s world)) (lambda (a) (seq (print 1) a)))))

;; Clause lists, by a GADT's `tagcase` (refinement) or by the eliminators
;; that hand the empty arm a Leibniz equality.
(define (let-by kind name how [cons-body '(c-let x c (go rest b))])
  (define L (if (eq? kind 'rib) '(rib s a s1) '(tele a s1)))
  (define-values (nil cons elim)
    (if (eq? kind 'rib) (values 'rnil 'rcons 'rib-case) (values 'tnil 'tcons 'tele-case)))
  (define arms
    (if (eq? how 'gadt)
        `(tagcase r (,nil () b) (,cons (x c rest) ,cons-body))
        `((proj ,elim ,@(if (eq? kind 'rib) '(s a s1) '(a s1)) (code a)) r
          (lambda (eq) ((proj eq (dlambda ((w world)) (code w))) b))
          (plambda ((w world (above a))) (lambda (x c rest) ,cons-body)))))
  `(define-syntax ,name
     (poly ,w2 (subr pure (,(if (eq? kind 'rib) '(rib s s s1) '(tele s s1)) (code s1)) (code s)))
     (plambda ,w2
       (lambda (r body)
         ((proj (fix (go (poly ((a world (above s))) (subr pure (,L (code s1)) (code a))))
                  (plambda ((a world (above s))) (lambda (r b) ,arms)))
                s)
          r body)))))

;; Descriptions.
(define typed-let1
  `(define-syntax typed-let1
     (poly ,w2 (subr pure ((binder s s1) (desc-ty s) (code s) (code s1)) (code s)))
     (plambda ,w2 (lambda (x t i b) (c-app (c-λ x t b) i)))))
(define poly-λ
  `(define-syntax poly-λ
     (poly ,w3 (subr pure ((tybinder s s1) (binder s1 s2) (code s2)) (code s)))
     (plambda ,w3 (lambda (a x b) (c-Λ-ty a (c-λ x (d-ref-ty a) b))))))
(define (sort-confused body)
  `(define-syntax bad
     (poly ,w3 (subr pure ((tybinder s s1) (binder s1 s2) (code s2)) (code s)))
     (plambda ,w3 (lambda (a x b) ,body))))
(define with-region
  `(define-syntax with-region (poly ,w2 (subr pure ((rgnbinder s s1) (code s1)) (code s)))
     (plambda ,w2 (lambda (r b) (c-letregion r b)))))
(define (scratch-with body)
  `(define-syntax scratch (poly ((s world)) (subr pure ((code s)) (code s)))
     (plambda ((s world))
       (lambda (e)
         ((proj fresh-rgn s (code s) pure)
          (plambda ((w world (above s))) (lambda (r) ,body)))))))
(define scratch (scratch-with '(c-letregion r (c-get (c-new (d-ref-rgn r) e)))))
(define scratch-escapes (scratch-with '(c-letregion r (c-new (d-ref-rgn r) e))))
(define eff-λ
  `(define-syntax eff-λ
     (poly ,w3 (subr pure ((effbinder s s1) (binder s1 s2) (code s2)) (code s)))
     (plambda ,w3 (lambda (e f b) (c-Λ-eff e (c-λ f (d-arrow d-int (d-ref-eff e) d-int) b))))))

;; ------------------------------------------------------------ the examples

;; (name program what-μFX-does): `(value v)`, `refused`, or `(refused rx)`,
;; a refusal whose message says why, as μFX's does.
(define examples
  `((let1 (seq ,let1 (define y 10) (let1 z (+ y 1) (+ z y))) (value 21))
    (let1-shadow (seq ,let1 (define y 10) (let1 y (+ y 1) (+ y y))) (value 22))
    (let1-wrong (seq ,let1-wrong 0) (refused #rx"is expected here"))
    (my-or (seq ,my-or (define t #t) (my-or #f t)) (value #t))
    (my-or-escapes (seq ,my-or-escapes 0) (refused #rx"is expected here"))
    (define-two (seq ,define-two (define-two p q 1 2) (+ p q)) (value 3))
    (define-two-wrong (seq ,define-two-wrong 0) refused)
    (define-self (seq ,define-self 0) (refused #rx"is expected here"))
    (define-chain (seq ,define-chain (define-chain p q 1 (+ p 1)) (+ p q)) (value 3))
    (contract-broken (seq ,contract-broken 0) (refused #rx"is expected here"))
    (impure (seq ,impure 0) refused)
    (rebind (seq ,rebind 0) (refused #rx"used twice"))
    (rebind-via-let (seq ,rebind-via-let 0) (refused #rx"used twice"))
    (rebind-via-call (seq ,rebind-via-call 0) (refused #rx"used twice"))
    (both-arms (seq ,both-arms (both-arms p #f 7 (+ p p))) (value 16))
    (rebind-rewritten (seq ,rebind-rewritten (define t 100) (incr-let p 7 (+ p t))) (value 108))
    (my-let/gadt (seq ,(let-by 'rib 'my-let 'gadt) (define x 1) (define y 2)
                      (my-let ((x y) (y x)) (+ x (+ x y)))) (value 5))
    (my-let*/gadt (seq ,(let-by 'tele 'my-let* 'gadt) (define x 1) (define y 2)
                       (my-let* ((x y) (y x)) (+ x (+ x y)))) (value 6))
    (my-let/leibniz (seq ,(let-by 'rib 'my-let 'leibniz) (define x 1) (define y 2)
                         (my-let ((x y) (y x)) (+ x (+ x y)))) (value 5))
    (my-let*/leibniz (seq ,(let-by 'tele 'my-let* 'leibniz) (define x 1) (define y 2)
                          (my-let* ((x y) (y x)) (+ x (+ x y)))) (value 6))
    (my-let-empty (seq ,(let-by 'rib 'my-let 'gadt) (my-let () 7)) (value 7))
    (my-let*-later (seq ,(let-by 'tele 'my-let* 'gadt) (my-let* ((x y) (y 1)) x)) (refused #rx"is not bound"))
    (drops-binder (seq ,(let-by 'rib 'bad 'gadt '(go rest b)) 0) (refused #rx"is expected here"))
    (binds-twice (seq ,(let-by 'rib 'bad 'gadt '(c-let x c (c-let x c (go rest b)))) 0) (refused #rx"used twice"))
    (typed-let1 (seq ,typed-let1 (define y 10) (typed-let1 z int (+ y 1) (+ z y))) (value 21))
    (poly-λ (seq ,poly-λ ((proj (poly-λ a x x) int) 5)) (value 5))
    (sort-value (seq ,(sort-confused '(c-Λ-ty a (c-λ x (d-ref-ty a) (c-ref a)))) 0) (refused #rx"tybinder"))
    (sort-region (seq ,(sort-confused '(c-letregion a (c-λ x d-int b))) 0) (refused #rx"tybinder"))
    (with-region (seq ,with-region (with-region r (get (new r 5)))) (value 5))
    (with-region-escapes (seq ,with-region (with-region r (new r 5))) (refused #rx"outside it"))
    (scratch (seq ,scratch (scratch 5)) (value 5))
    (scratch-escapes-use (seq ,scratch-escapes (scratch 5)) (refused #rx"outside it"))
    (eff-λ (seq ,eff-λ ((proj (eff-λ e f (f 3)) pure) (lambda ((n int)) (+ n 1)))) (value 4))))

;; ------------------------------------------------------------ the matrix

(define switch-names '(world affine refine rank2-fixed))
;; A setting: the switches on; `rank2-fixed` off means FX-26 as it is.
(define (switches-of on)
  (append (remq 'rank2-fixed on) (if (memq 'rank2-fixed on) '() '(rank2-arrow-today))))
(define settings
  (for/list ([i (expt 2 (length switch-names))])
    (for/list ([s switch-names] [j (in-naturals)] #:when (bitwise-bit-set? i j)) s)))

(define (agrees? ex on)
  (match-define (list _ p want) ex)
  (define got (with-switches (switches-of on) (λ () (outcome p))))
  (match* (want got)
    [('refused `(refused ,_)) #t]
    [(`(refused ,rx) `(refused ,msg)) (regexp-match? rx msg)]
    [(`(value ,v) `(value ,v2)) (equal? v v2)]
    [(_ _) #f]))

;; The least settings at which μFX-26 does as μFX does.
(define (minimal-settings ex)
  (define good (filter (λ (on) (agrees? ex on)) settings))
  (filter (λ (on) (not (for/or ([o good]) (and (not (equal? o on)) (subset? o on))))) good))
(define (subset? a b) (andmap (λ (x) (memq x b)) a))

(define (print-matrix)
  (printf "~a  ~a  as μFX at\n" (~a "example" #:min-width 22)
          (string-join (map (λ (s) (~a s #:min-width 6)) '("today" "+world" "+w+aff" "+w+ref" "all"))))
  (for ([ex examples])
    (define row (for/list ([on '(() (world) (world affine) (world refine) (world affine refine rank2-fixed))])
                  (if (agrees? ex on) "  ✓   " "  ·   ")))
    (define mins (minimal-settings ex))
    (printf "~a  ~a  ~a\n" (~a (first ex) #:min-width 22) (string-join row)
            (if (null? mins) "never" (string-join (map (λ (m) (format "~a" (if (null? m) "{}" m))) mins) " or ")))))

(module+ main (print-matrix))

;; With every extension, the examples that do as μFX does.
(module+ test
  (define all '(world affine refine rank2-fixed))
  (for ([ex examples] #:unless (memq (first ex) '(both-arms rebind-rewritten)))
    (test-true (format "~a, with every extension" (first ex)) (agrees? ex all))))
