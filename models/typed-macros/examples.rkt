#lang racket
;; The request's programs (docs/requests/macros-as-typed-procedures.md,
;; "Programs to aim at"), in the model: each a transformer checked once,
;; at its definition, by the one judgment, then used.

(require rackunit "fx.rkt" "expand.rkt")
(provide (all-defined-out))

;; Expand, check what was made with the same judgment, run it.
(define (go p)
  (define e (expand-program p))
  (define t (type-of e))
  (unless t (error 'go "the expansion does not check: ~s" e))
  (list (first t) (run e) e))
(define (value-of p) (second (go p)))
(define (refused? p) (with-handlers ([exn:fail? (λ (x) (exn-message x))]) (go p) #f))

;; ---- 1. `let1`, and its wrong template refused at the definition.

(define let1
  '(define-syntax let1
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (init (code s)) (body (code s1)))
         (c-let x init body))))))

(define let1-wrong
  '(define-syntax let1
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (init (code s)) (body (code s1)))
         (c-let x body init))))))

(check-equal? (value-of `(seq ,let1 (define y 10) (let1 z (+ y 1) (+ z y)))) 21)
;; The use's names are the use's: an inner `y` shadows as written.
(check-equal? (value-of `(seq ,let1 (define y 10) (let1 y (+ y 1) (+ y y)))) 22)
(check-regexp-match #rx"does not check" (refused? `(seq ,let1-wrong 0)))

;; Its type is its signature, and can be printed.
(check-equal? (first (type-of (third let1)))
              '(all (s world) (all (s1 world)
                 (-> ((binder s s1) (code s) (code s1)) pure (code s)))))

;; ---- hygiene: a binder of the template's own, made fresh.

(define my-or
  '(define-syntax my-or
     (Λ (s world)
       (λ ((a (code s)) (b (code s)))
         (fresh (s1 t) s
           (c-let t a (c-if (c-ref t) (c-ref t) b)))))))

;; The use's `t` is not the template's.
(check-equal? (value-of `(seq ,my-or (define t #t) (my-or #f t))) #t)
(check-equal? (value-of `(seq ,my-or (define t #f) (my-or #f t))) #f)

;; Its own binder may not escape: code naming `t` is code of `s1`, which
;; the result may not mention.  (Putting the use's `b`, code of `s`, under
;; `t` is weakening, by inclusion, and free.)
(define my-or-escapes
  '(define-syntax bad
     (Λ (s world)
       (λ ((a (code s)) (b (code s)))
         (fresh (s1 t) s (c-ref t))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,my-or-escapes 0)))

;; ---- definitions as an effect: a macro that defines.

(define define-two
  '(define-syntax define-two
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder s s1)) (b (binder s1 s2)) (e1 (code s)) (e2 (code s)))
         (c-seq (c-define a e1) (c-define b e2))))))))

(check-equal? (value-of `(seq ,define-two (define-two p q 1 2) (+ p q))) 3)

;; In the wrong order the forms do not meet: `b` defines from `s1`, which
;; only `a`'s definition reaches.
(define define-two-wrong
  '(define-syntax define-two
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder s s1)) (b (binder s1 s2)) (e1 (code s)) (e2 (code s)))
         (c-seq (c-define b e2) (c-define a e1))))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,define-two-wrong 0)))

;; A definition's value cannot name what it defines (no recursion here).
(define define-self
  '(define-syntax def1
     (Λ (s world) (Λ (s1 world)
       (λ ((a (binder s s1)) (e (code s1)))
         (c-define a e))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,define-self 0)))

;; The second's value may name the first: `define*`-like, a telescope.
(define define-chain
  '(define-syntax define-chain
     (Λ (s world) (Λ (s1 world) (Λ (s2 world)
       (λ ((a (binder s s1)) (b (binder s1 s2)) (e1 (code s)) (e2 (code s1)))
         (c-seq (c-define a e1) (c-define b e2))))))))
(check-equal? (value-of `(seq ,define-chain (define-chain p q 1 (+ p 1)) (+ p q))) 3)

;; ---- 3. A contract broken, refused when defined: the signature says the
;; body is read with `x`, and the template also places it outside `x`'s
;; binding.
(define contract-broken
  '(define-syntax m
     (all (s world) (all (s1 world)
       (-> ((binder s s1) (code s) (code s1)) pure (code s))))
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (i (code s)) (b (code s1)))
         (c-op + b (c-let x i b)))))))
;; Refused at the definition: the template is code of `s1`, not of `s`.
(check-regexp-match #rx"not the" (refused? `(seq ,contract-broken 0)))

;; A transformer whose type is not the signature it says.
(define says-other
  '(define-syntax m
     (all (s world) (-> ((code s)) pure (code s)))
     (Λ (s world) (λ ((a (code s)) (b (code s))) a))))
(check-regexp-match #rx"not the" (refused? `(seq ,says-other 0)))

;; A transformer that is not pure: its arrow says `io`.
(define impure
  '(define-syntax m
     (Λ (s world) (λ ((a (code s))) (seq (print 1) a)))))
(check-regexp-match #rx"not pure" (refused? `(seq ,impure 0)))

;; ---- definitions as an effect, at the value level.

(check-equal? (first (type-of '(seq (define a 1) (define b (+ a 1)) b))) 'int)
(check-equal? (third (type-of '(seq (define a 1) (define b #t)))) '((a int) (b bool)))
;; A block masks what its body defines.
(check-false (type-of '(seq (block (seq (define a 1) a)) a)))
(check-equal? (third (type-of '(block (seq (define a 1) a)))) '())
;; A λ's body is a block.
(check-false (type-of '(seq ((λ () (define a 1))) a)))
;; ---- one binder bound at most once on a path (README.md, "Binding
;; once"; the user's "Sure", 2026-12-17).

;; Bound twice, one inside the other: refused at the definition.
(define rebind
  '(define-syntax rebind
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (i (code s)) (b (code s1)))
         (c-let x i (c-let x (c-lit 0) b)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,rebind 0)))

;; The same through a value: code that binds `x`, put under `x`.
(define rebind-via-let
  '(define-syntax rebind
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (i (code s)) (b (code s1)))
         (let ((c (c-let x i b))) (c-let x i c)))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,rebind-via-let 0)))

;; ...or through a procedure given it twice.
(define rebind-via-call
  '(define-syntax rebind
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (i (code s)) (b (code s1)))
         ((λ ((p (binder s s1)) (q (binder s s1))) (c-let p i (c-let q i b))) x x))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,rebind-via-call 0)))

;; Side by side, it is fine: the body copied into both arms.
(define both-arms
  '(define-syntax both-arms
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (t (code s)) (i (code s)) (b (code s1)))
         (c-if t (c-let x i b) (c-let x (c-op + i (c-lit 1)) b)))))))
(check-equal? (value-of `(seq ,both-arms (both-arms p #f 7 (+ p p)))) 16)

;; And the rewriting: a temporary of the template's own, the user's binder
;; bound once, inside it, to something computed from it.
(define rebind-rewritten
  '(define-syntax incr-let
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (i (code s)) (b (code s1)))
         (fresh (w t) s
           (c-let t i (c-let x (c-op + (c-ref t) (c-lit 1)) b))))))))
(check-equal? (value-of `(seq ,rebind-rewritten (define t 100) (incr-let p 7 (+ p t)))) 108)

;; ---- 2. Clause lists: a parallel `let` and `let*`, of any number.

;; Taken apart clause by clause, recurring at a new world each time.
(define (let-by kind name)
  (define clauses (if (eq? kind 'rib) '(rib s a s1) '(tele a s1)))
  `(define-syntax ,name
     (Λ (s world) (Λ (s1 world)
       (λ ((r ,(if (eq? kind 'rib) '(rib s s s1) '(tele s s1))) (body (code s1)))
         ((inst (fix (go (all (a world) (-> (,clauses (code s1)) pure (code a))))
                  (Λ (a world)
                    (λ ((r ,clauses) (b (code s1)))
                      (rib-case r (code a) b
                        ((w x c rest) (c-let x c ((inst go w) rest b)))))))
                s)
          r body))))))

(define my-let (let-by 'rib 'my-let))
(define my-let* (let-by 'tele 'my-let*))

;; In parallel the inits see the outer `x` and `y`; in sequence, the new.
(check-equal? (value-of `(seq ,my-let (define x 1) (define y 2)
                              (my-let ((x y) (y x)) (+ x (+ x y))))) 5)
(check-equal? (value-of `(seq ,my-let* (define x 1) (define y 2)
                              (my-let* ((x y) (y x)) (+ x (+ x y))))) 6)
(check-equal? (value-of `(seq ,my-let (my-let () 7))) 7)
(check-equal? (value-of `(seq ,my-let (my-let ((a 1) (b 2) (c 3)) (+ a (+ b c))))) 6)

;; A clause that names a later binder: refused at the use.
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,my-let* (my-let* ((x y) (y 1)) x))))
;; In parallel, an init that names a binder of its own list: refused.
(check-regexp-match #rx"does not check"
                    (refused? `(seq ,my-let (my-let ((x 1) (y x)) y))))

;; A template that drops a clause's binder: refused at the definition (the
;; rest's code is of the new world, not the clause's first).
(define drops-binder
  '(define-syntax bad
     (Λ (s world) (Λ (s1 world)
       (λ ((r (rib s s s1)) (body (code s1)))
         ((inst (fix (go (all (a world) (-> ((rib s a s1) (code s1)) pure (code a))))
                  (Λ (a world)
                    (λ ((r (rib s a s1)) (b (code s1)))
                      (rib-case r (code a) b
                        ((w x c rest) ((inst go w) rest b))))))
                s)
          r body))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,drops-binder 0)))

;; One that binds a clause's binder twice: refused.
(define binds-twice
  '(define-syntax bad
     (Λ (s world) (Λ (s1 world)
       (λ ((r (rib s s s1)) (body (code s1)))
         ((inst (fix (go (all (a world) (-> ((rib s a s1) (code s1)) pure (code a))))
                  (Λ (a world)
                    (λ ((r (rib s a s1)) (b (code s1)))
                      (rib-case r (code a) b
                        ((w x c rest) (c-let x c (c-let x c ((inst go w) rest b))))))))
                s)
          r body))))))
(check-regexp-match #rx"does not check" (refused? `(seq ,binds-twice 0)))
