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
;; ---- open: one binder bound twice on a path (README.md, "Findings").
;; Accepted; with names the body sees the inner binding (de Bruijn
;; weakening would read it as the outer).
(define rebind
  '(define-syntax rebind
     (Λ (s world) (Λ (s1 world)
       (λ ((x (binder s s1)) (i (code s)) (b (code s1)))
         (c-let x i (c-let x (c-lit 0) b)))))))
(check-equal? (value-of `(seq ,rebind (rebind p 7 p))) 0)
