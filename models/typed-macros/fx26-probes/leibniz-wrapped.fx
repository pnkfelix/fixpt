;; EMBEDDING.md, entries 7 and 12: a refining arm by Leibniz equality,
;; wrapped in a generative type.  Refused by both checkers at the
;; declaration: "`f` cannot be inferred for (poly ((f (=> (type) type)))
;; ...): nothing here says what it is".  The parameter's `poly` is taken
;; for one to instantiate.  Found 2026-12-17.
(define-generative (tcode (t type)) int #:seal mk-t #:unseal get-t)
(define-generative (leq (a type) (b type)) (poly ((f (=> (type) type))) (subr pure ((f a)) (f b)))
  #:seal up-leq #:unseal down-leq)
(define* lrefl (poly ((a type)) (leq a a))
  (plambda ((a type)) ((proj up-leq a a) (plambda ((f (=> (type) type))) (lambda ((x (f a))) x)))))
(define* lit (subr pure (int) (tcode int)) (lambda (n) ((proj mk-t int) n)))
;; A `plus` arm: given that τ is int, a literal is code of τ.
(define* arm (poly ((τ type)) (subr pure ((leq int τ) int) (tcode τ)))
  (plambda ((τ type))
    (lambda (eq n) ((proj ((proj down-leq int τ) eq) (dlambda ((t type)) (tcode t))) (lit n)))))
((proj get-t int) ((proj arm int) (proj lrefl int) 5))
