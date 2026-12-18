;; EMBEDDING.md, entry 7: a parameter of `poly` type over an arrow-kinded
;; binder, a Leibniz equality.  Refused by both checkers: "argument 1 is a
;; (poly ((f (=> (type) type))) (subr pure ((f int)) (f int))), where a
;; (subr pure ((f int)) (f int)) is expected".  Found 2026-12-17.
(define-generative (tcode (t type)) int #:seal mk-t #:unseal get-t)
(define* use
  (subr pure ((poly ((f (=> (type) type))) (subr pure ((f int)) (f int)))) (tcode int))
  (lambda (eq) ((proj eq (dlambda ((t type)) (tcode t))) ((proj mk-t int) 5))))
(define* lrefl (poly ((a type)) (poly ((f (=> (type) type))) (subr pure ((f a)) (f a))))
  (plambda ((a type)) (plambda ((f (=> (type) type))) (lambda ((x (f a))) x))))
((proj get-t int) (use (proj lrefl int)))
