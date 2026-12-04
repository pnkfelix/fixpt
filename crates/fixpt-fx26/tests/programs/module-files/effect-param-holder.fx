;; A module file with a type that takes an effect, and a `poly` over one
;; (`modules/effect-through-parameter.fx`).
(define-type (holder (e effect)) (productof (#:f (subr e (int) int))))
(define hold (poly ((e effect)) (subr pure ((subr e (int) int)) (holder e)))
  (plambda ((e effect)) (lambda (f) (product (#:f f)))))
