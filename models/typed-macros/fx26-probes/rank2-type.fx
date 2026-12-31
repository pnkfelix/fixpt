;; EMBEDDING.md, entry 7: a parameter of `poly` type over a `type` binder.
;; Checks, and runs to 5.
(define* app-id (poly ((τ type)) (subr pure ((poly ((g type)) (subr pure (g) g)) τ) τ))
  (plambda ((τ type)) (lambda (id x) ((proj id τ) x))))
(define* my-id (poly ((g type)) (subr pure (g) g)) (plambda ((g type)) (lambda (x) x)))
((proj app-id int) my-id 5)
