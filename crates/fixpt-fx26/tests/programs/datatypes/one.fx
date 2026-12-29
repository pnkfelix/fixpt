; Accepted: one generative datatype, its conversions named, an `else` arm
; given the datatype itself.
(define-datatype shape #:generative #:unseal shape-view #:seal shape-of
  (circle int) (square int) (dot))
(define area (subr pure (shape) int)
  (lambda (s) (tagcase s (circle (r) (* 3 (* r r))) (square (w) (* w w)) (else x 0))))
(define* same (subr pure (shape) shape)
  (lambda (s) (tagcase s (dot () (circle 1)) (else x x))))
(define viewed (sumof (circle (productof (1 int))) (square (productof (1 int))) (dot (productof)))
  (shape-view (square 5)))
(+ (area (same (dot))) (area (shape-of viewed)))
