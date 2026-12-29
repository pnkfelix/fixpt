; Rejected: self-application by way of two names says it may not end.
(define-datatypes #:generative
  (d (lam c))
  (c (code (subr pure (d) d))))
(define apply (subr pure (d d) d)
  (lambda (f x) (tagcase f (lam (g) (tagcase g (code (h) (h x)))))))
(define omega (subr pure (d) d) (lambda (x) (apply x x)))
(omega (lam (code omega)))
