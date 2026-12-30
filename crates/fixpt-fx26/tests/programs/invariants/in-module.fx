; Rejected: a module's type, not yet.
(define m
  (module
    (define-generative t int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 3)
    (define z t (up 1))))
