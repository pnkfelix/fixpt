; Rejected: nor by an unseal, which says more than that it is the identity.
(define-generative t int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 3)
(define* c (proves (<= t int)) (lambda (x) (down x)))
