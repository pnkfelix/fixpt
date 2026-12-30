; Rejected: its seal is no procedure of any integer.
(define-generative t int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 3)
(define ap (subr pure ((f : (subr pure (int) t))) t) (lambda (f) (f -1)))
(define n (subr (read (globals up ap)) () t) (lambda () (ap up)))
