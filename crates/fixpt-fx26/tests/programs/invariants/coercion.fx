; Rejected: no proof coerces every integer by a seal that takes only some.
(define-generative t int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 3)
(define* c (proves (<= int t)) (lambda (x) (up x)))
(define f (subr pure () t) (lambda () -4))
(define g (subr (read (globals down f)) () unit) (lambda () (assert (<= 0 (down (f))))))
(g)
