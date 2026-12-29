; Rejected: two generative datatypes of one shape are two types.
(define-datatype one #:generative (a int))
(define-datatype two #:generative (b int))
(define f (subr pure (one) int) (lambda (x) 1))
(f (b 3))
