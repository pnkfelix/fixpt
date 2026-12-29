; Rejected: a definition after the datatype's own is not inside it.
(define-datatype t #:generative (a int))
(define f (subr pure (t) (sumof (a (productof (1 int))))) (lambda (x) x))
