; Rejected: a `define-generative` of a sum records no variants.
(define-generative t (sumof (a int) (b int)) #:seal up #:unseal down)
(define f (subr pure (t) int) (lambda (x) (tagcase x (a n n) (b n n))))
