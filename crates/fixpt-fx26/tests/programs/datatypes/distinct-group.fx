; Rejected: two of a group are two types, though the same inside.
(define-datatypes #:generative (one (a int)) (two (b int)))
(define f (subr pure (one) int) (lambda (x) (tagcase x (a (n) n))))
(f (b 3))
