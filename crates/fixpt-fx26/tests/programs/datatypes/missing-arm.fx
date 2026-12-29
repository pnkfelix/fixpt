; Rejected: a `tagcase` covers the variants recorded.
(define-datatype t #:generative (a int) (b))
(define f (subr pure (t) int) (lambda (x) (tagcase x (a (n) n))))
