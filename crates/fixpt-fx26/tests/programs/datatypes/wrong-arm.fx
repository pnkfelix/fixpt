; Rejected: a `tagcase`'s arms are the datatype's variants.
(define-datatype t #:generative (a int) (b))
(define f (subr pure (t) int) (lambda (x) (tagcase x (a (n) n) (b () 0) (c () 1))))
