; Rejected: an unmarked parameter is invariant, whatever its variants say.
(define-datatype (box (a type)) #:generative (boxed a))
(define f (subr pure ((box (union int bool))) int) (lambda (t) 1))
(define g (subr pure ((box int)) int) (lambda (t) (f t)))
