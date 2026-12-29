; Accepted: a constructor's name bound nearer, and a tag used by two types.
(define-datatype p #:generative (l int) (r int))
(define-datatype q #:generative (l2 int) (r2 p))
(define f (subr pure (q) int)
  (lambda (x) (tagcase x (l2 (n) n) (r2 (y) (tagcase y (l (l) l) (r (r) (- 0 r)))))))
(+ (f (r2 (r 4))) (f (l2 9)))
