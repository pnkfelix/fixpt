; Rejected: no parameter says `@c`, but the effect of reading it does.
(define-datatypes #:generative
  (tree (leaf (ref int @c)) (node forest))
  (forest (fnil) (fcons tree forest)))
(define f (subr pure (tree) int)
  (lambda (t) (tagcase t (leaf (r) (get r)) (node (f) 0))))
