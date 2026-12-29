; Rejected: `forest` is invariant, so `tree` cannot vary with what it gives it.
(define-datatypes #:generative
  ((tree (a type +)) (leaf a) (node (forest a)))
  ((forest (a type)) (fnil) (fcons (subr pure (a) int) (tree a))))
