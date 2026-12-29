; Rejected: `a` left of an arrow in `forest`, by way of `tree`.
(define-datatypes #:generative
  ((tree (a type +)) (leaf a) (node (forest a)))
  ((forest (a type +)) (fnil) (fcons (subr pure (a) int) (forest a))))
