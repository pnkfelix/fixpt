; Rejected: as `variance-group`, the member that does not bear it out first.
(define-datatypes #:generative
  ((forest (a type +)) (fnil) (fcons (subr pure (a) int) (tree a)))
  ((tree (a type +)) (leaf a) (node (forest a))))
