; Rejected: the region is mentioned still, through both names.
(define-datatypes #:generative
  ((tree (r region)) (leaf (ref int r)) (node (forest r)))
  ((forest (r region)) (fnil) (fcons (tree r) (forest r))))
(define f (subr pure () (forest @q))
  (lambda () (letregion l (fcons (leaf (new 1)) (the (forest l) (fnil))))))
