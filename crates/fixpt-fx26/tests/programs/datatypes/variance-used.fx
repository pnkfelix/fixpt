; Accepted: a covariant group's type at a smaller argument used at a larger.
(define-datatypes #:generative
  ((tree (a type +)) (leaf a) (node (forest a)))
  ((forest (a type +)) (fnil) (fcons (tree a) (forest a))))
(define f (subr pure ((tree (union int bool))) int) (lambda (t) 1))
(define* g (subr pure ((tree int)) int) (lambda (t) (f t)))
(g (leaf 3))
