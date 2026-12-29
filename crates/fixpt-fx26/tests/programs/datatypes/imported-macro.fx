; Accepted: a module's macro that names a group's types and constructors.
(define m
  (module
    (define-datatypes #:generative
      ((tree (a type)) (leaf a) (node (forest a)))
      ((forest (a type)) (fnil) (fcons (tree a) (forest a))))
    (define-syntax twig (macro (_ expr) expr)
      (syntax-rules ((_ x) (the (tree int) (node (fcons (leaf x) (fnil)))))))))
(define t ((select m tree) int) (with m (twig 3)))
