; Accepted: a module's group of types with parameters.
(define m
  (module
    (define-datatypes #:generative
      ((tree (a type)) (leaf a) (node (forest a)))
      ((forest (a type)) (fnil) (fcons (tree a) (forest a))))
    (define-rec
      (size-tree (poly ((a type)) (subr pure ((tree a)) int))
        (plambda ((a type)) (lambda (t) (tagcase t (leaf (n) 1) (node (f) (size-forest f))))))
      (size-forest (poly ((a type)) (subr pure ((forest a)) int))
        (plambda ((a type)) (lambda (f) (tagcase f (fnil () 0)
                      (fcons (t more) (+ (size-tree t) (size-forest more))))))))))
(with m (size-tree (the (tree int) (node (fcons (leaf 1) (fcons (leaf 41) (fnil)))))))
