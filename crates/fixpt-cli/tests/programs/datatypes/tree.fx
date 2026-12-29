(define-datatypes #:generative
  ((tree (a type)) (leaf a) (node (forest a)))
  ((forest (a type)) (fnil) (fcons (tree a) (forest a))))
(define sum-tree (subr pure ((tree int)) int)
  (letrec
      ((one (subr pure ((tree int)) int)
         (lambda (t) (tagcase t (leaf (n) n) (node (f) (all f)))))
       (all (subr pure ((forest int)) int)
         (lambda (f) (tagcase f (fnil () 0) (fcons (t more) (+ (one t) (all more)))))))
    one))
