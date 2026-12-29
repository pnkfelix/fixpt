; Accepted: a tree and its forest, new types made together, walked by a pure
; pair of procedures; no conversion named, none needed.
(define-datatypes #:generative
  ((tree (a type +)) (leaf a) (node (forest a)))
  ((forest (a type +)) (fnil) (fcons (tree a) (forest a))))
(define sum-tree (subr pure ((tree int)) int)
  (letrec
      ((one (subr pure ((tree int)) int)
         (lambda (t) (tagcase t (leaf (n) n) (node (f) (all f)))))
       (all (subr pure ((forest int)) int)
         (lambda (f) (tagcase f (fnil () 0) (fcons (t more) (+ (one t) (all more)))))))
    one))
(sum-tree (node (fcons (leaf 1) (fcons (node (fcons (leaf 20) (fnil))) (fcons (leaf 300) (fnil))))))
