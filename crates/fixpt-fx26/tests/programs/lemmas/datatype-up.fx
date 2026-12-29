;;; `tree-up.fx`'s lemma for a generative datatype: its proof sees through
;;; the datatype's conversions, from sources and from a program's `.fasl`.
(define-datatype (tree (a type)) #:generative #:seal up-tree #:unseal down-tree
  (leaf a) (node (tree a) (tree a)))
(define* tree-up (proves (poly ((a type) (b type)) (<= (tree a) (tree b)) (<= a b)))
  (lambda (f t)
    (up-tree (tagcase (down-tree t)
               (leaf (x) (sum #:leaf (product (1 (f x)))))
               (node (l r) (sum #:node (product (1 (tree-up f l)) (2 (tree-up f r)))))))))
(define small (tree (sumof (#:x int))) (leaf (sum #:x 1)))
(define wide (tree (sumof (#:x int) (#:y bool))) small)
