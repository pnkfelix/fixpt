; Accepted
;;; Each member of a group with its own witness, owed once every constructor
;;; there is, is defined: `tree`'s is made of a `kids`.
(define-datatypes #:generative
  (tree #:witness (node 0 (none)) (node (n : int) (ks : kids) #:invariant (<= 0 n)))
  (kids (none) (more tree kids)))
(node 3 (more (node 4 (none)) (none)))
