;;; What `a_datatypes_values_drawn_satisfy_its_invariants` (`spec_tests.rs`)
;;; tests: a tree's every key, at every depth.
(define-datatype tree #:generative
  (empty)
  (node (key : int) (left : tree) (right : tree) #:invariant (<= 0 key)))
(define f
  (subr pure ((t : tree)) unit)
  (lambda (t)
    (tagcase t
      (empty () #u)
      (node (k l r)
        (begin
          (assert (<= 0 k))
          (tagcase l (empty () #u) (node (k l r) (assert (<= 0 k)))))))))
