;;; What `values_drawn_satisfy_their_invariants` (`spec_tests.rs`) tests.
(define-generative t int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 0)
(define-generative u t #:seal up-u #:unseal down-u)
(define f
  (subr (read (globals down down-u)) ((a : t) (b : u)) unit)
  (lambda (a b) (begin (assert (<= 0 (down a))) (assert (<= 0 (down (down-u b)))))))
