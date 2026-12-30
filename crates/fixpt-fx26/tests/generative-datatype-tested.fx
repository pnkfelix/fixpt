;;; What `a_program_with_a_generative_datatype_is_tested` (`spec_tests.rs`)
;;; tests.
(define-datatypes #:generative
  (tree (leaf int) (node forest))
  (forest (fnil) (fcons tree forest)))
(define twice (subr pure ((n : int)) int (ensures r (= r (+ n n)))) (lambda (n) (+ n 1)))
