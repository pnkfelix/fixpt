; Unverified
;;; A type no value is of would prove anything of ghost code that fails: so
;;; one value is owed, and there is none here.
(define-generative none int
  #:seal up #:unseal down #:invariant (n (< n n)) #:witness 0)
(define f
  (subr (read (globals down)) () unit)
  (lambda () (begin (ghost (down (the none (error "none")))) (assert #f))))
