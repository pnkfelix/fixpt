; Unverified
;;; What an invariant calls, defined again, is another function: what is
;;; sealed after it satisfies the first.
(define ok? (subr pure (int) bool) (lambda (x) (<= 0 x)))
(define-generative count int
  #:seal up #:unseal down #:invariant (n (ok? n)) #:witness 0)
(define check (subr (read (globals down ok?)) ((a : count)) unit)
  (lambda (a) (assert (ok? (down a)))))
(define ok? (subr pure (int) bool) (lambda (x) #t))
(check (up -1))
