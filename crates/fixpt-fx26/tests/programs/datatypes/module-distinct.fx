; Rejected: one module's datatype for another's of the same text.
(define mk
  (subr pure () (moduleof (abs t type)
                              (val a (subr pure (int) t)) (val f (subr pure (t) int))))
  (lambda () (module (define-datatype t #:generative (a int))
                     (define f (subr pure (t) int) (lambda (x) (tagcase x (a (n) n)))))))
(define m (mk))
(define n (mk))
(with m (f ((with n a) 1)))
