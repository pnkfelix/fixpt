; Accepted: a module's datatype over an outer one's.
(define-datatype out #:generative (o int))
(define m (module
  (define-datatypes #:generative (t (a out) (b u)) (u (c t) (d)))
  (define n (module (define-datatype v #:generative (w t))
    (define get (subr pure (v) int)
      (lambda (x) (tagcase x (w (y) (tagcase y (a (z) (tagcase z (o (n) n))) (b (u1) 0))))))))
  (define r int (with n (get (w (a (o 11))))))))
(with m r)
