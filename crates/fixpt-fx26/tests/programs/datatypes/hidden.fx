; Accepted: a hidden group of a module, its values used inside.
(define m
  (module
    (hide (define-datatypes #:generative (t (a int) (b u)) (u (c t) (d))))
    (define f (subr pure (int) int)
      (lambda (n) (tagcase (b (c (a n))) (a (k) k)
                    (b (x) (tagcase x (c (y) (tagcase y (a (k) (+ k 1)) (b (z) 0))) (d () 0))))))))
(with m (f 6))
