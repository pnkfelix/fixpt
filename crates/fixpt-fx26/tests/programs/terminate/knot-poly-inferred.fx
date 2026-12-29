; Rejected: as `knot-poly.fx`, its description found, not written.
(define-effect ce (maxeff (alloc @c) (read @c) (write @c)))
(define go
  (poly ((k type))
    (subr ce ((subr pure ((subr (read @c) () int)) k) (subr (read @c) (k) int)) int))
  (plambda ((k type))
    (lambda (up run)
      (let ((r (the (ref k @c) (new (up (lambda () 1))))))
        (begin (set r (up (lambda () (run (get r))))) (run (get r)))))))
(go (the (subr pure ((subr (read @c) () int)) (subr (read @c) () int)) (lambda (f) f))
    (the (subr (read @c) ((subr (read @c) () int)) int) (lambda (x) (x))))
