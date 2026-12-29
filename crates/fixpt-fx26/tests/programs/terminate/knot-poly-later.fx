; Rejected: as `knot-poly.fx`, `k` given first, reading `@c`, and `@c` given
; later for the region it is kept at.
(define-type rd (subr (read @c) () int))
(define go
  (poly ((k type))
    (subr pure
          ((subr pure (rd) k) (subr (read @c) (k) int))
          (poly ((r region))
            (subr (maxeff (alloc r) (read r) (write r) (read @c))
                  ((subr pure ((subr (maxeff (read @c) (read r)) () int)) rd)) int))))
  (plambda ((k type))
    (lambda (up run)
      (plambda ((r region))
        (lambda (as)
          (let ((c (the (ref k r) (new (up (lambda () 1))))))
            (begin (set c (up (as (lambda () (run (get c)))))) (run (get c)))))))))
((proj ((proj go rd) (lambda (f) f) (lambda (f) (f))) @c) (lambda (f) f))
