; Rejected: as `knot-poly.fx`, of an effect variable given one that reads.
(define-effect ce (maxeff (alloc @c) (read @c) (write @c)))
(define go
  (poly ((e effect))
    (subr (maxeff ce e) ((subr pure ((subr (maxeff e (read @c)) () int)) (subr e () int))) int))
  (plambda ((e effect))
    (lambda (up)
      (let ((c (the (ref (subr e () int) @c) (new (up (lambda () 1))))))
        (begin (set c (up (lambda () ((get c))))) ((get c)))))))
((proj go (read @c)) (lambda (f) f))
