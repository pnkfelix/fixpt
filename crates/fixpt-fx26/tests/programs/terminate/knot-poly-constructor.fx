; Rejected: as `knot-poly.fx`, of a type constructor's variable.
(define-effect ce (maxeff (alloc @c) (read @c) (write @c)))
(define go
  (poly ((f (=> (type) type)))
    (subr ce
          ((subr pure ((subr (read @c) () int)) (f int)) (subr (read @c) ((f int)) int)) int))
  (plambda ((f (=> (type) type)))
    (lambda (up run)
      (let ((c (the (ref (f int) @c) (new (up (lambda () 1))))))
        (begin (set c (up (lambda () (run (get c))))) (run (get c)))))))
((proj go (dlambda ((a type)) (subr (read @c) () a))) (lambda (f) f) (lambda (x) (x)))
