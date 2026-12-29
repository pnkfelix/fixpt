; Rejected: as `knot-poly.fx`, the procedure that reads given back within a
; reference, whose type may not change: so the instantiation is refused, and
; not made to say `spin`.
(define-type t (subr (read @c) () int))
(define mk
  (poly ((k type))
    (subr (maxeff (alloc @c) (alloc @d)) (k)
          (ref (productof (g (subr (read @c) () k)) (s (subr (write @c) (k) unit))) @d)))
  (plambda ((k type))
    (lambda (x)
      (let ((c (the (ref k @c) (new x))))
        (new (product (g (lambda () (get c))) (s (lambda (y) (set c y)))))))))
(define p
  (ref (productof (g (subr (read @c) () t)) (s (subr (write @c) (t) unit))) @d)
  ((proj mk t) (lambda () 1)))
(define loop
  (subr (maxeff (read @d) (read @c) (write @c) (read (globals p))) () int)
  (lambda ()
    (let* ((q (get p)) (g (extract q g))) (begin ((extract q s) (lambda () ((g)))) ((g))))))
(loop)
