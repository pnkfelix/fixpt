; Rejected: as `knot-through.fx`, the type found, not written.
(define-generative (cell (t type) (r region)) (ref t r) #:seal up-cell #:unseal down-cell)
(define-generative (keeper (t type)) (cell t @c) #:seal up-keeper #:unseal down-keeper)
(define* mk (poly ((t type)) (subr (alloc @c) (t) (keeper t)))
  (lambda (x) (up-keeper (up-cell (new x)))))
(define* f (subr (alloc @c) ((subr (read @c) () int)) int) (lambda (g) (begin (mk g) 1)))
