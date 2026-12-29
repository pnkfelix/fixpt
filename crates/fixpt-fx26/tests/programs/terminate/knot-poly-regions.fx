; Rejected: `go` keeps at `r` what reads `@c`; given `@c` for `r`, the two
; are one region.
(define-effect ce (maxeff (alloc @c) (read @c) (write @c)))
(define go
  (poly ((r region))
    (subr (maxeff (alloc r) (write r) (read r) (read @c))
          ((subr pure ((subr (read r) () int)) (subr (read @c) () int))) int))
  (plambda ((r region))
    (lambda (up)
      (let ((c (the (ref (subr (read @c) () int) r) (new (lambda () 1)))))
        (begin
          (set c (up (lambda () (let ((f (the (ref (subr (read @c) () int) r) c))) 1))))
          ((get c)))))))
((proj go @c) (lambda (f) f))
