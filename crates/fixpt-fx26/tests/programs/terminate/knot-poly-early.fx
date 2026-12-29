; Rejected: as `knot-poly.fx`, `k` given before the region is: a constructor,
; whose own parameter the region may be.
(define-type kk (dlambda ((s region)) (subr (read s) () int)))
(define go
  (poly ((k (=> (region) type)))
    (subr pure
          ((poly ((s region)) (subr pure ((subr (read s) () int)) (k s)))
           (poly ((s region)) (subr (read s) ((k s)) int)))
          (poly ((r region)) (subr (maxeff (alloc r) (read r) (write r)) () int))))
  (plambda ((k (=> (region) type)))
    (lambda (up run)
      (plambda ((r region))
        (lambda ()
          (let ((c (the (ref (k r) r) (new ((proj up r) (lambda () 1))))))
            (begin
              (set c ((proj up r) (lambda () ((proj run r) (get c)))))
              ((proj run r) (get c)))))))))
((proj ((proj go kk)
        (plambda ((s region)) (lambda (f) f))
        (plambda ((s region)) (lambda (f) (f)))) @c))
