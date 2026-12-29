; Accepted: a procedure of any region reads one, called in a `tempest`.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(define rd
  (poly ((r region)) (subr (read r) ((ref int r)) int))
  (plambda ((r region)) (lambda (c) (get c))))
(tempest (assert (>= (rd hist) 0)))
