; Accepted: a `tempest` in a `tempest`.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(define* f
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (tempest (note!)) (set hist 2))))
(f)
