; Rejected: nor to one of any type.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(define idt (poly ((t type)) (subr pure (t) t)) (plambda ((t type)) (lambda (x) x)))
(get (idt hist))
