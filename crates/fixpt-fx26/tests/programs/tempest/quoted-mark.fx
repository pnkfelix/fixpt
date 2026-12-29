; Rejected: a program's `|§tempest|` is not the front end's.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(let ((|§tempest| #u)) (get hist))
