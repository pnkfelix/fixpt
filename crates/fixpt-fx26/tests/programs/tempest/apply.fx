; Rejected: nor put one in a list given to `apply`.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(apply (lambda (c) (get c)) (cons hist nil))
