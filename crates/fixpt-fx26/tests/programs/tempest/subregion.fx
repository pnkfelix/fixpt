; Rejected: `@tempest/history` is a test's own too.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(define h2 (ref (listof int acyclic) @tempest/history) (new nil))
(car (get h2))
