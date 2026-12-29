; Rejected: nor read one in a procedure whose type says so.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(define f (subr (read @tempest) () int) (lambda () (get hist)))
(f)
