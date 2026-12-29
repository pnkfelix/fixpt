; Rejected: `tempest` code runs only in tests, so it may not write what other
; code reads.
(define real (ref int @r) (new 0))
(define* f (subr (write @r) () unit) (lambda () (tempest (set real 1))))
