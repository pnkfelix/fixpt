; Accepted: a `tempest` where a `unit` is expected, in an arm.
(define* f (subr pure (int) unit) (lambda (n) (if (> n 3) (tempest (assert (> n 2))) #u)))
(f 9)
