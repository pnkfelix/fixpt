; Rejected: a `tempest` must end: a test would hang where a build does not.
(define-rec (loop (->* () int) (lambda () (loop))))
(define* f (subr spin () unit) (lambda () (tempest (loop))))
