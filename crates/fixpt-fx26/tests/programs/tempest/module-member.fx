; Rejected: nor name one a module gives.
(define m
  (module
    (define c (ref int @tempest) (new 0))
    (define bump! (subr (write @tempest) () unit) (let ((d (tempest 1))) (lambda () #u)))))
(get (with m c))
