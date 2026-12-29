; Accepted: a module keeps a test's cell to itself.
(define m
  (moduleof (val bump! (subr (maxeff (read @globals) (write @tempest) spin) () unit)))
  (module
    (define c (ref int @tempest) (new 0))
    (define* bump!
      (subr (maxeff (write @tempest) spin) () unit)
      (lambda () (tempest (set c 5))))))
(with m (bump!))
