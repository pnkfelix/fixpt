; Rejected: the module `mk` gives hides `t`, given a type that reads `@c`.
(define mk
  (poly ((t type))
    (subr pure ()
          (moduleof (abs k type) (val up (subr pure (t) k)) (val down (subr pure (k) t)))))
  (plambda ((t type))
    (lambda ()
      (module
        (define-type k t)
        (define up (subr pure (t) k) (lambda (x) x))
        (define down (subr pure (k) t) (lambda (x) x))))))
(define m ((proj mk (subr (read @c) () int))))
(with m
  (let* ((down1 down) (up1 up) (r (the (ref k @c) (new (up1 (lambda () 1))))))
    (begin (set r (up1 (lambda () ((down1 (get r)))))) ((down1 (get r))))))
