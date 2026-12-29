; Accepted: a macro whose template is a `tempest`.
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (write @tempest)) () unit)
  (lambda () (tempest (set hist (+ (get hist) 1)))))
(define-syntax log! (syntax-rules ((_ c n) (tempest (set c (+ (get c) n))))))
(begin (log! hist 3) (get real))
