; Accepted: kept through two names, a procedure that says `spin`, or reads elsewhere.
(define-generative (cell (t type) (r region)) (ref t r) #:seal up-cell #:unseal down-cell)
(define-generative (keeper (t type)) (cell t @c) #:seal up-keeper #:unseal down-keeper)
(define* f
  (subr pure ((keeper (subr (maxeff spin (read @c)) () int)) (keeper (subr (read @d) () int))) int)
  (lambda (x y) 1))
(define-type wide (subr pure ((keeper (subr (maxeff spin (read @c)) () int))) int))
