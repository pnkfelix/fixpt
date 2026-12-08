; Rejected: what a procedure gives is not built by the `placing-in`, which
; never copies: the procedure would take the place.
(define some (subr pure (int) (sumof (#:some int))) (lambda (n) (sum #:some n)))
(define f (subr (read (globals some)) (int) int)
  (lambda (n) (letrena r (begin (placing-in r (some n)) 0))))
