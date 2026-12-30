; Accepted: a count, never negative, and what takes only counts.
(define-generative count int #:seal up #:unseal down #:invariant (n (<= 0 n)) #:witness 0)
(define add
  (subr (read (globals up down)) ((a : count) (b : count)) count)
  (lambda (a b) (up (+ (down a) (down b)))))
(down (add (up 2) (up 3)))
