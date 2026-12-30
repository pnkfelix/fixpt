; Unverified
;;; `take` may make a count negative.
(define-generative count int
  #:seal up #:unseal down #:invariant (n (<= 0 n)) #:witness 0)
(define take
  (subr (read (globals up down)) ((a : count) (b : count)) count)
  (lambda (a b) (up (- (down a) (down b)))))
