; Verified
;;; A count is never negative: `add` need say nothing of it.
(define-generative count int
  #:seal up #:unseal down #:invariant (n (<= 0 n)) #:witness 0)
(define add
  (subr (read (globals up down)) ((a : count) (b : count)) count)
  (lambda (a b) (up (+ (down a) (down b)))))
(define value
  (subr (read (globals down)) ((a : count)) int (ensures r (<= 0 r)))
  (lambda (a) (down a)))
(assert (<= 0 (value (add (up 2) (up 3)))))
