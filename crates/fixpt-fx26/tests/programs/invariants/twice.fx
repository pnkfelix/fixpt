; Rejected: two invariants.
(define-generative t
  int
  #:seal
  up
  #:unseal
  down
  #:invariant
  (x (<= 0 x))
  #:witness
  3
  #:invariant
  (x (<= 1 x))
  #:witness
  3)
