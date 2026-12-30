; Rejected: an invariant of a cell in the value itself.
(define-generative t
  (ref int @c)
  #:seal
  up
  #:unseal
  down
  #:invariant
  (x (<= 0 (get x)))
  #:witness
  (new 3))
