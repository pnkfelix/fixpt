; Rejected: a type with parameters, not yet.
(define-generative (t (a type))
  (listof a acyclic)
  #:seal
  up
  #:unseal
  down
  #:invariant
  (x (<= 0 1))
  #:witness
  nil)
