; Rejected: a type with parameters, not yet.
(define-datatype (box (a type)) #:generative #:witness (bx 1)
  (bx (x : a) (m : int) #:invariant (< 0 m)))
