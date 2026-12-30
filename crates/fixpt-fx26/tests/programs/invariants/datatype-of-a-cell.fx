; Rejected: an invariant that reads a cell would not hold for long.
(define-datatype c #:generative #:witness (c-of (the (ref int @=heap) (new 1)))
  (c-of (r : (ref int @=heap)) #:invariant (< 0 (get r))))
