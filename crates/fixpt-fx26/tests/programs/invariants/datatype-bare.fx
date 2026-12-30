; Rejected: a constructor alone makes one, which owes the invariant.
(define-datatype pos #:generative #:witness (pos-of 1)
  (pos-of (n : int) #:invariant (< 0 n)))
(the pos (sum #:pos-of (product (1 0))))
