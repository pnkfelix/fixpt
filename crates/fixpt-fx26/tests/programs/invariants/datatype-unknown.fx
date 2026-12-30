; Rejected: `m` names no member.
(define-datatype pos #:generative #:witness (pos-of 1)
  (pos-of (n : int) #:invariant (< 0 m)))
