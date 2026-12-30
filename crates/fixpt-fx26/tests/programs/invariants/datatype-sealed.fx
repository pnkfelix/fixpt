; Rejected: a `#:seal` would make one that owes nothing.
(define-datatype pos #:generative #:seal up #:witness (pos-of 1)
  (pos-of (n : int) #:invariant (< 0 n)))
