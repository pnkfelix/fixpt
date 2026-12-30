; Rejected: a witness is what one of its constructors makes.
(define-datatype pos #:generative #:witness (abs 1)
  (pos-of (n : int) #:invariant (< 0 n)))
