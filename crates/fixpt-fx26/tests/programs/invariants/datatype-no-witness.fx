; Rejected: no value is said to be there.
(define-datatype pos #:generative (pos-of (n : int) #:invariant (< 0 n)))
