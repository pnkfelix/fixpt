; Rejected: a module's, not yet.
(define m
  (module
    (define-datatype pos #:generative #:witness (pos-of 1)
      (pos-of (n : int) #:invariant (< 0 n)))))
