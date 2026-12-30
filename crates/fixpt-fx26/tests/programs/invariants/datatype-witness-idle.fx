; Rejected: a witness of a type with no invariant.
(define-datatype pos #:generative #:witness (pos-of 1) (pos-of (n : int)))
