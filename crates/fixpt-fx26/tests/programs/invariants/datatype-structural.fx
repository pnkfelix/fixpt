; Rejected: a structural type's values are any code's to make.
(define-datatype pos (pos-of (n : int) #:invariant (< 0 n)))
