; Rejected: only its constructors make a generative datatype's value.
(define-datatype t #:generative (a int))
(define x t (sum a (product (1 3))))
