; Rejected: a generative type names a later one only in its group.
(define-datatype one #:generative (a two))
(define-datatype two #:generative (b))
