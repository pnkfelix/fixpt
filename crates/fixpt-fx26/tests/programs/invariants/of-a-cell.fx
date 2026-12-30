; Rejected: an invariant of a cell that may be written.
(define c (ref int @c) (new 0))
(define-generative t int #:seal up #:unseal down #:invariant (x (<= (get c) x)) #:witness 3)
