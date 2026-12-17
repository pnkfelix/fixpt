; Rejected: a module's abstract type sealed again shows as it did: `#:show` is part
; of the type (TODO.md §359).
(define gen (module (define-generative cnt int #:seal up #:unseal down #:show "c")
                    (define zero cnt (up 0))))
(define again (the (moduleof (abs cnt type) (val zero cnt)) gen))
