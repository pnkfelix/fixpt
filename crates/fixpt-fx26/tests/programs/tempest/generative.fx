; Rejected: a type whose representation names `@tempest` itself: its conversions
; would be code outside a `tempest` that names one.
(define-generative g (ref int @tempest) #:seal up-g #:unseal down-g)
(define x g (up-g (new 0)))
(get (down-g x))
