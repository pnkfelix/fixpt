; Rejected: a parameter used the other way within what a module gives.
(define m (module (define-type (f (a type)) (subr pure (a) int))))
(define-generative (k (a type +)) ((select m f) a) #:seal up #:unseal down)
