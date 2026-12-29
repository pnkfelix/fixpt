; Rejected: a knot behind a `select`, seen once the module is known.
(define m (module (define-type f (subr (read @c) () int))))
(define-generative k (ref (select m f) @c) #:seal up #:unseal down)
