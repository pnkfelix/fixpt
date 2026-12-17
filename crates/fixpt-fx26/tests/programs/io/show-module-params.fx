; Rejected: a module's generative type of parameters shows no `#:show` (TODO.md §359).
(define m (module (define-generative (g (a type)) a #:seal up #:unseal down #:show "g")
                  (define z int 0)))
