; Rejected: a `define-generative`'s `#:show` (and `#:identity-via-rep`) after its
; conversions, as the kernel reads its shape (TODO.md §359).
(define-generative g int #:show "x" #:seal up #:unseal down)
