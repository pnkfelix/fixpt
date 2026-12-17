; Rejected: a `plambda`'s binder shows as the one of the `poly` it is checked
; against does: `#:show` is part of the type (TODO.md §359).
(define f (poly ((t type #:show "x")) (subr pure (t) t)) (plambda ((t type)) (lambda (y) y)))
