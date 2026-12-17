; Rejected: `#:show` is given to a type binder alone (TODO.md §359).
(define f (poly ((r region #:show "x")) (subr pure () unit))
  (plambda ((r region #:show "x")) (lambda () #u)))
