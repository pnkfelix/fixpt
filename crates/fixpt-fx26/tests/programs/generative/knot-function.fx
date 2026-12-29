; Rejected: `h` keeps what `f` makes of `t`, here a reference at `@c`.
(define-generative (h (f (=> (type) type)) (t type)) (f t) #:seal up #:unseal down)
(define-type T (subr (read @c) () int))
(define* f (subr pure ((h (dlambda ((x type)) (ref x @c)) T)) int) (lambda (x) 1))
