; Rejected: a procedure kept in `@c`, by way of two names, reads `@c`.
(define-datatypes #:generative
  (one (a (ref two @c)))
  (two (b) (c (subr (read @c) (one) int))))
