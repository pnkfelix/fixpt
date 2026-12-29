; Accepted: as `knot`, the procedure saying `spin`.
(define-datatypes #:generative
  (one (a (ref two @c)))
  (two (b) (c (subr (maxeff spin (read @c)) (one) int))))
