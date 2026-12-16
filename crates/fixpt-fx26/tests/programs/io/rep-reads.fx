; Rejected: a rep of a box in region `r` is a `(rep (ref int r) (read r))`
; (TODO.md §357), so a procedure printing through one must say `(read r)`.
(define ok (poly ((r region)) (subr (maxeff (io stdout) (read r)) ((ref int r)) unit))
  (lambda (c) (display/type (rep-of (ref int r)) c)))
(define bad (poly ((r region)) (subr (io stdout) ((ref int r)) unit))
  (lambda (c) (display/type (rep-of (ref int r)) c)))
