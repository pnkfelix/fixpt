; Rejected: printing a box reads its region (TODO.md §357), so a procedure
; that writes one in region `r` must say `(read r)`.
(define ok (poly ((r region)) (subr (maxeff (io stdout) (read r)) ((ref int r)) unit))
  (lambda (c) (write c)))
(define bad (poly ((r region)) (subr (io stdout) ((ref int r)) unit))
  (lambda (c) (write c)))
