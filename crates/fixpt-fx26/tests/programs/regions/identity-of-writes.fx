; Rejected: a witness comparing a part by identity writes its region
; (`TODO.md` §324), so a procedure that makes one says so.
(define mk (subr (alloc @t) () (mapping (ref int @k) int @t))
  (lambda () (make-mapping (identity-of (ref int @k)))))
