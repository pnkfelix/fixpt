; Rejected: a witness by identity at a region variable, made where that
; region is `const`, would compare frozen data by identity, so making it
; writes frozen data (`TODO.md` §324).
(define mk (poly ((r region)) (subr (write r) () (identity (pairof int int r))))
  (lambda () (identity-of (pairof int int r))))
(define w (identity (pairof int int const)) ((proj mk const)))
