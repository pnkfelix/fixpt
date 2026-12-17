; Rejected: a pair's head at a region that can be written is invariant.
; Said why, and where.
(define p (pairof int int @t) (the (pairof (nat 1) int @t) (cons 1 2)))
