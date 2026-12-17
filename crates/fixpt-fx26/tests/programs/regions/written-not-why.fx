; Rejected: a pair's head is not the type expected, covariant or not; no
; word of what can be written.
(define p (pairof int int @t) (the (pairof string int @t) (cons "x" 2)))
