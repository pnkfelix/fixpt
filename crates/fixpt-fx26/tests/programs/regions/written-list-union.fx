; Rejected: a list at a region that can be written is not a union of `nil`
; and pairs whose tail is the union: written through it, an `int` could be
; put where the list expects a list (TODO.md §361). Said why.
(define-type v (mu w (oneof int (oneof nil (pairof w w @t)))))
(define a v (the (listof v @t) (list 1 2)))
