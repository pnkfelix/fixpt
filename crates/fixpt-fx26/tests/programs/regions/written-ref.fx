; Rejected: a reference's contents are the type expected, not one within it,
; since what is written through one type is read through the other. Said why.
(define r (ref int @r) (the (ref (nat 3) @r) (new 3)))
