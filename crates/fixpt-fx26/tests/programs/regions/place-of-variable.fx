; Rejected: `place-of` takes a region constant; a place variable is its
; place's value already.
(letrena r (begin (place-of r) 0))
