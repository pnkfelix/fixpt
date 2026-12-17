; Rejected: an array's elements are invariant. Said why.
(define a (arrayof int @t) (the (arrayof (nat 1) @t) (make-array 2 1)))
