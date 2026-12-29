; Rejected: a cell reached through a `tempest` region is still at its own.
(define real (ref int @r) (new 0))
(define h3 (ref (ref int @r) @tempest) (new real))
(tempest (set (get h3) 9))
