; Rejected: `tempest` code with a ghost write in it.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(tempest (ghost (set moves 1)))
