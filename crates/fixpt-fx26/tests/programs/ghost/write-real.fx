; Rejected: `ghost` code writes what real code reads.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(ghost (set real 1))
