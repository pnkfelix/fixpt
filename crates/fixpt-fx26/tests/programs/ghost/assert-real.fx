; Rejected: an `assert` in real code runs, so names no ghost cell.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(assert (= (get moves) 0))
