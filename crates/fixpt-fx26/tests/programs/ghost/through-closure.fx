; Rejected: a closure over a ghost cell is a way to it.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* peek (subr (read @ghost) () int) (lambda () (get moves)))
(peek)
