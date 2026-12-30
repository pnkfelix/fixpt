; Rejected: `ghost` code must end: a proof after a loop is of nothing.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* loop (subr (maxeff spin (read (globals loop))) () unit) (lambda () (loop)))
(ghost (loop))
