; Rejected: a test runs, so may not read what is never made.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(tempest (set seen (get moves)))
