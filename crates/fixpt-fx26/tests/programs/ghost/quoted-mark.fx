; Rejected: a program's `|§ghost|` is not the front end's.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(let ((|§ghost| #u)) (get moves))
