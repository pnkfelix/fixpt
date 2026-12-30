; Rejected: `ghost` code may not leave.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define t (escape-tag int int @e) (make-escape-tag))
(prompt t (begin (ghost (escape t 1)) 2) (lambda ((v int)) v))
