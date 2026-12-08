; Rejected: a sum built before, named by a variable, is not built by the
; `placing-in`, which never copies.
(letrena r (let ((s (sum #:a 1))) (begin (placing-in r s) 0)))
