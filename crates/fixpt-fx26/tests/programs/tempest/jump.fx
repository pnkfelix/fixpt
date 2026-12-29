; Rejected: `tempest` code may not jump out: the code after it would be skipped
; in tests alone.
(define tag (prompt-tag int int pure @p) (make-continuation-prompt-tag))
(define* f (subr (goto @p) () unit) (lambda () (tempest (abort-current-continuation tag 1))))
