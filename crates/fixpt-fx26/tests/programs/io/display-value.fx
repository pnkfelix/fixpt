; Rejected: `display` is a form, named only to call it (TODO.md §360): a
; value of it would print by no type, which no machine can.
(define h (subr (io stdout) (int) unit)
  (lambda (n) (let ((p display)) (p n))))
