; Rejected: only `rep-of` makes a rep (TODO.md §357); a datum written as a
; description is none, so the printer never reads a value by a description
; of another type.
(define ok (subr (io stdout) () unit) (lambda () (display/type (rep-of int) 7)))
(define bad (subr (io stdout) () unit) (lambda () (display/type '(5 (x 1)) 7)))
