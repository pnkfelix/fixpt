; Rejected: `%eqv?`, under a `proj` too, takes an `(identity T)`, which only
; a form makes where it is checked (TODO.md §358, §360): a datum is none, so
; no program writes one.
(define bad datum '(5 (x 1)))
((proj %eqv? int) bad 3 3)
