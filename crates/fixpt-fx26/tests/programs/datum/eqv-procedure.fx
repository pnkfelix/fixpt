; Rejected: `eqv?` compares as a table does, and no table compares
; procedures (`TODO.md` §322).
(eqv? (lambda ((x int)) x) (lambda ((x int)) x))
