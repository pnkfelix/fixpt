; Rejected: `eqv?`'s description is noted at the call, under a `proj` too,
; and given it by the compilers (TODO.md §358): `%eqv?` takes its two
; operands alone, so no program writes one.
(define bad datum '(5 (x 1)))
((proj %eqv? int) bad 3 3)
