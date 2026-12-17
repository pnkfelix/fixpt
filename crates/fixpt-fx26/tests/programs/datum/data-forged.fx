; Rejected: `(data->bytes T x)`'s data description is noted at the call and
; given it by the compilers (TODO.md §358): `%data->bytes` takes the value
; alone, so no program writes one.
(define bad datum '(5 (x 1)))
((proj %data->bytes int) bad 7)
