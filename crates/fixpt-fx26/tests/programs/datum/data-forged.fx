; Rejected: `%data->bytes` takes a `(datarep T)`, which only the data forms
; make where they are checked (TODO.md §358, §360): a datum is none, so no
; program writes one.
(define bad datum '(5 (x 1)))
((proj %data->bytes int) bad 7)
