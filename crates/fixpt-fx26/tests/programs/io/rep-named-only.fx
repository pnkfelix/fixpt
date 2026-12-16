; Rejected: `%rep-of`, as `(rep-of T)` is read, is named only to call it on
; nothing (TODO.md §357): its description is noted at the call, which the
; compilers give it, so no program writes it or calls it unchecked.
(define ok (rep-of int))
(define bad (proj %rep-of int))
