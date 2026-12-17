; Rejected: `%rep-of` names nothing: `(rep-of T)` is a value made where it is
; checked (TODO.md §357, §360), so that no program writes a description or
; makes a rep unchecked.
(define ok (rep-of int))
(define bad (proj %rep-of int))
