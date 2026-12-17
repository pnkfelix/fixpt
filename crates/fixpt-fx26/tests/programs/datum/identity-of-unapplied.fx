; Rejected: `%identity-of` names nothing: `(identity-of T)` is a value made
; where it is checked (TODO.md §360), so that no program makes a witness of a
; description of its own.
(let ((f (proj %identity-of int))) (f '(0)))
