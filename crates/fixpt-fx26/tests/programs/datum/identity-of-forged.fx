; Rejected: `(identity-of T)` is a value made where it is checked (TODO.md
; §358, §360), which no program writes, and which the runtime's tables would
; read as a key's description: `%identity-of` names nothing.
(define bad datum '(5 (x 1)))
(define m (the (mapping int int @t) (make-mapping ((proj %identity-of int) bad))))
