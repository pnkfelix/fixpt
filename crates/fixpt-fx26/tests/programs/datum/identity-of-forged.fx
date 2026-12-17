; Rejected: `(identity-of T)`'s description is noted at the call and given
; it by the compilers (TODO.md §358): `%identity-of` takes no operand, so no
; program writes one, which the runtime's tables would read as a key's.
(define bad datum '(5 (x 1)))
(define m (the (mapping int int @t) (make-mapping ((proj %identity-of int) bad))))
