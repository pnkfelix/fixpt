; Rejected: `mapping-update!` takes a mapping, a key, a procedure and a
; default (`TODO.md` §324).
(define m (the (mapping symbol int @t) (make-mapping (identity-of symbol))))
(mapping-update! m 'a (lambda ((n int)) (+ n 1)))
