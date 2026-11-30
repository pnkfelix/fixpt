; Rejected: `#:identity-via-rep` on a representation with a part compared by
; identity, not yet: an importer would write its region (`TODO.md` §324).
(define-generative cell (ref int @k) #:seal as-cell #:unseal cell-ref #:identity-via-rep)
