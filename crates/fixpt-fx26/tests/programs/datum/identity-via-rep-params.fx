; Rejected: `#:identity-via-rep` on a generative type of parameters, not yet:
; it would need each parameter's comparison (`TODO.md` §324).
(define-generative (box (a type)) (listof a acyclic) #:seal mk #:unseal un #:identity-via-rep)
