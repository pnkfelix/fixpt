; Rejected: a variant that states its result type is not in the language yet.
(define-datatype (term (t type)) #:generative (lit int => (term int)))
