; Rejected: `%keys-t`, which says how a module's abstract type `t` compares,
; is made by `#:identity-via-rep` alone, else a module could say its type
; compares as its representation does not (`TODO.md` §324).
(define m (module (define-generative lam string #:seal as-lam #:unseal lam-text)
                  (define-type %keys-lam int)))
