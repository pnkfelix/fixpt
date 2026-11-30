;;; A library's numbers, not to be confused with one another, compared as
;;; their representation, `int`, is (`TODO.md` §324): `main.fx`
;;; loads it.
(define-generative lam int #:seal as-lam #:unseal lam-number #:identity-via-rep)
(define-generative ctx int #:seal as-ctx #:unseal ctx-number #:identity-via-rep)
(define lam-of (lambda ((n int)) (as-lam n)))
(define ctx-of (lambda ((n int)) (as-ctx n)))
