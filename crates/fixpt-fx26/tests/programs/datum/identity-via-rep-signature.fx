; Rejected: a signature that says its abstract type compares as `int`, given
; a module that does not say so (`TODO.md` §324).
(define m (the (moduleof (abs lam type) (desc %keys-lam int) (val lam-of (subr pure (int) lam)))
               (module (define-generative lam int #:seal as-lam #:unseal lam-number)
                       (define lam-of (subr pure (int) lam) (lambda (n) (as-lam n))))))
