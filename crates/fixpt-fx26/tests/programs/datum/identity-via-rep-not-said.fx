; Rejected: a module's abstract type not said `#:identity-via-rep` compares no
; way outside it.
(define m (module (define-generative lam int #:seal as-lam #:unseal lam-number)
                  (define lam-of (subr pure (int) lam) (lambda (n) (as-lam n)))))
(identity-of (select m lam))
