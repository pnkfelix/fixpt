; Rejected: `eqv?`'s operands' type is known where it is called, not a
; variable; a procedure of any `t` takes a witness, `(identity t r)`, and
; calls `eqv-by?` (`TODO.md` §322).
(define same? (poly ((t type)) (subr pure (t t) bool)) (lambda (x y) (eqv? x y)))
