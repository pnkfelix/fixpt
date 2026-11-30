; Rejected: one body is compiled once, and `eqv?` in it would compare
; `int`s under one member and strings under the other (`TODO.md` §322).
(define same? (allof (subr pure (int int) bool) (subr pure (string string) bool))
  (lambda (x y) (eqv? x y)))
