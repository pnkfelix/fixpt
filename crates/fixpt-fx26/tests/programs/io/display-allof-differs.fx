; Rejected: a body checked under each member of an `allof` that would print
; its value one way under one member and another under the other (an `int`
; whole, a sum as `(sum #:a 4)`) would be compiled differently (TODO.md §357).
(define p (allof (subr (io stdout) (int) unit) (subr (io stdout) ((sumof (#:a int))) unit))
  (lambda (x) (display x)))
