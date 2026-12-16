; `display` in a body checked under each member of an `allof` (TODO.md §357):
; an `int` and a `string` are each written whole, described alike, so one
; body serves both.
(define p (allof (subr (io stdout) (int) unit) (subr (io stdout) (string) unit))
  (lambda (x) (display x)))
(p 3)
