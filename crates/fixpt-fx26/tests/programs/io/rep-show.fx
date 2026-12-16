; Reps (TODO.md §357): `(rep-of T)` passed to a polymorphic procedure that
; prints by it (`display/type`), its type saying the read printing through a
; rep of a box does; and `display` of a box, run by its description.
(define show-twice (poly ((t type) (e effect)) (subr (maxeff (io stdout) e) ((rep t e) t) unit))
  (lambda (r x) (begin (display/type r x) (write/type r x))))
(define cell (the (ref int @t) (new 5)))
(define p (subr (maxeff (io stdout) (read @globals) (read @t) spin) () unit)
  (lambda () (begin (show-twice (rep-of (ref int @t)) cell) (display cell))))
(p)
