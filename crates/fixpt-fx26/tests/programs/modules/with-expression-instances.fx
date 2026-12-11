;; ! argument 1 is a opened:459.465..t, where a opened:440.446..t is expected
;; `with` of a module an expression makes (the user's, 2026-12-11): each opening its own instance,
;; whose abstract type is not another's, as two `let`s' bindings' are not.
(define mk (lambda ((a int))
  (module (define-generative t int #:seal up #:unseal down) (define z t (up a))
          (define peek (subr pure (t) int) (lambda ((x t)) (down x))))))
(with (mk 3) (peek (with (mk 4) z)))
