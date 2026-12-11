;; ! this is a opened:482.488..t, and `opened:482.488..t` is a module's abstract type, not known outside the scope where the module is named
;; `with` of a module an expression makes (the user's, 2026-12-11): its abstract types do not
;; leave the `with`, as a `let`'s binding's do not leave the `let`; shown by the place of the
;; expression, `opened:start.end`.
(define mk (lambda ((a int))
  (module (define-generative t int #:seal up #:unseal down) (define z t (up a)))))
(with (mk 3) z)
