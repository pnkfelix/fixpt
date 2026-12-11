;; ! `r`, which a macro of a `module` names, is bound around the module: not yet where the macro is used outside it
;; A `module`'s macro whose template names a place bound around the module (`TODO.md` §341, C's
;; rest): no module holds one, so no frame can; refused where the macro is used outside it.
(define mk (plambda ((r place)) (lambda () (module
  (define-syntax get (syntax-rules ((_) (the (listof int r) nil))))))))
(with ((proj mk @h)) (get))
