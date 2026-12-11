;; ! `t`, which a macro of a `module` names, is bound around the module: not yet where the macro is used outside it
;; A `module`'s macro whose template names a description bound around the module, its innermost
;; binder a place's (`TODO.md` §341, C's rest): refused, not taken for the type an outer binder
;; of its name is.
(define mk (plambda ((t type)) (plambda ((t place)) (lambda () (module
  (define-syntax get (syntax-rules ((_) (the (listof int t) nil)))))))))
(with ((proj (proj mk int) @h)) (get))
