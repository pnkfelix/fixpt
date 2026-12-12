;; ! `t`, which a macro of a `module` names, is bound around the module: not yet where the macro is used outside it
;; A `module`'s macro whose template names a description that a `with` of known shape around the
;; module gives, its kind not known: a `moduleof`'s `desc` (`TODO.md` §341, C's rest). Refused, not
;; taken for the type an outer binder of its name is.
(define mk (plambda ((t type)) (lambda ((m (moduleof (desc t int) (val c t))))
  (with m (module (define-syntax g (syntax-rules ((_) (the t c)))))))))
(let ((q (module (define-type t int) (define c 3)))) (with ((proj mk int) q) (g)))
