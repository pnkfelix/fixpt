;; ! `t`, which a macro of a `module` names, is bound around the module: not yet where the macro is used outside it
;; A `module`'s macro, the module in what a `with` of known shape opens (`TODO.md` §341, C's
;; rest): a description it gives that a template names, bound around the module, not yet where
;; the macro is used outside it (a frame holds a description by an alias of its kind, which the
;; expander knows of a definition or a parameter, not of what a shape gives).
(define lib (module (define-type t int) (define c t 3)))
(define o (with lib (module (define-syntax f (syntax-rules ((_) (the t 1)))))))
(with o (f))
