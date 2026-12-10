;; ! `a`: `b` is a macro of this module defined after it, and an alias stands for what its name is bound to where it is defined
;; An alias among a `module`'s items (`TODO.md` §341, 5, C) of another of
;; the module's macros, defined after it: an alias is of what its name is
;; bound to where it is defined, which the module's macro is not yet.
(define m (module (define-syntax a b) (define-syntax b (syntax-rules ((_) 1)))))
1
