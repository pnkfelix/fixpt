;; ! `c`, which a macro of a `module` names, where a `with` or `include` around the module may give it: not yet where the macro is used outside it
;; A `module`'s macro, the module in a `with`'s body (`TODO.md` §341, C's rest, step 2): where its
;; module is opened, a name its template writes that a module opened around the module may give,
;; not yet.
(define lib (module (define c int 3)))
(define o (with lib (module (define-syntax getc (syntax-rules ((_) c))))))
(with o (getc))
