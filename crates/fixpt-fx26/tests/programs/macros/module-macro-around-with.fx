;; ! `c`, which a macro of a `module` names, where a `with` or `include` around the module may give it: not yet where the macro is used outside it
;; A `module`'s macro, the module in a `with`'s body (`TODO.md` §341, C's rest): where its module
;; is opened, a name its template writes that a module opened around the module may give, whose
;; shape is not known (an element of a list's), not yet.
(define lib (module (define c int 3)))
(define ms (list lib lib))
(define o (let ((l (car ms))) (with l (module (define-syntax getc (syntax-rules ((_) c)))))))
(with o (getc))
