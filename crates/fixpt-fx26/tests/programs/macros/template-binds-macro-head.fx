;; ! this template binds `when2` and writes it where a form or a macro reads it by its name
;; A template that binds a macro's name and heads a list with it (`TODO.md`
;; §341, 2): a template's heads are read by their spelling, so that list
;; would be a use of the macro, not a call of the binder: refused where the
;; macro is defined.
(define-syntax when2 (macro (_ expr expr) expr) (syntax-rules ((_ c b) (if c b 0))))
(define-syntax tw (macro (_ expr) expr) (syntax-rules ((_ a) (let ((when2 a)) (when2 #t 1)))))
(tw 5)
