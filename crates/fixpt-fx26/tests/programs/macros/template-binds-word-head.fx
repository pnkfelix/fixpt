;; ! this template binds `if` and writes it where a form or a macro reads it by its name
;; A template that binds a kernel's word and heads a list with it
;; (`TODO.md` §341, 2): a template's heads are read by their spelling, so
;; that list would be the form, not a call of the binder as hygiene has
;; it: refused where the macro is defined.
(define-syntax bad (macro (_ expr) expr) (syntax-rules ((_ a) (let ((if a)) (if 1 2 3)))))
(bad 4)
