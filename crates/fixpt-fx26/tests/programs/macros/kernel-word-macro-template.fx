;; ! `if` is written by `pick`'s template, where it is the kernel's `if`
;; A macro named as a kernel's word that a macro defined before writes in
;; its template (`TODO.md` §341, 2): there it is the kernel's form, which a
;; macro's name read where the template is used would change; refused.
(define-syntax pick (macro (_ expr expr expr) expr) (syntax-rules ((_ c a b) (if c a b))))
(define-syntax if (macro (_ expr expr expr) expr)
  (syntax-rules ((_ c a b) (cond (c b) (else a)))))
(pick #t 1 2)
