;; => 6
;; A template's own value binder may be a macro's name (TODO.md §295, §341,
;; 2): renamed fresh, and named as a variable in the template.
(define-syntax loop (macro (_ expr) expr) (syntax-rules ((_ e) e)))
(define-syntax twice (macro (_ expr) expr) (syntax-rules ((_ e) (let ((loop e)) (+ loop loop)))))
(twice 3)
