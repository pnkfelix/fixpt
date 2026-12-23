;; ! what a description gives is its description binders, `(desc d …)`
;; What a description gives is a description binder's, or what a description's `poly`s bind:
;; never an expression's.
(define-syntax odd-desc
  (macro (_ t @ desc e @ expr) (desc e))
  (syntax-rules ((_ t e) t)))
(define x (odd-desc int 1) 3)
x
