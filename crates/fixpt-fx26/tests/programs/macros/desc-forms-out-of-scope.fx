;; ! `d` is referred to where the template does not bind it
;; A use's binder a description the template writes binds, a `poly`'s,
;; named outside it: refused by Herman's checker, and by the one checker,
;; which places the `poly`'s body by its scope (`description-forms`).
(define-syntax leaky
  (macro (_ dvar) desc)
  (syntax-rules ((_ d) (subr pure (d) (poly ((d type)) d)))))
