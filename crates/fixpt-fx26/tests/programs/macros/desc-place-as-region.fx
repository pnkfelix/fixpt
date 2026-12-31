;; ! `body` is placed in the scope of `p`, a description, but its signature says it is in the scope of `p` and `p`, a description
;; A signature's place bound by `letregion`, which binds no value: refused, as a description's
;; binder bound by `letrena` is (`desc-place-undeclared.fx`). The use's `a` would otherwise be
;; the outer place where its signature says the new one (found by a review, 2026-12-20).
(define-syntax with-arena
  (macro (_ p @ place body @ expr) expr (bind p in body))
  (syntax-rules ((_ p body) (letregion p body))))
(letrena a (let ((outer a)) (with-arena a (eq? a outer))))
