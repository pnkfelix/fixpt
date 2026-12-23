;; => 3
;; A description that gives its use's description binders, `(desc (d ...))`: a `poly` of
;; them, which a definition's value sees (`CLAUDE_CHOICES.md` 293).
(define-syntax my-poly
  (macro (_ ((d @ dvar kind) ...) t @ desc) (desc (d ...)) (bind (d ...) in t))
  (syntax-rules ((_ ((d k) ...) t) (poly ((d k) ...) t))))
(define ident (my-poly ((a type)) (subr pure (a) a)) (lambda ((x a)) x))
((proj ident int) 3)
