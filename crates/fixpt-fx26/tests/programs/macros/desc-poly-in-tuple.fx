;; => 3
;; `poly`s a use gives inside a tuple the template writes: none at the description's top, so
;; nothing bound in a definition's value, as the bare `desc` says (`CLAUDE_CHOICES.md` 294).
(define-syntax payload
  (macro (_ desc ...) desc)
  (syntax-rules ((_) unit) ((_ f) f) ((_ f g ...) (tupleof f g ...))))
(define x (payload (poly ((a type)) (subr pure (a) a)) (poly ((b type)) (subr pure (b) b)))
  (tuple (plambda ((a type)) (lambda ((y a)) y)) (plambda ((b type)) (lambda ((y b)) y))))
((proj (extract x 1) int) 3)
