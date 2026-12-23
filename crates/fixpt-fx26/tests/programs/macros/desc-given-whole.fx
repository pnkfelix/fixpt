;; ! a use of `payload`: the description it makes has a `poly` binding `a`, the use's, at its top
;; A description a use gives, handed back whole by a macro whose signature says it binds
;; nothing: held where it is used, as what the use passes decides it. A `poly` there would bind
;; `a` in the definition's value, unsaid (`CLAUDE_CHOICES.md` 294).
(define-syntax payload
  (macro (_ desc ...) desc)
  (syntax-rules ((_) unit) ((_ f) f) ((_ f g ...) (tupleof f g ...))))
(define ident (payload (poly ((a type)) (subr pure (a) a))) (lambda ((x a)) x))
((proj ident int) 3)
