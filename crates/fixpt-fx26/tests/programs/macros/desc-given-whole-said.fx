;; => 3
;; A description a use gives, handed back whole, its signature saying what its `poly`s bind,
;; `(desc t)`: the definition's value sees them (`CLAUDE_CHOICES.md` 294).
(define-syntax wrap
  (macro (_ t @ desc) (desc t))
  (syntax-rules ((_ t) t)))
(define ident (wrap (poly ((a type)) (subr pure (a) a))) (lambda ((x a)) x))
((proj ident int) 3)
