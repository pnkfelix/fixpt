;; ! this template's description's `poly`s bind `d` in a definition's value
;; A bare `desc` says its description binds nothing in a definition's value; this one's
;; `poly` binds the use's `d`s there (`CLAUDE_CHOICES.md` 293).
(define-syntax my-poly
  (macro (_ ((d @ dvar kind) ...) t @ desc) desc (bind (d ...) in t))
  (syntax-rules ((_ ((d k) ...) t) (poly ((d k) ...) t))))
(define ident (my-poly ((a type)) (subr pure (a) a)) (lambda ((x a)) x))
((proj ident int) 3)
