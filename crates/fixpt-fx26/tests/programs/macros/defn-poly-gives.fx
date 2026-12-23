;; => 3
;; A macro of descriptions used in a template's definition's type: what it gives, its use's
;; `(d ...)` and what `t`'s `poly`s bind, in scope in the definition's value, as the signature
;; says (`CLAUDE_CHOICES.md` 293, 294).
(define-syntax my-poly
  (macro (_ ((d @ dvar kind) ...) t @ desc) (desc (d ...) t) (bind (d ...) in t))
  (syntax-rules ((_ ((d k) ...) t) (poly ((d k) ...) t))))
(define-syntax define-poly
  (macro (_ n @ bvar ((d @ dvar kind) ...) t @ desc e @ expr) (defn n)
    (bind (d ...) in t) (bind ((d ...) n t) in e))
  (syntax-rules ((_ n ((d k) ...) t e) (define n (my-poly ((d k) ...) t) e))))
(define-poly ident ((a type)) (subr pure (a) a) (lambda ((x a)) x))
((proj ident int) 3)
