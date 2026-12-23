;; ! `e` is placed in the scope of `n` and what `t`'s `poly`s bind, but its signature says
;; A use's description at the top of a definition's type: what its `poly`s bind is in scope in
;; the value, and the signature must say so, `(bind (t n) in e)` (`CLAUDE_CHOICES.md` 294).
(define-syntax def
  (macro (_ n @ bvar t @ desc e @ expr) (defn n) (bind n in e))
  (syntax-rules ((_ n t e) (define n t e))))
(def ident (poly ((a type)) (subr pure (a) a)) (lambda ((x a)) x))
((proj ident int) 3)
