;; => 3
;; A use's description at the top of a definition's type, its `poly`s' binders in scope in the
;; value, said: `(bind (t n) in e)` (`CLAUDE_CHOICES.md` 294).
(define-syntax def
  (macro (_ n @ bvar t @ desc e @ expr) (defn n) (bind (t n) in e))
  (syntax-rules ((_ n t e) (define n t e))))
(def ident (poly ((a type)) (subr pure (a) a)) (lambda ((x a)) x))
((proj ident int) 3)
