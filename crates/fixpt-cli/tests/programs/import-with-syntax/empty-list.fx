;; Macros whose expansions hold `()`, a list of no items (Heist's report,
;; 2026-12-16): `same`, the identity, given one; `thunk`, its template's;
;; `loop`, kit's, with no bindings `(letrec ((go (subr eff () r) …)) (go))`.
(define-syntax same (macro (_ e @ expr) expr) (syntax-rules ((_ e) e)))
(define-syntax thunk (macro (_ e @ expr) expr) (syntax-rules ((_ e) (lambda () e))))
(define-syntax loop
  (syntax-rules
    ((_ go eff ((x t i) ...) r body)
     (letrec ((go (subr eff (t ...) r) (lambda (x ...) body))) (go i ...)))))
