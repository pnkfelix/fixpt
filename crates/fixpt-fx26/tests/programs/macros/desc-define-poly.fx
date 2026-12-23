;; => 3
;; A definition's value binds its type's names by its own `plambda`, the
;; template's made fresh in both: not the top level's `a`.
(define-type a bool)
(define-syntax def-id
  (macro (_ bvar) defn)
  (syntax-rules
    ((_ name) (define name (poly ((a type)) (subr pure (a) a))
                (plambda ((a type)) (lambda ((x a)) x))))))
(def-id ident)
((proj ident int) 3)
