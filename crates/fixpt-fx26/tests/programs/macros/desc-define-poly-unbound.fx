;; ! and this is a bool
;; A definition's type's `poly`s bind nothing in its value, for macros: the
;; lambda's `a`, with no `plambda` of its own, is the top level's.
(define-type a bool)
(define-syntax def-id
  (macro (_ bvar) defn)
  (syntax-rules
    ((_ name) (define name (poly ((a type)) (subr pure (a) a)) (lambda ((x a)) x)))))
(def-id ident)
((proj ident int) 3)
