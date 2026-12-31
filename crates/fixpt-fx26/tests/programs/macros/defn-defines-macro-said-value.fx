;; ! `name`, which its signature says a use defines as a macro of `(macro (_) expr)`, bound by `define` as no such macro
;; A value defined where a macro is said: refused where `def-five` is defined, the template binding
;; the name its signature says is a macro's by `define` (B, extended), not at a use.
(define-syntax def-five
  (macro (_ name @ bvar) (defn (name (macro (_) expr))))
  (syntax-rules
    ((_ name) (define name 5))))
(def-five five)
