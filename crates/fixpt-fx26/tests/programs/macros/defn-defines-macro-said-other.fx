;; ! `name`, the macro this template defines, its signature said: `(f)` is more than this part may have
;; A macro defined of another signature than the one said: refused where the macro whose template
;; defines it is defined, its clauses held to its signature there (B, step 2f), not at a use.
(define-syntax def-adder
  (macro (_ name @ bvar (many expr)) (defn (name (macro (_ expr) expr))))
  (syntax-rules
    ((_ name k) (define-syntax name (syntax-rules ((_ e f) (+ e (+ f k))))))))
(def-adder add5 5)
