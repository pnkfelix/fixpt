;; ! a use of `d2`: its signature says it defines `x` twice in one rib
;; A use naming two binders of one rib alike: refused at the use (the user's "Option 1",
;; 2026-12-20), so that a rib means the same in whatever order its binders are bound: `d2`'s
;; template defines `m2` first, its signature last, and with `x` twice `(x 0)` was 7, not 5.
(define-syntax def-adder
  (macro (_ name @ bvar (many expr)) (defn (name (macro (_ expr) expr))))
  (syntax-rules
    ((_ name k) (define-syntax name (syntax-rules ((_ e) (+ e k)))))))
(define-syntax d2
  (macro (_ m1 @ bvar m2 @ bvar) (defn (m1 (macro (_ expr) expr)) (m2 (macro (_ expr) expr))))
  (syntax-rules
    ((_ m1 m2) (begin (def-adder m2 5) (def-adder m1 7)))))
(d2 x x)
(x 0)
