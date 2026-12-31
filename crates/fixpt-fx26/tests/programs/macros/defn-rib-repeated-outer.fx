;; ! a use of `outer`: its signature says it defines `x` twice in one rib
;; A rib's repeated name through a macro whose template uses another (found by a review,
;; 2026-12-20, when the elaborator took a rib in the template's order): `outer`'s types say
;; `(q 0)` is `d2`'s second macro, the 5-adder; `d2`'s template defines it first, so that with
;; `x` twice the 7-adder answered. Refused at `outer`'s use.
(define-syntax def-adder
  (macro (_ name @ bvar (many expr)) (defn (name (macro (_ expr) expr))))
  (syntax-rules
    ((_ name k) (define-syntax name (syntax-rules ((_ e) (+ e k)))))))
(define-syntax d2
  (macro (_ m1 @ bvar m2 @ bvar) (defn (m1 (macro (_ expr) expr)) (m2 (macro (_ expr) expr))))
  (syntax-rules
    ((_ m1 m2) (begin (def-adder m2 5) (def-adder m1 7)))))
(define-syntax outer
  (macro (_ p @ bvar q @ bvar r @ bvar)
         (defn (p (macro (_ expr) expr)) (q (macro (_ expr) expr)) r))
  (syntax-rules ((_ p q r) (begin (d2 p q) (define r (q 0))))))
(outer x x c)
c
