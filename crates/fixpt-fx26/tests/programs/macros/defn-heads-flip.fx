;; => 100
;; A head read as the template is expanded, in order (the user's "Go ahead", 2026-12-20, to
;; reading heads in order): `lt`'s use is read before the lists in it, so its `(m …)` is the
;; part `(x e)`, and `(m 2)`, its body, an application of `lt`'s `x`, not a use of the `m`
;; that `def-adder` defines. Herman's rounds, which read `(m 2)` before the `lt` around it,
;; refused this as having no one reading.
(define-syntax def-adder
  (macro (_ name @ bvar (many expr)) (defn (name (macro (_ expr) expr))))
  (syntax-rules
    ((_ name k) (define-syntax name (syntax-rules ((_ e) (+ e k)))))))
(define-syntax def-mk
  (macro (_ name @ bvar)
         (defn (name (macro (_ n @ bvar)
                            (defn (n (macro (_ (x @ bvar e @ expr) body @ expr) expr
                                       (bind x in body))))))))
  (syntax-rules
    ((_ name)
     (define-syntax name
       (macro (_ n @ bvar)
              (defn (n (macro (_ (x @ bvar e @ expr) body @ expr) expr (bind x in body)))))
       (syntax-rules
         ((_ n) (define-syntax n (macro (_ (x @ bvar e @ expr) body @ expr) expr (bind x in body))
                  (syntax-rules ((_ (x e) body) (let ((x e)) body))))))))))
(define-syntax twisted
  (macro (_ v @ bvar) (defn v))
  (syntax-rules
    ((_ v)
     (begin (def-adder m 5) (def-mk mk) (mk lt)
            (define v (lt (m (lambda ((y int)) (* y 50))) (m 2)))))))
(twisted hundred)
hundred
