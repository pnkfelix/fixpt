;; => 7
;; A template's own binder referred to past a use's binder: in its scope, by evidence of it
;; (`m-own-ref`, step 2g), the use's binder placed after the own one (`m-weaken-binder`).
(define-syntax four-and-seven
  (macro (_ v @ bvar w @ bvar) (defn v w))
  (syntax-rules
    ((_ v w) (begin (define base 3) (define v (+ base 1)) (define w (+ base v))))))
(four-and-seven four seven)
seven
