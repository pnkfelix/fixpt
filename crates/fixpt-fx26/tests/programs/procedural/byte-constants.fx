;; => 8
;; A transformer whose code holds a bytevector's constant and a `utf8`'s,
;; which the FX-26 expander writes as text for phase 1 (`syn-text`): as
;; they read, `#u8(…)` and `#utf8"…"`, not `#u`.
(define-syntax consts
  (er-macro-transformer
    (lambda (form rename compare) (+ (bytevector-length #u8(1 2 3)) (utf8-length #utf8"héllo")))))
(consts)
