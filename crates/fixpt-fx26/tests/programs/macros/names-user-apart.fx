;; => 35
;; A name the user writes, a part's or a template's own binder's, is the
;; user's alone in the witness (`%:` before it), whatever it is: one the
;; library defines (`m-ref`), one the witness makes (`q0`, `%g`, a group's
;; `%g0`), one that reads only between bars. None captures or is captured.
(define-syntax twice
  (macro (_ expr) expr)
  (syntax-rules ((_ m-ref) (let ((t m-ref)) (+ t t)))))
(define-syntax twice-own
  (macro (_ expr) expr)
  (syntax-rules ((_ q0) (let ((%g q0)) (let ((m-ref %g)) (+ m-ref %g))))))
(define-syntax plus-all
  (macro (_ expr expr ...) expr)
  (syntax-rules ((_ %g0 x ...) (+ %g0 (begin x ...)))))
(define-syntax spaced
  (macro (_ (many expr)) expr)
  (syntax-rules ((_ |a b|) (+ |a b| |a b|))))
(+ (+ (twice 4) (twice-own 4)) (+ (plus-all 7 1 2) (spaced 5)))
