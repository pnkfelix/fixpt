;; A module file that gives a trailmark and a macro that matches it
;; (`modules/with-gives-file-mark.fx`).
(define-syntax mark (trailmark))
(define-syntax pick (macro (_ (oneof (trailmark mark) expr)) expr)
  (syntax-rules #:trailmarks (mark) ((_ mark) 1) ((_ e) e)))
(define v int 3)
