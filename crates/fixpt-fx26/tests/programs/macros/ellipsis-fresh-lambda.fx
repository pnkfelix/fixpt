;; => 2
;; A template's parameters by ellipsis, made fresh in each repetition, each
;; typed by a part of the use: the body's `t ...` refers to them all.
(define-syntax lam-listed
  (macro (_ (desc expr) ...) expr)
  (syntax-rules
    ((_ (d e) ...) ((lambda ((t d) ...) (list t ...)) e ...))))
(car (cdr (lam-listed (int 1) (int 2) (int 3))))
