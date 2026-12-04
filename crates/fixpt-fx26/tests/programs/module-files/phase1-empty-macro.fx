;; A file of macros, one of whose templates names a standard procedure
;; (`null?`): `phase1-uses-empty.fx` imports it.
(define-syntax empty?
  (macro (_ e @ expr) expr)
  (syntax-rules ((_ e) (null? e))))
