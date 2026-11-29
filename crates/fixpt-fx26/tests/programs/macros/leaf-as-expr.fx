;; ! `s` is placed where its syntax type is not one the form takes there
;; A literal is placed as data: a symbol where an expression is would be a
;; reference, which its syntax type says nothing of.
(define-syntax one (macro/addressed (symbol) expr) (syntax-rules ((_ s) s)))
(let ((a 1)) (one a))
