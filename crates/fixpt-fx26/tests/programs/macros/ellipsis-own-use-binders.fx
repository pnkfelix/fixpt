;; => 3
;; A use's binders repeated in the template's own `let` (Heist's
;; `kit/macros.fx`, `let-fields`): each `x` the use's, its rib from where
;; the use starts, under `p`, the template's. Not elaborated yet, as a list
;; by ellipsis passed whole there is not; Herman's checker decides. It was
;; elaborated with the loop's worlds outside `p`'s scope, and refused.
(define-syntax let-fields
  (macro (_ e @ expr ((x @ bvar k @ label) ...) body @ expr) expr
    (bind (x ...) in body))
  (syntax-rules
    ((_ e ((x k) ...) body)
     (let ((p e)) (let ((x (extract p k)) ...) body)))))
(let-fields (product (#:a 1) (#:b 2)) ((a #:a) (b #:b)) (+ a b))
