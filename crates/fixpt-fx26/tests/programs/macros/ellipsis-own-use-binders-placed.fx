;; => (7 5)
;; A use's binders by ellipsis placed under the template's own binder (Heist's `let-fields`, its
;; `kit/macros.fx`): each field's binder in the scope of the template's `p`, its rib the use's.
;; The list may have no element: then it ends where it starts, past `p` (TODO.md §364's step 2).
(define-syntax let-fields
  (macro (_ e @ expr ((x @ bvar k @ label) ...) body @ expr) expr
    (bind (x ...) in body))
  (syntax-rules
    ((_ e ((x k) ...) body)
     (let ((p e)) (let ((x (extract p k)) ...) body)))))
(define-type pt (productof (#:a int) (#:b int)))
(define s pt (product (#:a 3) (#:b 4)))
(list (let-fields s ((u #:a) (v #:b)) (+ u v)) (let-fields s () 5))
