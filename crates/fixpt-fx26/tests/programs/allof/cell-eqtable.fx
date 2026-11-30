;; ! whose results have no meet
;; A mapping by identity, whose values are of its type: no two that differ meet.
;; `ab` and `ac` share the tag `a`: `(sum a 1)` is both.
(define-type ab (sumof (a int) (b int)))
(define-type ac (sumof (a int) (c int)))
(define mk (allof (subr (maxeff (alloc @t) (write @k)) () (mapping (ref int @k) ab @t))
                  (subr (maxeff (alloc @t) (write @k)) () (mapping (ref int @k) ac @t)))
  (lambda () (make-mapping (identity-of (ref int @k)))))
(mk)
