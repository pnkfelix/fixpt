;; ! is bound here, so this is no clause the form reads by `else`: write `#%fx::else`
;; A `case`'s `(else e)` where a binder around it binds `else` (`TODO.md`
;; §341, 2): no clause of another shape, so refused, as R6RS's is.
(let ((else 1)) (case 3 ((3) else) (else 5)))
