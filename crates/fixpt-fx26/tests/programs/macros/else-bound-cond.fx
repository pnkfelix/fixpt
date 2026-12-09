;; ! a `cond` must end with an `else` clause
;; A `cond`'s `(else e)` where a binder around it binds `else` (`TODO.md`
;; §341, 2): a clause whose test is the variable, so the `cond` has no
;; `else` clause; `#%fx::else` would be its.
(let ((else #f)) (cond (else 1)))
