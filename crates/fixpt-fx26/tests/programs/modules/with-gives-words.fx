;; => (6 4 2 3)
;; A `with` of a module of known shape binds what the module gives, a
;; kernel's word as any name (`TODO.md` §341, 5): `lib`'s `if` in its
;; body, the kernel's outside; `lib`'s `else`, a variable, so a clause's
;; test, `#%fx::else` the form's word.
(define lib ((load-module "../module-files/with-gives-lib.fx")))
(list (with lib (if 1 2 3)) (if #t 4 5) (with lib (cond (else 1) (#%fx::else 2))) (cond (else 3)))
