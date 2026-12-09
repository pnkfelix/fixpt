;; => 6
;; A `with` whose body a kernel's word heads a list in, where the module
;; gives a value of that name: the value, as under a `let`, the module's
;; shape known (`TODO.md` §341, 5; refused by step 4 before).
(define lib ((load-module "../module-files/kernel-if-value.fx")))
(with lib (if 1 2 3))
