;; => (6 1)
;; A module's value named as a kernel's word (`TODO.md` §341, 4): reached by
;; its path, `lib::if`, or `(with lib if)`; `if` outside the form.
(define lib ((load-module "../module-files/kernel-if-value.fx")))
(list (lib::if 1 2 3) (if (> ((with lib if) 1 1 1) 2) 1 0))
