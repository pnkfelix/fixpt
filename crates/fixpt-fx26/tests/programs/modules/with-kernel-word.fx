;; ! `if` is the kernel's form here, as outside this `with`, and `lib` gives a value of that name
;; A `with` whose body a kernel's word heads a list in, where the module
;; gives a value of that name (`TODO.md` §341, 4): the form, as outside
;; it, which the program would seem to mean the value by; refused.
(define lib ((load-module "../module-files/kernel-if-value.fx")))
(with lib (if 1 2 3))
