;;; A module file whose `lambda`'s parameter `or` shadows the form in its
;;; body (`TODO.md` §341, 1; `modules/kernel-bound-files.fx`).
(module-parameters ())
(define tens (subr pure ((subr pure (int) int) int) int) (lambda (or n) (or (* n 10))))
