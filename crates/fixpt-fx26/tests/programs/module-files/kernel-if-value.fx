;;; A module file that gives a value named `if` (`modules/with-kernel-word.fx`,
;;; `modules/kernel-word-path.fx`; `TODO.md` §341, 4).
(module-parameters ())
(define if (subr pure (int int int) int) (lambda (a b c) (+ a (+ b c))))
