;;; A module file that writes `(if …)`, loaded after one that defines `if`
;;; (`kernel-words.fx`'s `send`; `modules/kernel-words-files.fx`): its `if`
;;; is the form, as a file's top level is its own (`TODO.md` §341, 2).
(module-parameters ())
(define pick (subr pure (bool) int) (lambda (b) (if b 1 2)))
