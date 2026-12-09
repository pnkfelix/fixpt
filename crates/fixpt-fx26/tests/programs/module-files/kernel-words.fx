;;; A module file's items that define kernel forms' names (`TODO.md` §341,
;;; 2; `docs/fx26.md`, "A kernel's word bound"): an item after one sees the
;;; value, a list the name heads an application; a `hide`'s items too.
(module-parameters ())
(define send (subr pure (int int) int) (lambda (a b) (+ a b)))
(hide (define self (subr pure (int) int) (lambda (x) (send x 1))))
(define twice (subr pure (int) int) (lambda (x) (send (self x) x)))
