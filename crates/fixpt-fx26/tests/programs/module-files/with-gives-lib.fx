;;; A module file that gives values named as a kernel's words, a trailmark
;;; and a macro's name (`modules/with-gives-*.fx`; `TODO.md` §341, 5).
(module-parameters ())
(define if (subr pure (int int int) int) (lambda (a b c) (+ a (+ b c))))
(define clamp (subr pure (int) int) (lambda (x) (+ x 100)))
(define else bool #f)
(define twice (subr pure (int) int) (lambda (x) (+ x 1000)))
