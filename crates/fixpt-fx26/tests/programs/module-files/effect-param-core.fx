;; A module file that names an effect (`modules/effect-through-parameter.fx`).
(define-effect ef (maxeff spin (read @globals)))
(define* inc (subr ef (int) int) (lambda (x) (+ x 1)))
