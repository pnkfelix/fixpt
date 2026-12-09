;; => (41 7 3)
;; Kernel forms' names defined (`TODO.md` §341, 2): a module file's items,
;; and the program's own globals, each a value the forms after it apply;
;; the forms before it read as forms.
(define before int (if #t 3 4))
(define lib ((load-module "../module-files/kernel-words.fx")))
(define extract (subr pure (int) int) (lambda (x) (+ x 6)))
(list (with lib (twice 20)) (extract 1) before)
