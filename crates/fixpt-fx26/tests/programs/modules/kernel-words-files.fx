;; => (1 2 3 5)
;; Each module file's top level its own (`TODO.md` §341, 2): one defines
;; `send`, the next file's `if` is the form still, and the program's own
;; `(define if …)` after them reaches neither file.
(define words ((load-module "../module-files/kernel-words.fx")))
(define used ((load-module "../module-files/kernel-if-used.fx")))
(define if (subr pure (int int) int) (lambda (a b) (+ a b)))
(list ((with used pick) #t) ((with used pick) #f) (with words (twice 1)) (if 2 3))
