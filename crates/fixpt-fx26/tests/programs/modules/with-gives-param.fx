;; => 6
;; A parameter's module, its declared type a shape that gives `if`
;; (`TODO.md` §341, 5).
(define-type sig (moduleof (val if (subr pure (int int int) int))))
(define f (lambda ((m sig)) (with m (if 1 2 3))))
(f ((load-module "../module-files/with-gives-lib.fx")))
