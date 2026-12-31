;; => (51 6 10 1)
;; A local binder of a kernel's word shadows it in a file `load-input`
;; reads as in a program and a module file (`TODO.md` §341, 1; Kayak's
;; request, 2026-12-21): there `(if n 2 3)` and `(or n)` were the forms.
(define f (load-input "../module-files/kernel-bound-input.fx"))
(define m ((load-module "../module-files/kernel-bound-module.fx")))
(cons ((with m tens) (lambda ((x int)) (+ x 1)) 5) (f 1))
