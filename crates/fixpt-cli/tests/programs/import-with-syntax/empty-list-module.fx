;; A module file with a parameter importing macros whose expansions hold
;; `()`, as Heist's files do (Heist's report, 2026-12-16).
(module-parameters ((r region)))
(hide (define lib (load-module "empty-list.fx")))
(import-with-syntax lib (only same loop))
(define seven (subr pure () int) (same (lambda () 7)))
(define nine (subr pure () int) (lambda () (loop go pure () int 9)))
