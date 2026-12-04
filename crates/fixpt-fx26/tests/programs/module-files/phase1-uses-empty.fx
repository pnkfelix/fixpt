;; A phase-1 form's helper (`procedural/for-syntax-load-macro.fx`), which
;; imports a macro naming a standard procedure.
(hide (define macros (load-module "phase1-empty-macro.fx"))
      (import-with-syntax macros (only empty?)))
(define none (subr pure () bool) (lambda () (empty? nil)))
