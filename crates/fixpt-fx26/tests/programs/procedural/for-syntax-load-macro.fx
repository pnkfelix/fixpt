;; => 1
;; A phase-1 form loads a module file that imports a macro whose template
;; names a standard procedure, `null?`, as at phase 0 (Heist's
;; `fx26-surprises.md`, entry 30: phase 1's front end was told no standard
;; names, so the file was refused there).
(begin-for-syntax
  (define helpers (load-module "../module-files/phase1-uses-empty.fx"))
  (import helpers none))
(define-syntax one-if-none
  (er-macro-transformer (lambda (form rename compare) (if (none) 1 0))))
(one-if-none)
