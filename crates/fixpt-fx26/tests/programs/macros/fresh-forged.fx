;; => 1000
;; A template's binder's fresh name (`TODO.md` §366): `check`'s `seen` is
;; `§seen:41807190.1`, a global only its expansion names, which no program
;; writes; the program's own `%seen:41807190.1`, the spelling it had, is
;; the program's, read by `f`, defined before. Before, the macro's
;; `define` took it over: 1.
(define-syntax check (macro (_ expr) defn) (syntax-rules ((_ v) (define seen v))))
(define %seen:41807190.1 int 1000)
(define f (lambda () %seen:41807190.1))
(check 1)
(f)
