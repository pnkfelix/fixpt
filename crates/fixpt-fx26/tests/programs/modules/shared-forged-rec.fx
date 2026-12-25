;; ! `%shared:f` is the hidden global of a load of `f`: only `(%loaded "f" "path")` defines it
;; Nor by a `define-rec`, which binds only procedures (`TODO.md` §366).
(define-rec (%shared:f (subr pure () int) (lambda () 1)))
(%shared:f)
