;; => 7
;; A path in a module file with parameters, read on the side, at the same
;; place in its text as a path of the program's in the program's: each
;; is of its own text (Heist's `fx26-surprises.md`, entry 43: the file's
;; path's record was taken for the program's: "`base` gives no value
;; `all`").
(define base ((load-module "../module-files/side-text-base.fx")))
(define user ((load-module "../module-files/side-text-user.fx") base))
(user::get)
