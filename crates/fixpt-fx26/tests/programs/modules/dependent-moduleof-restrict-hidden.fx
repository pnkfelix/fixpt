;; ! unbound variable `%hidden:base`
;; A member `restrict` keeps unnamed is named by no client: its name is the
;; front end's, `§hidden:base`, which no program writes (`TODO.md` §366), and
;; the program's `%hidden:base` is a name of its own, bound nowhere.
(define-type env-t (moduleof (val base (load-moduleof "../module-files/dm-base.fx"))
                             (val user (load-moduleof "../module-files/dm-user.fx" base))))
(define b ((load-module "../module-files/dm-base.fx")))
(define u ((load-module "../module-files/dm-user.fx") b))
(define e env-t (module (define base b) (define user u)))
(define z (the (restrict env-t user) e))
(with z %hidden:base)
