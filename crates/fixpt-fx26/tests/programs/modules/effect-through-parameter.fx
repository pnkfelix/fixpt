;; => 3
;; An effect a module file names, given another file as a parameter,
;; unqualified, given a type's parameter and a `proj`'s there (Heist's
;; `fx26-surprises.md`, entry 50: read where its kind was not known, it was
;; left a type, and `holder`'s effect unbound).
(define core (load-module "../module-files/effect-param-core.fx"))
(define user ((load-module "../module-files/effect-param-user.fx") core))
(user::both 1)
