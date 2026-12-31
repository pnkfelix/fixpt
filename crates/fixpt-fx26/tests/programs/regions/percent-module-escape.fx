;; ! this is a %m..t, and `%m..t` is a module's abstract type, not known outside the scope where the module is named
;; Refused (`TODO.md` §366): a module bound to a name of `%` has its
;; abstract types named for it, as any binding does. Accepted before, by
;; both checkers: a `%` name was taken for the front end's own binding,
;; never renamed, so `t` left `letrena`'s scope and its lists were read
;; after the region ended (all three `(5000 5001)`). The front end's own
;; bindings are named with `§`, which no program writes.
(define leak (lambda ((n int))
  (letrena r
    (let ((%m (module (define-generative t (listof int r) #:seal up #:unseal down)
                         (define mk (subr (alloc r) (int) t)
                           (lambda (k) (up (rcons r k (rcons r (+ k 1) nil))))))))
      ((with %m mk) n)))))
(define x (leak 3))
(define y (leak 100))
(define z (leak 5000))
(list x y z)
