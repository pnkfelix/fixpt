;; => (1000 1 2000 2 2000 2)
;; Two instances of one file, `a` and `a:b`, have their macros by names
;; apart (`TODO.md` §366): `a`'s `d` expands to `a`'s `b:c`. Before, the
;; names were `%syntax:key@a:b:c` for both `a`'s `b:c` and `a:b`'s `c`, so
;; `a`'s `d` ticked `a:b`'s counter by 1, `(1 2 3 4 0 4)`.
(define a ((proj (load-module "../module-files/colon-macros.fx") @globals)))
(define a:b ((proj (load-module "../module-files/colon-macros.fx") @globals)))
(import-with-syntax a (only d))
(import-with-syntax a:b (only c))
(list (d) (c) (d) (c) (with a (tick 0)) (with a:b (tick 0)))
