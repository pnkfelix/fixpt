;; => (1 2 1 2)
;; A file's key with `@` in it, `at-macros.fx@x`, and another file's
;; instance `x`, `at-macros.fx` and `x`, have their macros by names apart
;; (`TODO.md` §366): the key is barred in the name, `§syntax:f|…@x|:c`,
;; where the instance's is `§syntax:f…at-macros.fx@x:c`. Before, both
;; were `%syntax:…at-macros.fx@x:c`, so `g`'s `e` wrote `x`'s `c`, the
;; one defined first, `(1 1 1 1)`.
(define g (load-module "../module-files/at-macros.fx@x"))
(define x ((proj (load-module "../module-files/at-macros.fx") @globals)))
(import-with-syntax g (only e))
(import-with-syntax x (only c))
(list (c) (e) (c) (e))
