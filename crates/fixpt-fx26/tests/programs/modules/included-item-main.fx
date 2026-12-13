;; => 14
;; A module file's items that use the values it includes
;; (`module-files/included-item.fx`, `TODO.md` §133): compiled alike by
;; both compilers.
(define m (load-module "../module-files/included-item.fx"))
(+ (get ((with m z))) (get ((with m y))))
