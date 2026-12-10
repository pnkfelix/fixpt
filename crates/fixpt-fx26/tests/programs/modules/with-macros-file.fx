;; => (6 8)
;; A module file's items open a load of a file that gives macros: its
;; macros, read as each item is (`TODO.md` §341, 5, C).
(define m (load-module "../module-files/with-macros-items.fx"))
(with m (list a b))
