;; => (101 2 6)
;; A module file's items open a module that gives `if` and the file's own
;; macro's name: what the items before give, read as each item is
;; (`TODO.md` §341, 5).
(define m ((load-module "../module-files/with-gives-items.fx")))
(list (with m r) (with m s) (with m t))
