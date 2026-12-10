;; A module file whose items open a load of a file that gives macros
;; (`modules/with-macros-file.fx`; `TODO.md` §341, 5, C).
(define lib (load-module "gives-macros.fx"))
(define a (with lib (if 1 2 3)))
(define b (with lib (twice 4)))
