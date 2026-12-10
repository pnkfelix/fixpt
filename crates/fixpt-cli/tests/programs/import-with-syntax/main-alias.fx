;; A file's aliases (`alias-lib.fx`), its macros, which
;; `import-with-syntax` brings, each the entry it was in its file
;; (`TODO.md` §341, 5, B).
(define lib (load-module "alias-lib.fx"))
(import-with-syntax lib)
(list (my-if #t 1 2) (cond (#f 0) (my-else 3)) (pick -1) (pick 0) (pick 5))
