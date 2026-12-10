;; => (12 9 1006)
;; A top-level `include` of a load of a file brings its macros with its
;; other names, as `import-with-syntax` does (`TODO.md` §341, 5, C).
(define lib (load-module "../module-files/gives-macros.fx"))
(include lib)
(list (twice 6) (clamped 30) (plus-base 1001))
