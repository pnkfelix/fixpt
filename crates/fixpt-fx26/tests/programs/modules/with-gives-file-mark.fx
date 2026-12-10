;; => (1 7 1 6)
;; A `with` of a load of a file brings its trailmarks as it brings its
;; macros (`TODO.md` §341, 5, C): `mark` in its body is the file's, which
;; `pick` matches, a `let` around the `with` no matter; a `let` of `mark`
;; inside it makes `mark` that variable, which `pick` does not match.
(define lib (load-module "../module-files/gives-marks.fx"))
(list (with lib (pick mark)) (with lib (pick 7)) (let ((mark 5)) (with lib (pick mark)))
      (with lib (let ((mark 6)) (pick mark))))
