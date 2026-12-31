;;; A file of one expression, for `load-input`, whose local binders of the
;;; kernel's words shadow them in their scope, as a program's and a module
;;; file's do (`TODO.md` §341, 1; Kayak's request, 2026-12-21,
;;; `modules/kernel-bound-files.fx`): `if` and `or` called, `cond` the form.
(lambda ((n int))
  (let ((if (lambda ((a int) (b int) (c int)) (+ a (+ b c))))
        (or (lambda ((x int)) (* x 10))))
    (list (if n 2 3) (or n) (cond ((> n 0) 1) (else 0)))))
