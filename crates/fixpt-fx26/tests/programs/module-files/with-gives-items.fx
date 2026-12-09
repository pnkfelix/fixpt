;;; A module file whose items open a module that gives `if` and its own
;;; macro's name (`modules/with-gives-file.fx`; `TODO.md` §341, 5).
(module-parameters ())
(define-syntax clamp (macro (_ expr) expr) (syntax-rules ((_ e) (* e 2))))
(define lib ((load-module "with-gives-lib.fx")))
(define r int (with lib (clamp 1)))
(define s int (clamp 1))
(define t int (with lib (if 1 2 3)))
