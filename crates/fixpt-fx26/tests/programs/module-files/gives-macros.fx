;; A module file that gives macros, members of its module's shape, which
;; `with` and `include` of a load of it bring (`TODO.md` §341, 5, C): its
;; own `if`, a sum, and `twice` and `plus-base`, whose `base` is this
;; file's, whatever the importer calls `base`; `clamp` hidden.
(define-syntax if (macro (_ expr expr expr) expr) (syntax-rules ((_ a b c) (+ a (+ b c)))))
(define-syntax twice (macro (_ expr) expr) (syntax-rules ((_ e) (let ((w e)) (+ w w)))))
(define base int 5)
(define-syntax plus-base (macro (_ expr) expr) (syntax-rules ((_ e) (+ e base))))
(hide (define-syntax clamp (macro (_ expr) expr)
        (syntax-rules ((_ e) (let ((v e)) (#%fx::if (> v 9) 9 v))))))
(define-syntax clamped (macro (_ expr) expr) (syntax-rules ((_ e) (clamp e))))
