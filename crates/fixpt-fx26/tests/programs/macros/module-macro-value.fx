;; ! `twice` is defined twice in this module, as a value and as a macro
;; A `module`'s macro is a member apart from its values: not of a value's
;; name (`TODO.md` §341, 5, C).
(define m (module (define twice int 1) (define-syntax twice (syntax-rules ((_ e) (* 2 e))))))
0
