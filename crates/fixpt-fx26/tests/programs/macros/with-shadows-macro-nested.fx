;; => 400
;; In a use's operand, in a `with` inside another, all the same: `m`'s
;; `clamp`, the macro `twice`'s use around it (`TODO.md` §341, 5).
(define m (module (define clamp (lambda ((x int)) (* x 2)))))
(define n (module (define other 1)))
(define-syntax clamp (macro (_ expr) expr) (syntax-rules ((_ e) (let ((v e)) (if (> v 10) 10 v)))))
(define-syntax twice (macro (_ expr) expr) (syntax-rules ((_ e) (let ((w e)) (+ w w)))))
(with m (with n (twice (clamp 100))))
