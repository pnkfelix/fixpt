;; => 200
;; A `with` binds the names its module gives, its shape known where its
;; body is expanded (`TODO.md` §341, 5): a macro's name it gives a value of
;; is that value in its body, as under a `let`, refused once.
(define m (module (define clamp (lambda ((x int)) (* x 2)))))
(define-syntax clamp (macro (_ expr) expr) (syntax-rules ((_ e) (let ((v e)) (if (> v 10) 10 v)))))
(with m (clamp 100))
