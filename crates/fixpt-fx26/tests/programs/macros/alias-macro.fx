;; => (7 10 0)
;; An alias of a macro (`TODO.md` §341, 5, B): the same entry, not a copy
;; of its text, so the macro the name was bound to where the alias is
;; defined, a procedural one's procedure too, whatever the name is bound to
;; after.
(define-syntax unless1 (syntax-rules ((_ c e) (if c 0 e))))
(define-syntax my-unless unless1)
(define-syntax twice
  (er-macro-transformer
   (lambda (form rename compare) (let ((t (car (cdr form)))) (list (rename '+) t t)))))
(define-syntax again twice)
(define-syntax twice (syntax-rules ((_ x) 0)))
(list (my-unless #f 7) (again 5) (twice 5))
