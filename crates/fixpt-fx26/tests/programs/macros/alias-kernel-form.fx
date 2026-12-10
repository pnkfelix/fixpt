;; => (1 42 2 7 3)
;; An alias of a kernel's form (`TODO.md` §341, 5, B): `(define-syntax
;; my-if #%fx::if)`, or `if` itself, binds `my-if` to the form's entry, so
;; `(my-if …)` is `if`'s form; a definition's form too, `my-define`. A
;; local binder shadows it as it shadows any macro's name; a template that
;; writes it means the form wherever the macro is used.
(define-syntax my-if #%fx::if)
(define-syntax also-if if)
(define-syntax my-define #%fx::define)
(my-define answer 42)
(define-syntax pick (syntax-rules ((_ c a b) (also-if c a b))))
(list (my-if #t 1 0) answer
      (let ((my-if (lambda ((a int) (b int) (c int)) b))) (my-if 1 2 3))
      (let ((also-if 5)) (pick #f also-if 7))
      (also-if (my-if #f #f #t) 3 4))
