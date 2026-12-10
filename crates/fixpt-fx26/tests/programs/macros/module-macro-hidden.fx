;; ! `k`, which a macro of a `module` names, is hidden in that module: not where the macro is used outside it
;; A `module`'s macro used where the module is opened names what the
;; module gives (`TODO.md` §341, 5, C): not a value it hides.
(define m (module
  (hide (define k int 10))
  (define-syntax twice (syntax-rules ((_ e) (* 2 (+ e k)))))
  (define f (lambda ((x int)) (twice x)))))
(list (m::f 1) (with m (twice 1)))
