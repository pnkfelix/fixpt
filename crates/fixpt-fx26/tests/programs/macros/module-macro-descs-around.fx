;; => (4 9 6 6)
;; A `module`'s macro whose template names a description bound around the module (`TODO.md`
;; §341, C's rest): a `plambda`'s type or effect parameter, or a type a module around it hides,
;; through the module's frame, by its alias there, its kind its binder's.
(define mk (plambda ((t type) (e effect)) (lambda ((v t)) (module
  (define-syntax get (syntax-rules ((_) (the t v))))
  (define-syntax run (syntax-rules ((_ x) ((the (subr e () int) (lambda () x))))))))))
(define outer (module
  (hide (define-type t int))
  (define inner (module (define-syntax mk (syntax-rules ((_ x) (the t x))))))))
(list (with ((proj mk int pure) 4) (get)) (with ((proj mk int pure) 4) (run 9))
      (with (with outer inner) (mk 6)) (with outer (with inner (mk 6))))
