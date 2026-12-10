;; => (3 3)
;; A `module`'s macro whose template names what is bound around the module, a `lambda`'s parameter
;; (`TODO.md` §341, C's rest, steps 2 and 3): in its items, the parameter; where its module is
;; opened, the parameter's value when the module was made, through the module's frame.
(define mk (lambda ((a int))
  (module
    (define-syntax geta (syntax-rules ((_) a)))
    (define z int (geta)))))
(define i (mk 3))
(list (with i z) (with i (geta)))
