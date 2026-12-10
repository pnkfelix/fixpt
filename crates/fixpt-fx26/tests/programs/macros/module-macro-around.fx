;; ! `a`, which a macro of a `module` names, is bound around the module: not yet where the macro is used outside it
;; A `module`'s macro whose template names what is bound around the module, a `lambda`'s
;; parameter, used where its module is opened (`TODO.md` §341, C's rest, step 2): a slot of the
;; module's frame, not yet. In its items it is the parameter.
(define mk (lambda ((a int))
  (module
    (define-syntax geta (syntax-rules ((_) a)))
    (define z int (geta)))))
(define i (mk 3))
(list (with i z) (with i (geta)))
