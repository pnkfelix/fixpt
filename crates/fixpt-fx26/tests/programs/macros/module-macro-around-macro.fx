;; ! `inc`, which a macro of a `module` names, is bound around the module: not yet where the macro is used outside it
;; A `module`'s macro whose template uses a macro of a module around it (`TODO.md` §341, C's
;; rest, step 2): in the items of that module, that macro; where the inner module is opened
;; outside it, not yet.
(define o (module
  (define-syntax inc (syntax-rules ((_ e) (+ e 1))))
  (define m (module (define-syntax inc2 (syntax-rules ((_ e) (inc (inc e)))))))))
(with o (with m (inc2 5)))
