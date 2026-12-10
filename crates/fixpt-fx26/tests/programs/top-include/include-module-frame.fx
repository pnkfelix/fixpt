;; => (9 9 19)
;; A top-level `(include m)` of a `module` whose macro names a value it hides (`TODO.md` §341, C's
;; rest, step 3): its uses so brought reach it through the global and the module's frame, `(with
;; (with m %frame:…) s)`, as a use where `m` is opened does through the path.
(define m (module (hide (define s int 9)) (define-syntax gets (syntax-rules ((_ e) (+ e s))))))
(include m)
(list (with m (gets 0)) (gets 0) (let ((s 1)) (gets 10)))
