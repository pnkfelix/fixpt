;; => (1 7 5)
;; A top-level `(include m)` of a `module` that gives a trailmark brings it
;; by its name (`TODO.md` §341, 5, C), which the module's `pick` matches; a
;; `let` of `mark` makes it a variable.
(define m (module
  (define-syntax mark (trailmark))
  (define-syntax pick (macro (_ (oneof (trailmark mark) expr)) expr)
    (syntax-rules #:trailmarks (mark) ((_ mark) 1) ((_ e) e)))))
(include m)
(list (pick mark) (pick 7) (let ((mark 5)) (pick mark)))
