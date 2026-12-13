;; ! a use of `for-sum` that no clause of it matches
;; A trailmark matched by its binding, not its name (`TODO.md` §222): a
;; local variable `in` is not the trailmark `in`, so the clause that
;; wants the trailmark does not match (`trailmark-passed-on.fx`).
(define-syntax in (trailmark))
(define-syntax for-sum
  (syntax-rules #:trailmarks (in)
    ((_ x in (a ...) body) (list (let ((x a)) body) ...))))
(let ((in 5)) (for-sum n in (1 2 3) (* n 2)))
