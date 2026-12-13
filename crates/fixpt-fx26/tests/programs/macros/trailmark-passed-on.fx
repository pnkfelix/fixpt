;; => (2 4 6)
;; A trailmark matched by its binding, not its name (`TODO.md` §222): an
;; alias of `in` another macro's template passes on is `in`, matched
;; (`trailmark-shadowed.fx`: a local `in` is not).
(define-syntax in (trailmark))
(define-syntax for-sum
  (syntax-rules #:trailmarks (in)
    ((_ x in (a ...) body) (list (let ((x a)) body) ...))))
(define-syntax twice-each (syntax-rules ((_ (a ...)) (for-sum x in (a ...) (* x 2)))))
(twice-each (1 2 3))
