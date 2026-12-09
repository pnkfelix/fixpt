;; => (#f #t)
;; A trailmark a module gives, in a macro's use in the `with`'s body: the
;; variable, as under a `let` (`TODO.md` §341, 5).
(define-syntax pick-else (macro (_ (oneof (trailmark else) expr)) expr)
  (syntax-rules #:trailmarks (else) ((_ else) #t) ((_ e) e)))
(define lib ((load-module "../module-files/with-gives-lib.fx")))
(list (with lib (pick-else else)) (pick-else else))
