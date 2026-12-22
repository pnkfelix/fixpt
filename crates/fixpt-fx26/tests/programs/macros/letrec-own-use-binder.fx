;; => 6
;; A use's binder in the template's own `letrec`'s `lambda` (Heist's
;; `kit/macros.fx`, `do-each`): the `lambda` is in `go`'s scope, which the
;; rest of the bindings says (`()`), and its binder `l` the use's, placed
;; past `go`. The one checker once refused it, the `lambda` placed outside
;; `go`'s scope by a world not known yet when it was reached.
(define-syntax sum-each
  (macro (_ (l @ bvar desc expr) body @ expr) expr
    (bind l in body))
  (syntax-rules
    ((_ (l t init) body)
     (letrec ((go (subr pure (t) int) (lambda (l) (if (null? l) 0 (+ body (go (cdr l)))))))
       (go init)))))
(sum-each (l (listof int acyclic) (list 1 2 3)) (car l))
