; Rejected: `go` keeps its `k` at `@c`, and is given one that reads `@c`.
; Its body, checked knowing only `k`'s name, could not tell.
(define-effect ce (maxeff (alloc @c) (read @c) (write @c)))
(define go
  (poly ((k type))
    (subr ce ((subr pure ((subr (read @c) () int)) k) (subr (read @c) (k) int)) int))
  (plambda ((k type))
    (lambda (up run)
      (let ((r (the (ref k @c) (new (up (lambda () 1))))))
        (begin (set r (up (lambda () (run (get r))))) (run (get r)))))))
((proj go (subr (read @c) () int)) (lambda (f) f) (lambda (x) (x)))
