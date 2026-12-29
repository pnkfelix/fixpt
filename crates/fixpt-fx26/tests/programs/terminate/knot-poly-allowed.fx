;; => 6
;; What `knot-poly.fx` may be given: data, and a procedure that
;; does not read `@c`; and `twice`, which keeps nothing, may be given one that
;; does (`docs/research/hidden-loops.md`, §5.3).
(define-effect ce (maxeff (alloc @c) (read @c) (write @c)))
(define go
  (poly ((k type))
    (subr ce ((subr pure ((subr (read @c) () int)) k) (subr (read @c) (k) int)) int))
  (plambda ((k type))
    (lambda (up run) (let ((r (the (ref k @c) (new (up (lambda () 1)))))) (run (get r))))))
(define twice
  (poly ((k type)) (subr pure (k (subr (read @c) (k) int)) (subr (read @c) () int)))
  (plambda ((k type)) (lambda (x run) (lambda () (+ (run x) (run x))))))
(+ ((proj go int) (lambda (f) 1) (lambda (x) (+ x 0)))
   (+ ((proj go (subr pure () int)) (lambda (f) (lambda () 1)) (lambda (f) (f)))
      (let ((c (the (ref int @c) (new 2))))
        (((proj twice (subr (read @c) () int)) (lambda () (get c)) (lambda (f) (f)))))))
