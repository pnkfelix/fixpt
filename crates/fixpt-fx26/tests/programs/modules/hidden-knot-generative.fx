;; ! `k` would hide a procedure whose effect has `(read @c)`: kept where it reads, it could reach itself, unseen, so it must say `spin`
;; As `hidden-knot.fx`, a generative type the module defines.
(define m
  (module
    (define-generative k (subr (read @c) () int) #:seal up #:unseal down)
    (define mk (subr pure ((subr (read @c) () int)) k) (lambda (f) (up f)))
    (define run (subr (read @c) (k) int) (lambda (x) ((down x))))))
(with m
  (let* ((run1 run) (r (the (ref k @c) (new (mk (lambda () 1))))))
    (begin (set r (mk (lambda () (run1 (get r))))) (run1 (get r)))))
