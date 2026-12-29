;; ! `k` would hide a procedure whose effect has `(read @c)`: kept where it reads, it could reach itself, unseen, so it must say `spin`
;; As `hidden-knot.fx`, the module's type a parameter's: a functor's argument
;; is hidden from it as an ascription hides.
(define-type rd (subr (read @c) () int))
(define-type sig
  (moduleof (abs k type) (val up (subr pure (rd) k)) (val run (subr (read @c) (k) int))))
(define go
  (subr (maxeff (alloc @c) (read @c) (write @c)) (sig) int)
  (lambda (m)
    (with m
      (let* ((run1 run) (r (the (ref k @c) (new (up (lambda () 1))))))
        (begin (set r (up (lambda () (run1 (get r))))) (run1 (get r)))))))
(go (module
      (define-type k rd)
      (define up (subr pure (rd) k) (lambda (f) f))
      (define run (subr (read @c) (k) int) (lambda (x) (x)))))
