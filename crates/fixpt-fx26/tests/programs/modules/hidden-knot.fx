;; ! `k` would hide a procedure whose effect has `(read @c)`: kept where it reads, it could reach itself, unseen, so it must say `spin`
;; The module's type hides that a `k` reads `@c`, so nothing would show that
;; one kept at `@c` could reach itself (`hidden-loops.md`, §5.1).
(define m
  (the (moduleof (abs k type)
                 (val up (subr pure ((subr (read @c) () int)) k))
                 (val run (subr (read @c) (k) int)))
       (module
         (define-type k (subr (read @c) () int))
         (define up (subr pure ((subr (read @c) () int)) k) (lambda (f) f))
         (define run (subr (read @c) (k) int) (lambda (x) (x))))))
(with m
  (let* ((run1 run) (r (the (ref k @c) (new (up (lambda () 1))))))
    (begin (set r (up (lambda () (run1 (get r))))) (run1 (get r)))))
