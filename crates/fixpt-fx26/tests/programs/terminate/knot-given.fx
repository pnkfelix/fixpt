; Rejected: what is kept at `@c` reads nothing itself, but gives a procedure
; that reads `@c`, so it could fetch what gave it (`hidden-loops.md`, §3).
(define-type inner (subr (read @c) () int))
(define-type th (subr pure () inner))
(define loop
  (subr (maxeff (alloc @c) (read @c) (write @c)) () int)
  (lambda ()
    (let ((c (the (ref th @c) (new (lambda () (lambda () 1))))))
      (begin (set c (lambda () (lambda () (((get c)))))) (((get c)))))))
(loop)
