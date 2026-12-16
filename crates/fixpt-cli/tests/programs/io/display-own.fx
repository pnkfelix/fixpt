;; A program's own `display`, as Heist's editor defines one: its, not the
;; standard one, wherever it is in scope; and `write` a parameter's name.
(define display (subr pure (int) int) (lambda (x) (* x 10)))
(define f (subr pure (int) int) (lambda (write) (+ write 1)))
(write-out (int->string (+ (display 3) (f 4))))
