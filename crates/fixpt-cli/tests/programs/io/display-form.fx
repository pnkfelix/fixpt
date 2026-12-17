;; `display` and `write` are forms (TODO.md §360): shadowed, the binding's;
;; called, the standard one, printing by its operand's type, which the call
;; tells the rep it is given.
(define f (subr pure (int) int)
  (lambda (n) (let ((display (lambda ((x int)) (+ x 1)))) (display n))))
(define c (ref int @t) (new 3))
(define* g (subr (maxeff (read @t) (io stdout)) () unit)
  (lambda () (begin (display (f 5)) (display c) (write "a") (display (list #\b)))))
(g)
