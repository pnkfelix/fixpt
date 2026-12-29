; Rejected: a generative type given an effect that reads `@c` is kept there.
(define-generative (rd (e effect)) (subr e () int) #:seal up #:unseal down)
(define loop
  (subr (maxeff (alloc @c) (read @c) (write @c) (read (globals up down))) () int)
  (lambda ()
    (let ((d (proj down (read @c))) (u (proj up (read @c))))
      (let ((c (the (ref (rd (read @c)) @c) (new (u (lambda () 1))))))
        (begin (set c (u (lambda () ((d (get c)))))) ((d (get c))))))))
(loop)
