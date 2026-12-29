; Rejected: a generative type given region `@c`, whose representation reads
; the region it is given, is kept at `@c`.
(define-generative (rd (r region)) (subr (read r) () int) #:seal up #:unseal down)
(define loop
  (subr (maxeff (alloc @c) (read @c) (write @c) (read (globals up down))) () int)
  (lambda ()
    (let ((d (proj down @c)) (u (proj up @c)))
      (let ((c (the (ref (rd @c) @c) (new (u (lambda () 1))))))
        (begin (set c (u (lambda () ((d (get c)))))) ((d (get c))))))))
(loop)
