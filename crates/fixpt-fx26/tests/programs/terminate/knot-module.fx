; Rejected: a module kept at `@c`, a value of it a procedure that reads `@c`,
; could fetch itself: a module is a product of its values.
(define-type mt (moduleof (val f (subr (read @c) () int))))
(define loop
  (subr (maxeff (alloc @c) (read @c) (write @c)) () int)
  (lambda ()
    (let ((c (the (ref mt @c)
                  (new (the mt (module (define f (subr (read @c) () int) (lambda () 1))))))))
      (begin
        (set c
             (the mt
                  (module
                    (define f
                      (subr (read @c) () int)
                      (lambda () (let ((m (get c))) ((with m f))))))))
        (let ((m (get c))) ((with m f)))))))
(loop)
