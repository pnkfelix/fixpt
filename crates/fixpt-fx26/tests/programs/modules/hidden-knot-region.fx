;; ! `rr` would hide a procedure whose effect has `(read r)`: kept where it reads, it could reach itself, unseen, so it must say `spin`
;; As `hidden-knot-generative.fx`, the region it reads one it is given.
(define m
  (module
    (define-generative (rr (r region)) (subr (read r) () int) #:seal up #:unseal down)
    (define mk
      (poly ((r region)) (subr pure ((subr (read r) () int)) (rr r)))
      (plambda ((r region)) (lambda (f) ((proj up r) f))))
    (define run
      (poly ((r region)) (subr (read r) ((rr r)) int))
      (plambda ((r region)) (lambda (x) (((proj down r) x)))))))
(define mk1 (with m mk))
(define run1 (with m run))
(define loop
  (subr (maxeff (alloc @c) (read @c) (write @c) (read (globals mk1 run1))) () int)
  (lambda ()
    (let ((c (the (ref ((select m rr) @c) @c) (new ((proj mk1 @c) (lambda () 1))))))
      (begin
        (set c ((proj mk1 @c) (lambda () ((proj run1 @c) (get c)))))
        ((proj run1 @c) (get c))))))
(loop)
