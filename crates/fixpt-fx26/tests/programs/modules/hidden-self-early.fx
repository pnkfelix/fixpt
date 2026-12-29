;; ! `d` would hide a procedure that could be given itself, unseen: it must say `spin`
;; As `hidden-self.fx`, through a generative type that names the module's
;; before the module is made.
(define m
  (module
    (define-generative d (subr pure (w) int) #:seal mk #:unseal get)
    (define make (subr pure ((subr pure (w) int)) d) (lambda (f) (mk f)))
    (define call (subr pure (d w) int) (lambda (f x) ((get f) x)))))
(define-generative w (select m d) #:seal up #:unseal down)
(define self
  (subr pure (w) int)
  (let ((call (with m call)) (down down)) (lambda (x) (call (down x) x))))
(self (up ((with m make) self)))
