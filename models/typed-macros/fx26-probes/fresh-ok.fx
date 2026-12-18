;; EMBEDDING.md, entry 5: `fresh` as a procedure taking a `plambda` over
;; the new world (rank 2).  Checks, and runs to 7.
(define-generative (code (w type)) int #:seal mk-code #:unseal get-code)
(define-generative (binder (a type) (b type)) symbol #:seal mk-binder #:unseal get-binder)
(define* c-ref (poly ((a type) (b type)) (subr pure ((binder a b)) (code b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj mk-code b) 7))))
;; Polymorphic in the callback's effect.
(define* fresh (poly ((s type) (t type) (e effect))
                 (subr e ((poly ((w type)) (subr e ((binder s w)) t))) t))
  (plambda ((s type) (t type) (e effect))
    (lambda (k) ((proj k s) ((proj mk-binder s s) 'x)))))
;; A template in world s that makes a world, uses it, and returns an int.
(define* tmpl (poly ((s type)) (subr pure () int))
  (plambda ((s type))
    (lambda ()
      ((proj fresh s int (read (globals c-ref get-code mk-code)))
       (plambda ((w type))
         (lambda ((b (binder s w))) ((proj get-code w) ((proj c-ref s w) b))))))))
((proj tmpl int))
