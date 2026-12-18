;; EMBEDDING.md, entry 5: code of the new world cannot leave as code of
;; the old.  Refused: "a (code s) is expected here, and this is a (code w)".
(define-generative (code (w type)) int #:seal mk-code #:unseal get-code)
(define-generative (binder (a type) (b type)) symbol #:seal mk-binder #:unseal get-binder)
(define* c-ref (poly ((a type) (b type)) (subr pure ((binder a b)) (code b)))
  (plambda ((a type) (b type)) (lambda (x) ((proj mk-code b) 7))))
(define* fresh (poly ((s type) (t type))
                 (subr pure ((poly ((w type)) (subr pure ((binder s w)) t))) t))
  (plambda ((s type) (t type)) (lambda (k) ((proj k s) ((proj mk-binder s s) 'x)))))
(define* tmpl (poly ((s type)) (subr pure () (code s)))
  (plambda ((s type))
    (lambda ()
      ((proj fresh s (code s))
       (plambda ((w type)) (lambda ((b (binder s w))) ((proj c-ref s w) b)))))))
0
