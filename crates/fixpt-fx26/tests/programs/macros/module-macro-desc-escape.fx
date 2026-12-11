;; ! %hidden:g` is a module's abstract type, not known outside the scope where the module is named
;; A `module`'s macro whose template names a type its module hides, through its frame, of a
;; module an expression makes (`TODO.md` §341, C's rest): the type is that opening's own, which
;; does not leave the `with`.
(define mk (lambda ((n int)) (module
  (hide (define-generative g int #:seal up-g #:unseal down-g) (define k g (up-g n)))
  (define-syntax get (syntax-rules ((_) (the g k)))))))
(with (mk 3) (get))
