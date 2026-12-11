;; => 5
;; A `module`'s macro naming its generative type's conversions, which the module never gives
;; (`TODO.md` §341, C's rest): the module's, through its frame, not the top level's of their
;; names (which gave 999).
(define up-g (lambda ((x int)) x))
(define down-g (lambda ((x int)) 999))
(define m (module
  (define-generative g int #:seal up-g #:unseal down-g)
  (define-syntax get (syntax-rules ((_ e) (down-g (up-g e)))))))
(with m (get 5))
