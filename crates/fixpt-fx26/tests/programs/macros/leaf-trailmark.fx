;; ! `unquote` is a trailmark, which is no symbol a literal may be
;; A symbol a literal is no name bound to a trailmark, which is one only
;; where its signature writes it.
(define-syntax unquote (trailmark))
(define-syntax two (macro/addressed (symbol symbol) expr) (syntax-rules ((_ s r) (list 's 'r))))
(two a unquote)
