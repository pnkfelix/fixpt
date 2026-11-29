;; ! `"b"` is not a symbol
;; A use writes a literal of the kind its signature says: a string is no
;; symbol.
(define-syntax two (macro/addressed (symbol symbol) expr) (syntax-rules ((_ s r) (list 's 'r))))
(two a "b")
