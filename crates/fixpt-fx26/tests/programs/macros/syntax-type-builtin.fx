;; ! `expr` is a syntax type already, which a definition does not name again
;; A syntax type no definition binds is not named again.
(define-syntax expr (syntax-type data))
1
