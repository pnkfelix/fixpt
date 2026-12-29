; Rejected: outside its module, a datatype is abstract, its variants not shown.
(define m (module (define-datatype t #:generative (a int) (b))))
(with m (tagcase (a 3) (a (n) n) (b () 0)))
