; Accepted: `#:unseal` named and no `#:seal`.
(define-datatype t #:generative #:unseal t-view (a int) (b))
(tagcase (t-view (a 4)) (a (n) n) (b () 0))
