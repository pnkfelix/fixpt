; Frozen bloblets are covariant too, through a recursive type.
(define-type n1 (sumof (a int)))
(define-type n2 (sumof (a int) (b int)))
(define-type b1 (bloblet (fields n1 b1) const))
(define-type b2 (bloblet (fields n2 b2) const))
(define f (subr pure (b2) int) (lambda (x) 0))
(define* g (subr pure (b1) int) (lambda (x) (f x)))
