; A field's sum or product built where its type says: `#:at`'s in the
; place, the heap's (a type with no `#:at`) in the heap, as each must be.
(define-type (cell (r place))
  (productof (#:here (productof (#:x int) #:at (acyclic r)))
             (#:there (productof (#:y int)))
             #:at (acyclic r)))
(define f (subr spin (int) int)
  (lambda (n)
    (letrena r
      (let ((c (the (cell r) (placing-in r (product (#:here (product (#:x n)))
                                                    (#:there (product (#:y 2))))))))
        (+ (extract (extract c #:here) #:x) (extract (extract c #:there) #:y))))))
(f 40)
