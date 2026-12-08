; A sum and a product in the heap are where frozen data in arena `r` is
; expected: the heap outlives the arena (frozen data's covariance).
(define f (subr spin (int) int)
  (lambda (n)
    (letrena r
      (let ((get (the (subr (read (acyclic r))
                            ((productof (#:x int) (#:y int) #:at (acyclic r)))
                            int)
                      (lambda (p) (+ (extract p #:x) (extract p #:y))))))
        (+ (get (product (#:x n) (#:y 1))) (get (placing-in r (product (#:x 2) (#:y n)))))))))
(f 20)
