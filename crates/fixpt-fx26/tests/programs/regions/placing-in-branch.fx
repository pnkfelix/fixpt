; Rejected: each value a `placing-in` gives is built by it, through `if`:
; here one branch's is, the other's is not.
(define f (subr pure (int (sumof (#:a int) (#:b int))) int)
  (lambda (n s)
    (letrena r (tagcase (placing-in r (if (= n 0) (sum #:a n) s)) (#:a k k) (#:b k k)))))
