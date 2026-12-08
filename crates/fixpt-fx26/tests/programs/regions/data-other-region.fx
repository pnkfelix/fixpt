; Rejected: a sum in arena `r` is not one in the heap.
(define f (subr spin (int) int)
  (lambda (n)
    (letrena r
      (let ((g (the (subr pure ((sumof (#:some int))) int) (lambda (s) (tagcase s (#:some k k))))))
        (g (placing-in r (sum #:some n)))))))
