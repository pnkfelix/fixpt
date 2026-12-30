; Unverified
;;; What an invariant calls, defined again, is another function: what was
;;; made before it satisfies the first.
(define ok? (subr pure (int) bool) (lambda (n) (< 0 n)))
(define-datatype pos #:generative #:witness (pos-of 1)
  (pos-of (n : int) #:invariant (ok? n)))
(define p (pos-of 1))
(define ok? (subr pure (int) bool) (lambda (n) (< 5 n)))
(define f
  (subr pure ((p : pos)) int (ensures r (< 5 r)))
  (lambda (p) (tagcase p (pos-of (n) n))))
(f p)
