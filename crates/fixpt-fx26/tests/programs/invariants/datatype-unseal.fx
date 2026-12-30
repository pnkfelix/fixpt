; Accepted
;;; Of an `#:unseal` nothing is owed; so it may stand beside an invariant.
(define-datatype pos #:generative #:unseal out #:witness (pos-of 1)
  (pos-of (n : int) #:invariant (< 0 n)))
(tagcase (out (pos-of 3)) (pos-of (n) n))
