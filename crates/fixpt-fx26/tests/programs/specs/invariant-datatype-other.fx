; Unverified
;;; An invariant is of its own variant: nothing is known of `b`'s member.
(define-datatype t #:generative
  (a (n : int) #:invariant (<= 0 n))
  (b (n : int)))
(define value
  (subr pure ((x : t)) int (ensures r (<= 0 r)))
  (lambda (x) (tagcase x (a (n) n) (b (n) n))))
