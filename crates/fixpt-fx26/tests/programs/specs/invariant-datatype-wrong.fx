; Unverified
;;; `flip` may make a span that ends before it starts.
(define-datatype span #:generative
  (none)
  (from (lo : int) (hi : int) #:invariant (<= lo hi)))
(define flip
  (subr (read (globals from)) ((s : span)) span)
  (lambda (s) (tagcase s (none () s) (from (lo hi) (from hi lo)))))
