; Accepted
;;; A variant's invariant, of its named members (`TODO.md` §362); a member
;;; may be named and say nothing.
(define-datatype span #:generative
  (none)
  (from (lo : int) (hi : int) #:invariant (<= lo hi))
  (both (a : span) span))
(define low
  (subr pure ((s : span)) int)
  (lambda (s) (tagcase s (none () 0) (from (lo hi) lo) (both (a b) 1))))
(low (both (from 1 4) (none)))
