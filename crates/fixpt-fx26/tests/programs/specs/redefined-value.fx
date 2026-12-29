; Unverified
;;; A global read after it is defined again is not the value read before:
;;; the `assert` fails when run.
(define n int 5)
(assume (= n 5))
(define n int 6)
(assert (= n 5))
