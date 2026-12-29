; Unverified
;;; A logic function defined again is another function: what was known of
;;; the first is not known of the second. The `assert` fails when run.
(define f (subr pure (int) bool) (lambda (x) #t))
(assume (f 1))
(define f (subr pure (int) bool) (lambda (x) #f))
(assert (f 1))
