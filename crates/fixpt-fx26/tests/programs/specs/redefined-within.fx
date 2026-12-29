; Verified
;;; Between a global's definitions it is one value, and a logic function
;;; one function.
(define f (subr pure (int) bool) (lambda (x) (< 0 x)))
(define n int 5)
(define n int 6)
(assume (and (= n 6) (f n)))
(assert (= (+ n n) 12))
(assert (f n))
(define f (subr pure (int) bool) (lambda (x) (< x 0)))
(define h (subr (read (globals f)) ((x : int)) int (requires (f x)) (ensures r (= r 1)))
  (lambda (x) (if (f x) 1 2)))
