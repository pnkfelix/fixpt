; Unverified
;;; A type no value is of would prove anything of what is given one: so its
;;; witness is owed, and there is none here.
(define-datatype none #:generative #:witness (none-of 0)
  (none-of (n : int) #:invariant (< n n)))
(define absurd
  (subr pure ((x : none)) unit (ensures r (< 0 0)))
  (lambda (x) (tagcase x (none-of (n) #u))))
(define f
  (subr (read (globals absurd)) () unit)
  (lambda () (begin (ghost (absurd (error "none"))) (assert #f))))
