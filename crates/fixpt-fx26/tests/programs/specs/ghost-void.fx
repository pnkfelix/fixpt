; Unverified
;;; What gives a `void` never returns, but ghost code goes on: a test of one
;;; shows no way untaken.
(define f
  (subr pure () unit)
  (lambda ()
    (begin (ghost (let ((v (the void (error "none")))) (if v #u #u))) (assert #f))))
(f)
