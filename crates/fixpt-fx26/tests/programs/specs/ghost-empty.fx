; Unverified
;;; No value is a `u`, so `absurd` never returns, and its `ensures` would
;;; hold of every one; but ghost code that fails to make one goes on.
(define-datatype u #:generative (mk u))
(define absurd
  (subr pure ((x : u)) unit (ensures r #f))
  (letrec ((go (subr pure ((x : u)) unit (ensures r #f))
               (lambda (x) (tagcase x (mk (y) (go y))))))
    (lambda (x) (go x))))
(define f
  (subr (read (globals absurd)) () unit)
  (lambda () (begin (ghost (absurd (error "none"))) (assert #f))))
(f)
