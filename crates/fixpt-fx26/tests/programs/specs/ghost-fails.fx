; Unverified
;;; `ghost` code that would fail proves nothing of the code after it, which
;;; does run: what `error` gives may be anything.
(define f (subr pure ((x : int)) unit) (lambda (x) (begin (ghost (error "no")) (assert #f))))
