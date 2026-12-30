; Refused
;;; `(get c)` of what is no `ref`.
(define f (subr pure ((x : int)) int (ensures r (= (get x) r))) (lambda (x) x))
