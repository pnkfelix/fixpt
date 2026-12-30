; Refused
;;; A cell whose reading the procedure's effect does not say.
(define f
  (subr pure ((x : (ref int @a))) int (ensures r (= (get x) (old (get x)))))
  (lambda (x) 0))
