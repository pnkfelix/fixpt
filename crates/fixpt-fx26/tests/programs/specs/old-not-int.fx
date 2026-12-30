; Refused
;;; A cell of a `bool`, taken for an integer.
(define f (subr (read @a) ((x : (ref bool @a))) int (ensures r (= (get x) r))) (lambda (x) 0))
