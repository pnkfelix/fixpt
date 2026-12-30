; Refused
;;; A cell the procedure writes is of two moments, so its `ensures` says
;;; which it means, by `old` or `new`.
(define f
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a))) unit (ensures r (= (get x) 1)))
  (lambda (x) (set x 1)))
