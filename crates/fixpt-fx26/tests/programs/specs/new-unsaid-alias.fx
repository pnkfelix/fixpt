; Refused
;;; Nothing here writes `@b` by name, but `r` may be `@b`.
(define f
  (poly ((r region))
    (subr (maxeff (read @b) (write r))
          ((x : (ref int r)) (y : (ref int @b))) unit
          (ensures q (= (get y) (old (get y))))))
  (plambda ((r region)) (lambda (x y) (set x 1))))
