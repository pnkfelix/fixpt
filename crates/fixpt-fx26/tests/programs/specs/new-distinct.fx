; Verified
;;; `r` is `distinct`, so is no `@b`: what is there does not change, and is
;;; of one moment.
(define f
  (poly ((r region distinct))
    (subr (maxeff (read @b) (write r))
          ((x : (ref int r)) (y : (ref int @b))) unit
          (ensures q (= (get y) (old (get y))))))
  (plambda ((r region distinct)) (lambda (x y) (set x 1))))
