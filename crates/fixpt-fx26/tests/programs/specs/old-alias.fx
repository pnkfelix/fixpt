; Unverified
;;; Two cells of one region may be one cell, so writing the one may change
;;; the other: false, where both are given the same.
(define alias
  (subr (maxeff (read @a) (write @a))
        ((x : (ref int @a)) (y : (ref int @a))) unit
        (ensures r (= (new (get y)) (old (get y)))))
  (lambda (x y) (set x 1000)))
