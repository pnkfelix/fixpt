; Verified
;;; `(new e)` is of all `e` reads, a proposition's or an integer's.
(define f
  (subr (maxeff (read @a) (write @a))
        ((x : (ref int @a)) (y : (ref int @a))) unit
        (ensures r
                 (and (new (<= (get x) 3)) (= (new (- (get x) (get y))) (new (- 3 (get y)))))))
  (lambda (x y) (set x 3)))
