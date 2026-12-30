; Refused
;;; A `requires` is of entry and an `ensures` of return: that `x` was 0 does
;;; not make it 0 after, so `f` is not a `g`.
(define f
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a))) unit (requires (= (get x) 0)))
  (lambda (x) (set x 1)))
(define g
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a))) unit (requires (= (get x) 0))
        (ensures r (= (new (get x)) 0)))
  f)
