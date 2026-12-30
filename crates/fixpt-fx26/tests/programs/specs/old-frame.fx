; Verified
;;; The effect is the frame: a callee that does not write `@b` leaves what is
;;; there as it was, and nobody says so.
(define cap
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a)) (n : int)) unit)
  (lambda (x n) (if (< n (get x)) (set x n) #u)))
(define framed
  (subr (maxeff (read @a) (write @a) (read @b) (read (globals cap)))
        ((x : (ref int @a)) (y : (ref int @b))) unit
        (ensures r (= (get y) (old (get y)))))
  (lambda (x y) (begin (cap x 3) (cap x 2))))
