; Verified
;;; Cells given: swapped, of two regions, so not one cell; one capped, on
;;; one way written and on the other not; one flipped, of a `bool`; and a
;;; loop's, `old` what the loop's start was given, not each turn.
(define swap
  (subr (maxeff (read @a) (write @a) (read @b) (write @b))
        ((x : (ref int @a)) (y : (ref int @b))) unit
        (ensures r (and (= (new (get x)) (old (get y))) (= (new (get y)) (old (get x))))))
  (lambda (x y) (let ((t (get x))) (begin (set x (get y)) (set y t)))))
(define cap
  (subr (maxeff (read @a) (write @a))
        ((x : (ref int @a)) (n : int)) unit
        (ensures r (and (<= (new (get x)) n) (<= (new (get x)) (old (get x))))))
  (lambda (x n) (if (< n (get x)) (set x n) #u)))
(define flip
  (subr (maxeff (read @a) (write @a)) ((x : (ref bool @a))) unit
        (ensures r
                 (and (implies (new (get x)) (not (old (get x))))
                      (implies (not (new (get x))) (old (get x))))))
  (lambda (x) (set x (not (get x)))))
(define down
  (subr (maxeff (read @a) (write @a) (read (globals down)) spin)
        ((x : (ref int @a)) (n : int)) unit (requires (<= 0 n))
        (ensures r (= (new (get x)) (- (old (get x)) n))))
  (lambda (x n) (if (= n 0) #u (begin (set x (- (get x) 1)) (down x (- n 1))))))
