; Unverified
;;; An `ensures` with `old` that is false: a run shows it, and what the cell
;;; held.
(define bump
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a))) int
        (ensures r (= (new (get x)) (+ (old (get x)) r))))
  (lambda (x) (begin (set x (+ (get x) 1)) 2)))
