; Refused
;;; `new` within `old`: each is of one moment.
(define f
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a))) unit
        (ensures r (= (old (+ (get x) (new (get x)))) 0)))
  (lambda (x) (set x 1)))
