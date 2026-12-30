; Refused
;;; `new` in a `requires`, which is of entry.
(define f
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a))) unit (requires (= (new (get x)) 0)))
  (lambda (x) (set x 1)))
