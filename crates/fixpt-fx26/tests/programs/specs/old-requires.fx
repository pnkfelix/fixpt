; Refused
;;; `old` in a `requires`, which is of entry already.
(define f
  (subr (read @a) ((x : (ref int @a))) int (requires (= (old (get x)) 0)))
  (lambda (x) (get x)))
