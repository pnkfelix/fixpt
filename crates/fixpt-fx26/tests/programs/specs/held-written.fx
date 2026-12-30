; Verified
;;; What a cell not read yet holds after two ways that each wrote it.
(define f
  (subr (maxeff (read @a) (write @a)) ((x : (ref int @a)) (b : bool)) int (ensures r (<= 7 r)))
  (lambda (x b) (begin (if b (set x 7) (set x 8)) (get x))))
