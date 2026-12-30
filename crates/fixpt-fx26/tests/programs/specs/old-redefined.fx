; Unverified
;;; A cell of a name defined twice: which one the `ensures` reads is not
;;; known, so nothing is proved of it.
(define c (ref int @c) (new 0))
(define c (ref int @c) (new 7))
(define f
  (subr (maxeff (read @c) (write @c) (read (globals c))) () unit
        (ensures r (= (new (get c)) 1)))
  (lambda () (set c 1)))
(f)
