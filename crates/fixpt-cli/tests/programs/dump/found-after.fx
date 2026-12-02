;;; A mapping by identity filled as the program loads, looked up after a
;;; resume (Heist's `fixpt-mapping-in-dump.md`): its hashes hold addresses,
;;; which the dump changed, so it must know to hash again; and one by
;;; structure, whose hashes hold none. 0 if each finds its key.
(define-type slots (arrayof int @r))
(define-type ints (listof int acyclic))
(define a slots (make-array 1 7))
(define t (the (mapping slots string @r) (make-mapping (identity-of slots))))
(define u (the (mapping ints string @r) (make-mapping (identity-of ints))))
(begin (mapping-set! t a "found") (mapping-set! u (list 1 2 3) "found"))
(define main (subr (maxeff spin (read @globals) (read @r) (alloc @r)) () int)
  (lambda ()
    (+ (if (string=? (mapping-ref t a "missing") "found") 0 1)
       (if (string=? (mapping-ref u (list 1 2 3) "missing") "found") 0 2))))
