; Unverified
;;; A logic function of what a cell holds, a sealed list's total. With a
;;; solver, every word verifies.
(define-type ints (listof int acyclic))
(define-generative purse ints #:seal up #:unseal down)
(define total
  (subr (read (globals down)) ((p : purse)) int)
  (letrec ((sum (subr pure (ints) int)
                (lambda (xs) (if (null? xs) 0 (+ (car xs) (sum (cdr xs)))))))
    (lambda (p) (sum (down p)))))
(define drop-in
  (subr (maxeff (read @v) (write @v) (read (globals up down)))
        ((n : int) (v : (ref purse @v))) unit
        (ensures r (= (total (new (get v))) (+ n (old (total (get v)))))))
  (lambda (n v) (set v (up (cons n (down (get v)))))))
