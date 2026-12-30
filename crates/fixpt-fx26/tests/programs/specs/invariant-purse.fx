; Unverified
;;; A purse holds no negative integer: owed where one is made, known where
;;; one is opened. With a solver, every word verifies.
(define-type ints (listof int acyclic))
(define fair?
  (subr pure (ints) bool)
  (letrec ((go (subr pure (ints) bool)
               (lambda (xs) (if (null? xs) #t (and (<= 0 (car xs)) (go (cdr xs)))))))
    (lambda (xs) (go xs))))
(define-generative purse ints
  #:seal up #:unseal down #:invariant (xs (fair? xs)) #:witness nil)
(define drop-in
  (subr (read (globals up down)) ((n : int) (p : purse)) purse (requires (<= 0 n)))
  (lambda (n p) (up (cons n (down p)))))
(define first-coin
  (subr (read (globals down)) ((p : purse)) int (ensures r (<= 0 r)))
  (lambda (p) (let ((xs (down p))) (if (null? xs) 0 (car xs)))))
(first-coin (drop-in 3 (up nil)))
