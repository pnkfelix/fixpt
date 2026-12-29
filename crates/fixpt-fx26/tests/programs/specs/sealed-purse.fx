; Unverified
;;; A sealed list, and its total, by a procedure of `total`'s own: `sum`, a
;;; `letrec`'s around the `lambda`, a function of the solver's too. With a
;;; solver, every word verifies.
(define-type ints (listof int acyclic))
(define-generative purse ints #:seal up #:unseal down)
(define total (subr (read (globals down)) ((p : purse)) int)
  (letrec ((sum (subr pure (ints) int)
             (lambda (xs) (if (null? xs) 0 (+ (car xs) (sum (cdr xs)))))))
    (lambda (p) (sum (down p)))))
(define drop-in (subr (read (globals up down)) ((n : int) (p : purse)) purse
                  (ensures r (= (total r) (+ n (total p)))))
  (lambda (n p) (up (cons n (down p)))))
(total (drop-in 3 (drop-in 4 (up nil))))
