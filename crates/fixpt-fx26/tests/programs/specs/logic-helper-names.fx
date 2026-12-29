; Unverified
;;; A logic function's own helper, `g`, is no global's of a like name, and
;;; an inner `g` is not the outer. With a solver, all but `wrong` verify.
(define g (subr pure (int) int) (lambda (x) 1))
(define f (subr pure ((x : int)) int)
  (letrec ((g (subr pure (int) int) (lambda (x) 2)))
    (letrec ((g (subr pure (int) int) (lambda (x) 3))) (lambda (x) (+ (g x) 1)))))
(define three (subr pure ((x : int)) int (ensures r (= (f x) 4))) (lambda (x) x))
(define one (subr pure ((x : int)) int (ensures r (= (g x) 1))) (lambda (x) x))
(define wrong (subr pure ((x : int)) int (ensures r (= (f x) 2))) (lambda (x) x))
