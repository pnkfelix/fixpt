; Unverified
;;; Two lists not `eq?` may be of the same elements, so a way on which they
;;; are is one a run may take, and its `assert` false.
(define-type ints (listof int acyclic))
(define f
  (subr pure ((xs : ints) (ys : ints)) unit)
  (lambda (xs ys)
    (if (or (null? xs) (null? ys) (eq? xs ys)) #u
        (if (and (= (car xs) (car ys)) (null? (cdr xs)) (null? (cdr ys))) (assert #f) #u))))
(f (cons 1 nil) (cons 1 nil))
