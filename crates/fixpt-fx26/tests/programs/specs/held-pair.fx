; Unverified
;;; As `held-ref.fx`, of a pair.
(define two
  (subr (maxeff (alloc @c) (read @c) (write @c)) ((n : int)) unit)
  (lambda (n)
    (let* ((c (the (pairof int int @c) (cons n n))) (a (car c)))
      (begin (set-car! c (+ n 1)) (let ((b (car c))) (assert (= a b)))))))
(two 1)
