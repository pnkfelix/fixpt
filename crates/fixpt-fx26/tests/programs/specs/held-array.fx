; Unverified
;;; As `held-ref.fx`, of an array.
(define two
  (subr (maxeff (alloc @c) (read @c) (write @c)) ((n : int)) unit)
  (lambda (n)
    (let* ((c (the (arrayof int @c) (make-array 1 n))) (a (array-ref c 0)))
      (begin (array-set! c 0 (+ n 1)) (let ((b (array-ref c 0))) (assert (= a b)))))))
(two 1)
