; Verified
;;; What was just written is what is read, until something may write there;
;;; and ways that join, each having written, a case each.
(define known
  (subr (maxeff (alloc @c) (alloc @d) (read @c) (write @c) (write @d)) ((n : int) (b : bool))
        unit)
  (lambda (n b)
    (let ((c (the (ref int @c) (new n))) (d (the (ref int @d) (new 0))))
      (begin
        (set d 5)
        (assert (= (get c) n))
        (if b (set c 1) (set c 2))
        (assert (<= 1 (get c)))
        (assert (<= (get c) 2))))))
