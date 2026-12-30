; Unverified
;;; What a `ref` holds is not one value: read again after a write, another,
;;; so the `assert` is not proved (it was, each read of a field one term).
(define two
  (subr (maxeff (read @c) (write @c)) ((c : (ref int @c))) unit)
  (lambda (c) (let ((a (get c))) (begin (set c (+ a 1)) (let ((b (get c))) (assert (= a b)))))))
