; Unverified
;;; `new` of a procedure that may return again (`(comefrom @k)`), `old` being
;;; refused there: it is so at each return. `put` returns three times, by
;;; `k`, kept; by the last, `c` is two more than when `put` was called.
(define c (ref int @c) (new 0))
(define kept (ref (listof (subr (goto @k) (int) void) const) @s) (new nil))
(define-effect keeps (maxeff (write @s) (read (globals kept))))
(define put
  (subr (maxeff spin keeps (read @c) (write @c) (read (globals c)) (comefrom @k)) () int
        (ensures r (= r (new (get c)))))
  (lambda ()
    (let ((x ((proj (proj (proj cwcc @k) int) keeps)
              (lambda (k) (begin (set kept (cons k nil)) 0)))))
      (begin (set c x) (get c)))))
(let* ((was (get c)) (n (put)))
  (if (< n 2) ((car (get kept)) (+ n 1)) (assert (= n (+ was 2)))))
