;; Pinned bytevectors (TODO.md §336): `make-pinned-bytevector` makes one
;; that never moves while it lives, and every bytevector operation takes it.
;; Written, then lists made and dropped until the heap has collected, then
;; read: what was written is there. Beside it, an ordinary one, the same.
(define* fill! (subr (maxeff (write @b) spin) ((bytevectorof @b) int int) unit)
  (lambda (bv i n)
    (if (>= i n)
        #u
        (begin (bytevector-u8-set! bv i (int->u8 (modulo i 251))) (fill! bv (+ i 1) n)))))
(define* sum-bytes (subr (maxeff (read @b) spin) ((bytevectorof @b) int int) int)
  (lambda (bv i acc)
    (if (>= i (bytevector-length bv)) acc (sum-bytes bv (+ i 1) (+ acc (bytevector-u8-ref bv i))))))
(define* total (subr spin ((listof int acyclic)) int)
  (lambda (xs) (if (null? xs) 0 (+ (car xs) (total (cdr xs))))))
(define* churn (subr (maxeff (read (globals total)) spin) (int int) int)
  (lambda (k acc)
    (if (= k 0) acc (churn (- k 1) (+ acc (total (list k k k k k k k k)))))))
(define* pinned (subr (maxeff (read (globals fill! sum-bytes churn))
                              (alloc @b) (read @b) (write @b) spin)
                      () (listof int acyclic))
  (lambda ()
    (let ((p (the (bytevectorof @b) (make-pinned-bytevector 20000 (int->u8 3))))
          (o (the (bytevectorof @b) (make-bytevector 20000 (int->u8 3))))
          (none (the (bytevectorof @b) (make-pinned-bytevector 0 (int->u8 0)))))
      (begin
        (fill! p 0 1000)
        (fill! o 0 1000)
        (let ((made (churn 20000 0)))
          (begin
            (bytevector-copy! o 1000 p 0 10)
            (list (bytevector-length p) (sum-bytes p 0 0) (sum-bytes o 0 0)
                  (if (bytevector=? p o) 1 0)
                  (bytevector-u8-ref (the (bytevectorof @b) (bytevector-copy p 990 1010)) 15)
                  (bytevector-length none) (if (> made 0) 1 0))))))))
(pinned)
