;;; Multi-byte integers in bytes natively (`TODO.md` §337, 1), at offset `k`
;;; of a bytevector and of a slice of it, each way: in line, and by the
;;; primitive where machine code leaves it, a 64-bit one past a fixnum,
;;; read and written. For `tests/direct.rs`, collecting often too.
(define* edges (subr (maxeff (alloc @b) (read @b) (write @b)) (int) (listof int acyclic))
  (lambda (k)
    (let ((bv (the (bytevectorof @b) (make-bytevector 40 (int->u8 255)))))
      (begin
        (bytevector-u64-set! bv k 18446744073709551615 'big)
        (bytevector-s32-set! bv (+ k 8) -5 'little)
        (bytevector-u16-set! bv (+ k 12) 65535 'big)
        (bytevector-s64-set! bv (+ k 14) -2 'big)
        (list (bytevector-u64-ref bv k 'little) (bytevector-s64-ref bv k 'big)
              (bytevector-s32-ref bv (+ k 8) 'little) (bytevector-u32-ref bv (+ k 8) 'big)
              (bytevector-u16-ref bv (+ k 12) 'little) (bytevector-s64-ref bv (+ k 14) 'big)
              (bytes-u32-ref (bytes-slice bv k 20) 8 'big)
              (bytes-s16-ref (bytes-slice bv (+ k 1) 30) 13 'little))))))
(edges 3)
