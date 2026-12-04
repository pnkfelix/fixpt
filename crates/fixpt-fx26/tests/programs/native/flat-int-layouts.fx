;;; Flat arrays of each integer layout, each element read and written where
;;; its type is known, so by its layout (`%fx26-flatarray-ref-at`,
;;; `%fx26-flatarray-set-at!`, register code's `prim3imm` and `prim4imm`;
;;; Heist's `fx26-surprises.md`, entry 51): in line, and by the primitive
;;; where machine code leaves it, an `i64` or `u64` past a fixnum. An `i64`
;;; or `u64` element is read raw and written raw where it is raw already:
;;; copied so, and passed to a procedure, boxed.
(define-type ints (listof int @heap))
(define* wide (subr pure (i64 u64) int) (lambda (x y) (+ (i64->int x) (u64->int y))))
(define* layouts (subr (maxeff (alloc @heap) (read @heap) (write @heap) spin) (int) ints)
  (lambda (k)
    (let ((a (make-flatarray (i32-flat) 4 (int->i32 0)))
          (b (make-flatarray (u32-flat) 4 (int->u32 0)))
          (c (make-flatarray (i64-flat) 4 (int->i64 0)))
          (d (make-flatarray (u64-flat) 4 (int->u64 0))))
      (begin
        (flatarray-set! a 1 (int->i32 (- k 2147483648)))
        (flatarray-set! a 3 (int->i32 (+ k 7)))
        (flatarray-set! b 2 (int->u32 (+ k 4294967295)))
        (flatarray-set! c 0 (i64* (int->i64 3037000499) (int->i64 3037000499)))
        (flatarray-set! c 3 (int->i64 (- k 9)))
        (flatarray-set! d 1 (u64* (int->u64 4294967296) (int->u64 4294967295)))
        (flatarray-set! d 2 (int->u64 (+ k 11)))
        (flatarray-set! c 1 (flatarray-ref c 0))
        (flatarray-set! d 3 (flatarray-ref d 1))
        (list (i32->int (flatarray-ref a 1)) (i32->int (flatarray-ref a 3))
              (u32->int (flatarray-ref b 2)) (u32->int (flatarray-ref b 0))
              (i64->int (flatarray-ref c 0)) (i64->int (flatarray-ref c 3))
              (u64->int (flatarray-ref d 1)) (u64->int (flatarray-ref d 2))
              (i64->int (flatarray-ref c 1)) (u64->int (flatarray-ref d 3))
              (wide (flatarray-ref c 1) (flatarray-ref d 3)))))))
(layouts 0)
