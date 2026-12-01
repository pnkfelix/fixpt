;;; A module's members re-exported through a name for it (`TODO.md` §326,
;;; stage 2): `(define m lib)` keeps `lib`'s members, and a re-export of
;;; `m`'s is inlined where called, behind its guard (`register_code.rs`).
(define lib (module (define neg (subr pure (int) int) (lambda (l) (bitwise-xor l 1)))
                    (define var (subr pure (int) int) (lambda (l) (arithmetic-shift l -1)))))
(define m lib)
(import m neg var)
(define run (subr (maxeff spin (read @globals)) (int int) int)
  (lambda (i l) (if (= i 0) l (run (- i 1) (var (neg l))))))
(run 3 8)
