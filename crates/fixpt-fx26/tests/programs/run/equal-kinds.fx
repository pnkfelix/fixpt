;;; `equal?` as its operands' types say it runs (`TODO.md` §326, 3): of
;;; symbols, `nil` or a symbol, and an `i32`, `eq?`; of `int`s, `=`, a
;;; bignum too; of strings, `string=?`; of `utf8`, `utf8=?`; of bytevectors,
;;; `bytevector=?`; of an `int` and a datum, itself; of an integer or a
;;; character written, `eq?`. A body each member of an `allof` finds
;;; otherwise: itself.
(define-type rd (subr (maxeff spin (read @globals)) (symbol symbol) int))
(define b (subr pure (bool) int) (lambda (x) (if x 1 0)))
(define syms rd (lambda (x y) (b (equal? x y))))
(define ints (subr (maxeff spin (read @globals)) (int int) int) (lambda (x y) (b (equal? x y))))
(define strs (subr (maxeff spin (read @globals)) (string string) int)
  (lambda (x y) (b (equal? x y))))
(define texts (subr (maxeff spin (read @globals)) (utf8 utf8) int) (lambda (x y) (b (equal? x y))))
(define bvs (subr (maxeff spin (read @globals)) (bytevector bytevector) int)
  (lambda (x y) (b (equal? x y))))
(define opt (subr (maxeff spin (read @globals)) ((oneof nil symbol) datum) int)
  (lambda (x y) (b (equal? x y))))
(define small (subr (maxeff spin (read @globals)) (i32 datum) int) (lambda (x y) (b (equal? x y))))
(define wide (subr (maxeff spin (read @globals)) (int datum) int) (lambda (x y) (b (equal? x y))))
(define lit (subr (maxeff spin (read @globals)) (datum) int)
  (lambda (x) (+ (b (equal? x 7)) (* 2 (b (equal? #\a x))))))
(define both (allof (subr pure (int int) bool) (subr pure (string string) bool))
  (lambda (x y) (equal? x y)))
(define big int (* 4611686018427387 1000000))
(define s1 string (string-append "ab" "c"))
(define v1 bytevector (make-bytevector 3 7))
(list (syms 'a 'a) (syms 'a 'b) (ints 3 3) (ints big (* 4611686018427387 1000000)) (ints big 3)
      (strs s1 "abc") (strs s1 "abd")
      (texts (string->utf8 "é") (string->utf8 (string-append "" "é")))
      (texts (string->utf8 "é") (string->utf8 "e"))
      (bvs v1 (make-bytevector 3 7)) (bvs v1 (make-bytevector 2 7))
      (opt 'a 'a) (opt nil '()) (opt 'a "a") (small 3 3) (small 3 3.0)
      (wide 3 3) (wide 3 "3") (wide big (* 4611686018427387 1000000))
      (lit 7) (lit #\a) (lit 7.0) (b (both 3 3)) (b (both "x" "y")))
