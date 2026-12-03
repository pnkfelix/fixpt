;;; `eqv?` as its witness's description says it runs (`TODO.md` §326, 3,
;;; as `equal?` by its operands' types): of symbols, of `nil` or a symbol,
;;; and of refs (by identity), `eq?`; of `int`s, `=`, a bignum too; of
;;; strings, `string=?`; of `utf8`, `utf8=?`; of bytevectors,
;;; `bytevector=?`. Of floats (by their bits) and of frozen lists, itself; a
;;; body each member of an `allof` finds otherwise (`int` by `=`, `symbol` by
;;; `eq?`, one witness), itself.
(define-type rd (subr (maxeff spin (read @globals)) (symbol symbol) int))
(define b (subr pure (bool) int) (lambda (x) (if x 1 0)))
(define syms rd (lambda (x y) (b (eqv? x y))))
(define ints (subr (maxeff spin (read @globals)) (int int) int) (lambda (x y) (b (eqv? x y))))
(define strs (subr (maxeff spin (read @globals)) (string string) int)
  (lambda (x y) (b (eqv? x y))))
(define texts (subr (maxeff spin (read @globals)) (utf8 utf8) int) (lambda (x y) (b (eqv? x y))))
(define bvs (subr (maxeff spin (read @globals)) (bytevector bytevector) int)
  (lambda (x y) (b (eqv? x y))))
(define opt (subr (maxeff spin (read @globals)) ((oneof nil symbol) (oneof nil symbol)) int)
  (lambda (x y) (b (eqv? x y))))
(define refs (subr (maxeff spin (read @globals)) ((ref int @k) (ref int @k)) int)
  (lambda (x y) (b (eqv? x y))))
(define flos (subr (maxeff spin (read @globals)) (f64 f64) int) (lambda (x y) (b (eqv? x y))))
(define lists (subr (maxeff spin (read @globals)) ((listof int acyclic) (listof int acyclic)) int)
  (lambda (x y) (b (eqv? x y))))
(define both (allof (subr pure (int int) bool) (subr pure (symbol symbol) bool))
  (lambda (x y) (eqv? x y)))
(define big int (* 4611686018427387 1000000))
(define s1 string (string-append "ab" "c"))
(define v1 bytevector (make-bytevector 3 7))
(define r1 (the (ref int @k) (new 1)))
(list (syms 'a 'a) (syms 'a 'b) (ints 3 3) (ints big (* 4611686018427387 1000000)) (ints big 3)
      (strs s1 "abc") (strs s1 "abd")
      (texts (string->utf8 "é") (string->utf8 (string-append "" "é")))
      (texts (string->utf8 "é") (string->utf8 "e"))
      (bvs v1 (make-bytevector 3 7)) (bvs v1 (make-bytevector 2 7))
      (opt 'a 'a) (opt nil '()) (opt 'a nil) (refs r1 r1) (refs r1 (new 1))
      (flos 0.0 (f64-neg 0.0)) (flos 2.5 (f64/ 5.0 2.0)) (lists (list 1 2) (cons 1 (list 2)))
      (lists (list 1 2) (list 1)) (b (both 3 3)) (b (both 'x 'y)))
