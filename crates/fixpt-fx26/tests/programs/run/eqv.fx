;;; `eqv-by?` and `eqv?` (`TODO.md` §322): two values one key as a table by
;;; `(identity-of T)` has them, `eqv-by?`'s first operand that witness, and
;;; `eqv?`'s `T` the type of its operands. Each value below is a list of
;;; what pairs of values compare.
;; Atoms by value: a bignum made twice, floats by their bits (so `0.0` and
;; `-0.0` are two, and a NaN is itself), a symbol made from its name, a
;; string and a `utf8` by their contents.
(define big (* 1125899906842624 1125899906842624))
(define nan (f64/ 0.0 0.0))
(list (eqv-by? (identity-of int) big (* 1125899906842624 1125899906842624))
      (eqv-by? (identity-of int) 1 2) (eqv-by? (identity-of f64) 2.5 (f64/ 5.0 2.0))
      (eqv-by? (identity-of f64) 0.0 (f64-neg 0.0)) (eqv-by? (identity-of f64) nan (f64/ 0.0 0.0))
      (eqv-by? (identity-of symbol) 'a (string->symbol "a"))
      (eqv-by? (identity-of string) "ab" (string-append "a" "b"))
      (eqv-by? (identity-of utf8) #utf8"é" (string->utf8 "é")))
;; Frozen data by structure: products, a datatype's sums, frozen lists.
(define-type pt (productof (#:x int) (#:name string)))
(define-datatype tree (leaf int) (node tree tree))
(list (eqv-by? (identity-of pt) (product (#:x 1) (#:name "p"))
            (product (#:x 1) (#:name (string-append "" "p"))))
      (eqv-by? (identity-of pt) (product (#:x 1) (#:name "p")) (product (#:x 2) (#:name "p")))
      (eqv-by? (identity-of tree) (node (leaf 1) (leaf 2)) (node (leaf 1) (leaf 2)))
      (eqv-by? (identity-of tree) (node (leaf 1) (leaf 2)) (leaf 1))
      (eqv-by? (identity-of (listof int acyclic)) (list 1 2 3) (cons 1 (list 2 3)))
      (eqv-by? (identity-of (listof int acyclic)) (list 1 2) (list 1 2 3)))
;; Mutable objects by identity: two refs of one value are two; a ref is
;; itself, within a product compared by structure too.
(define-type slot (productof (#:name symbol) (#:cell (ref int @k))))
(define a (the (ref int @k) (new 1)))
(define b (the (ref int @k) (new 1)))
(list (eqv-by? (identity-of (ref int @k)) a b) (eqv-by? (identity-of (ref int @k)) a a)
      (eqv-by? (identity-of slot) (product (#:name 'x) (#:cell a))
               (product (#:name 'x) (#:cell a)))
      (eqv-by? (identity-of slot) (product (#:name 'x) (#:cell a))
               (product (#:name 'x) (#:cell b))))
;; As a table compares its keys: what `eqv?` calls one is one entry.
(define floats (the (eqtable f64 int @k @t) (make-eqtable (identity-of f64))))
(begin (eqtable-set! floats nan 1) (eqtable-set! floats (f64/ 0.0 0.0) 2)
       (eqtable-set! floats (f64-neg 0.0) 3))
(list (eqtable-count floats) (eqtable-ref floats nan 0))
;; `eqv?`, the witness its operands' type: in a procedure of `int`s, of
;; strings, of a product with a ref; frozen lists; a ref and another.
(define same-int? (subr pure (int int) bool) (lambda (x y) (eqv? x y)))
(define same-slot? (subr pure (slot slot) bool) (lambda (x y) (eqv? x y)))
(list (same-int? big (* 1125899906842624 1125899906842624)) (same-int? 1 2)
      (eqv? "ab" (string-append "a" "b")) (eqv? 0.0 (f64-neg 0.0)) (eqv? nan nan)
      (eqv? (list 1 2) (cons 1 (list 2))) (eqv? (node (leaf 1) (leaf 2)) (leaf 1))
      (same-slot? (product (#:name 'x) (#:cell a)) (product (#:name 'x) (#:cell a)))
      (same-slot? (product (#:name 'x) (#:cell a)) (product (#:name 'x) (#:cell b)))
      (eqv? a b))
