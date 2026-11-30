;;; `mapping-lookup` (`TODO.md` §324): a key's value, or none, a sum; a
;;; `tagcase` on the call reads the mapping's entry in its place, its arms
;;; as they are. Found and not; an `else` that binds the sum; an arm that
;;; takes a product apart (the sum made); the sum kept as a value; and
;;; `mapping-clear!`. Each value below is a list of what they give.
(define-type pt (tupleof int int))
(define m (the (mapping symbol int @t) (make-mapping (identity-of symbol))))
(define ps (the (mapping int pt @t) (make-mapping (identity-of int))))
(begin (mapping-set! m 'a 1) (mapping-set! m 'b 2) (mapping-set! ps 7 (the pt (tuple 3 4))))
(define look (subr (maxeff spin (read @t) (read @globals)) (symbol) int)
  (lambda (k) (tagcase (mapping-lookup m k) (#:some v (* v 10)) (#:none u -1))))
(define tag-of (subr (maxeff spin (read @t) (read @globals)) (symbol) symbol)
  (lambda (k)
    (tagcase (mapping-lookup m k)
      (#:none u 'missing)
      (else s (tagcase s (#:some v 'found))))))
(define xy (subr (maxeff spin (read @t) (read @globals)) (int) int)
  (lambda (k) (tagcase (mapping-lookup ps k) (#:some (x y) (+ x y)) (#:none u 0))))
(define kept
  (subr (maxeff spin (read @t) (read @globals)) (symbol) (sumof (#:some int) (#:none unit)))
  (lambda (k) (mapping-lookup m k)))
(list (look 'a) (look 'b) (look 'c) (xy 7) (xy 8)
      (tagcase (kept 'b) (#:some v v) (#:none u 0)) (tagcase (kept 'q) (#:some v v) (#:none u 0)))
(list (tag-of 'a) (tag-of 'z))
(begin (mapping-clear! m) (list (mapping-count m) (look 'a) (if (mapping-has? m 'b) 1 0)))
(begin (mapping-set! m 'c 5) (list (mapping-count m) (look 'c)))
