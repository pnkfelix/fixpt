;;; Walks of a mapping's entries (`TODO.md` §324), `fx26:mappings.fx`'s:
;;; the same order on every machine, a new key's last, a delete moving the
;;; last entry to its place; an ordered mapping's in the order its keys
;;; were added, through deletes that leave holes and the holes dropped.
(define ms (load-module "fx26:mappings.fx"))
(define mapping-fold (with ms mapping-fold))
(define mapping-for-each (with ms mapping-for-each))
(define mapping-keys (with ms mapping-keys))
(define mapping-values (with ms mapping-values))
(define mapping->list (with ms mapping->list))
(define* fill!
  (poly ((r region)) (subr (maxeff (write r) (alloc r) spin) ((mapping int int r) int int) unit))
  (plambda ((r region))
    (lambda (m i n) (if (< i n) (begin (mapping-set! m i (* 10 i)) (fill! m (+ i 1) n)) #u))))
(define* drop!
  (poly ((r region))
    (subr (maxeff (write r) (alloc r) spin) ((mapping int int r) int int int) unit))
  (plambda ((r region))
    (lambda (m i n step)
      (if (< i n) (begin (mapping-delete! m i) (drop! m (+ i step) n step)) #u))))
;; A mapping: 0 to 11, then 1, 4, 7, 10 deleted, each the last moved in.
(define m (the (mapping int int @t) (make-mapping (identity-of int))))
(begin (fill! m 0 12) (drop! m 1 12 3))
(the (listof int @h) (mapping-keys m))
(the (listof int @h) (mapping-values m))
(the (listof (pairof int int @h) @h) (mapping->list m))
(mapping-fold m (lambda ((k int) (v int) (n int)) (+ n v)) 0)
;; An ordered one: 0 to 29, then every one but each third deleted (so its
;; holes are dropped on the way), 2 added again.
(define o (the (ordered-mapping int int @t) (make-ordered-mapping (identity-of int))))
(define om (ordered-mapping->mapping o))
(begin (fill! om 0 30) (drop! om 1 30 3) (drop! om 2 30 3) (mapping-set! om 2 -2))
(the (listof int @h) (mapping-keys om))
(the (listof int @h) (mapping-values om))
;; Emptied, and walked empty; then one key.
(begin (mapping-clear! om) (mapping-set! om 5 50))
(the (listof (pairof int int @h) @h) (mapping->list om))
(mapping-clear! m)
(the (listof int @h) (mapping-keys m))
;; A procedure that writes a key's value as it walks, which is no change;
;; `mapping-for-each`.
(begin (fill! m 0 4)
       (mapping-fold m
                     (lambda ((k int) (v int) (n int)) (begin (mapping-set! m k (+ v 1)) (+ n 1)))
                     0))
(define total (the (ref int @t) (new 0)))
(begin (mapping-for-each m (lambda ((k int) (v int)) (set total (+ (get total) v)))) (get total))
;; A walk by hand.
(letregion g
  (let ((w (the (mapping-walk int int @t g) (mapping-walk m))))
    (if (mapping-walk-next! w)
        (list (mapping-walk-key w) (mapping-walk-value w))
        nil)))
