;; => 12
;; A mapping by identity: two keys, one set twice and the other deleted;
;; what each gives, how many entries are left, and whether the deleted one
;; is there (`evaluator_standard.rs`, the evaluator's tables).
(let ((t ((proj (proj make-mapping @t) (ref int @k) int) (identity-of (ref int @k)))))
  (let ((a (the (ref int @k) (new 1))) (b (the (ref int @k) (new 2))))
    (begin (mapping-set! t a 10) (mapping-set! t b 20) (mapping-set! t a 11) (mapping-delete! t b)
           (+ (+ (mapping-ref t a 0) (mapping-ref t b 0))
              (+ (mapping-count t) (if (mapping-has? t b) 100 0))))))
