;;; `mapping-update!` (`TODO.md` §324): a key's value, or the default, given
;;; to the procedure, and what it gives written as the key's, the key hashed
;;; once. Counting words; a procedure that deletes its own key, and one that
;;; empties the mapping, before the value is written (it is still the key's,
;;; a new entry); one that sets another key; and the form's operands made
;;; once each, in order.
(define counts (the (mapping symbol int @t) (make-mapping (identity-of symbol))))
(define add! (subr (maxeff spin (read @t) (write @t) (alloc @t) (read @globals)) (symbol) unit)
  (lambda (w) (mapping-update! counts w (lambda ((n int)) (+ n 1)) 0)))
(begin (add! 'a) (add! 'b) (add! 'a) (add! 'a))
(list (mapping-ref counts 'a 0) (mapping-ref counts 'b 0) (mapping-count counts))
(begin (mapping-update! counts 'a (lambda ((n int)) (begin (mapping-delete! counts 'a) (* n 10))) 0)
       (list (mapping-ref counts 'a 0) (mapping-count counts)))
(begin (mapping-update! counts 'b (lambda ((n int)) (begin (mapping-clear! counts) (+ n 100))) 0)
       (list (mapping-ref counts 'b 0) (mapping-ref counts 'a -1) (mapping-count counts)))
(begin (mapping-update! counts 'b (lambda ((n int)) (begin (mapping-set! counts 'c 7) (+ n 1))) 0)
       (list (mapping-ref counts 'b 0) (mapping-ref counts 'c 0) (mapping-count counts)))
(define order (the (ref (listof int @t) @t) (new nil)))
(define note (subr (maxeff spin (read @t) (write @t) (alloc @t) (read @globals)) (int) int)
  (lambda (i) (begin (set order (cons i (get order))) i)))
(begin
  (mapping-update! (begin (note 1) counts) (begin (note 2) 'd)
                   (begin (note 3) (lambda ((n int)) (+ n (note 5)))) (begin (note 4) 40))
  (cons (mapping-ref counts 'd 0) (get order)))
