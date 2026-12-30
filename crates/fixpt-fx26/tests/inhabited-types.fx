;;; What `types_with_a_value` (`inhabited.rs`) asks of.
(define-datatype u #:generative (mk u))
(define-datatypes #:generative (a (mk-a b)) (b (mk-b a)))
(define-datatype t #:generative (leaf) (node t t))
(define-datatype (box (a type)) #:generative (boxed a))
(define-datatype pos #:generative #:witness (pos-of 1)
  (pos-of (n : int) #:invariant (< 0 n)))
(define-datatype odd #:generative (odd-of (n : int) #:invariant (< n n)) (odder odd))
(define-datatype rest #:generative #:witness (more (the rest (error "")))
  (none-of (n : int) #:invariant (< n n)) (more rest))
;; Two witnesses, each of the other's type, are no value of either.
(define-datatypes #:generative
  (ping #:witness (ping-of (the pong (error ""))) (ping-of (x : pong) #:invariant (< 0 0)))
  (pong #:witness (pong-of (the ping (error ""))) (pong-of (x : ping) #:invariant (< 0 0))))
