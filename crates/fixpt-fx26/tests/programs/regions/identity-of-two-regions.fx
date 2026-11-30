;;; A key's parts compared by identity at two regions (`TODO.md` §324): the
;;; witness writes both, and a mapping of it is used as any other.
(define-type two (productof (#:a (ref int @k)) (#:b (ref int @j))))
(define mk (subr (maxeff (write @k) (write @j) (alloc @t)) () (mapping two int @t))
  (lambda () (make-mapping (identity-of two))))
(let ((m (mk)) (x (the (ref int @k) (new 1))) (y (the (ref int @j) (new 2))))
  (begin (mapping-set! m (product (#:a x) (#:b y)) 3) (mapping-ref m (product (#:a x) (#:b y)) 0)))
