; Rejected: a datatype holding a letregion's ref, out of it, from a module.
(define m (module
  (define-datatype (b (r region)) #:generative (hold (ref int r)))))
(letregion r (with m (hold (the (ref int r) (new 1)))))
