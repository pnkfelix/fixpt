; Accepted: `else` gives the datatype back, in a module.
(define m (module
  (define-datatype (o (a type)) #:generative (some a) (none))
  (define or-else (poly ((a type)) (subr pure ((o a) (o a)) (o a)))
    (lambda (x y) (tagcase x (none () y) (else z z))))
  (define get-or (poly ((a type)) (subr pure ((o a) a) a))
    (lambda (x d) (tagcase x (some (v) v) (none () d))))))
(with m (+ (get-or (or-else (none) (some 5)) 1) 2))
