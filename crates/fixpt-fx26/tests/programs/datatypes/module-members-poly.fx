; Accepted: as `module-members-elsewhere.fx`, the datatype of a parameter.
(define m (module
  (define inner (module
    (define-datatype j #:generative (jj int))
    (define uj (subr pure (j) int) (lambda (x) (tagcase x (jj (n) n))))))
  (define-datatype (t (a type)) #:generative (left a) (right (select inner j)))
  (define get (subr pure ((t int)) int)
    (lambda (x) (tagcase x (left (y) y) (right (z) ((with inner uj) z)))))
  (define r int (get (right ((with inner jj) 5))))))
(with m r)
