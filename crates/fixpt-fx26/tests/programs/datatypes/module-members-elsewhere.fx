; Accepted: a module's datatype whose members name another module's types.
(define base (module
  (define-datatype k #:generative (kk int))
  (define un (subr pure (k) int) (lambda (x) (tagcase x (kk (n) n))))))
(define m (module
  (define inner (module
    (define-datatype j #:generative (jj int))
    (define uj (subr pure (j) int) (lambda (x) (tagcase x (jj (n) n))))))
  (define-datatype t #:generative (a (select base k)) (b (select inner j)))
  (define get (subr (read (globals base)) (t) int)
    (lambda (x) (tagcase x (a (y) ((with base un) y)) (b (z) ((with inner uj) z)))))
  (define r int (get (b ((with inner jj) 5))))))
(with m r)
