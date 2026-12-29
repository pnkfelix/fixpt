; Accepted: a constructor as a value.
(define-datatype (opt (a type +)) #:generative (none) (some a))
(define apply1 (subr pure ((subr pure (int) (opt int)) int) (opt int)) (lambda (f x) (f x)))
(define r (opt int) (apply1 some 3))
(+ 4 (tagcase r (none () 0) (some (n) n)))
