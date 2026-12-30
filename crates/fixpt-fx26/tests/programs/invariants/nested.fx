; Accepted: a type made of one with an invariant.
(define-generative t int #:seal up #:unseal down #:invariant (x (<= 0 x)) #:witness 3)
(define-generative u t #:seal up-u #:unseal down-u)
(define f
  (subr (read (globals down down-u)) ((v : u)) int (ensures r (<= 0 r)))
  (lambda (v) (down (down-u v))))
(define g (subr (read (globals down)) ((v : t)) int (ensures r (<= 0 r))) (lambda (v) (down v)))
