;;; A generative type's conversion defined again, as an ordinary procedure:
;;; a new global, and what used the conversion is checked and compiled
;;; again, as it was compiled as the identity. 7, not 1.
(define-generative g int #:seal up #:unseal down)
(define use (subr (read (globals down)) (g) int) (lambda (x) (down x)))
(define down (subr pure (g) int) (lambda (x) 7))
(use (up 1))
