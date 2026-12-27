;;; A program's names spelled as the front end's were (`TODO.md` §366),
;;; each the program's own (`dialects.rs`).
(define %template:x int 7)
(define z int (+ %template:x 1))
(define-generative t int #:seal %none #:unseal un)
(define v int (un (%none 4)))
(define h (lambda ((m (moduleof (abs #:t %none type) (val #:zero %none)))) 0))
(define-type %pt (pairof int int @heap))
(define p %pt (cons 1 2))
