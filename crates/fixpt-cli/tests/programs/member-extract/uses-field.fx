;; A program that imports the member and calls it: inlined, its `extract`
;; resolved as the member was kept, so `main` has register code.
(define m (load-module "field.fx"))
(import m cnt (type box))
(define c (the box (product (#:count 5))))
(define main (subr (maxeff spin (read @globals)) () int) (lambda () (- (cnt c) 5)))
