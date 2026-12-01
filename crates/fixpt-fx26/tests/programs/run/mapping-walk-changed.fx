;;; A walk fails once its mapping gains a key (`TODO.md` §324): each
;;; machine says so, and stops.
(define ms (load-module "fx26:mappings.fx"))
(define mapping-fold (with ms mapping-fold))
(define m (the (mapping int int @t) (make-mapping (identity-of int))))
(begin (mapping-set! m 1 10) (mapping-set! m 2 20) 'filled)
(mapping-fold m (lambda ((k int) (v int) (n int)) (begin (mapping-set! m (+ k 100) v) (+ n 1))) 0)
'unreached
