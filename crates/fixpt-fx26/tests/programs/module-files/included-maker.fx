;; A module file whose value makes a ref (`included-item.fx` includes it).
(define mk (subr (alloc @heap) () (ref int @heap)) (lambda () (new 7)))
