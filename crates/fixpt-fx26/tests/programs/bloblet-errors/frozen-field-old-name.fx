;; ! the bloblet's fields are frozen
;; A frozen bloblet's field written through a name from before the freeze:
;; refused at run time, by the header's bit.
(define b (the (bloblet (fields int) @heap) (make-bloblet 0 1)))
(define c (bloblet-freeze b))
(bloblet-set! b 0 2)
(bloblet-ref c 0)
