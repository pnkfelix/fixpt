;; ! the bloblet's suffix is frozen
;; A blobref into a bloblet frozen after it was made: its write refused at
;; run time, its type not saying whether its owner is frozen (`TODO.md` §367).
(define-type o (bloblet (fields) @b))
(define b o (make-bloblet 8))
(define r (blobref o f64) (blobref-at b 0))
(define c (bloblet (fields) const) (bloblet-freeze b))
(blobref-set! r 1.5)
