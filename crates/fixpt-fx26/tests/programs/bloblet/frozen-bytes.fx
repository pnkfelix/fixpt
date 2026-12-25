;; => 7
;; A frozen bloblet is frozen whole (`TODO.md` §367): its bytes are read
;; purely, as its fields are, so a pure procedure may read them.
(define b (bloblet (fields int) @buf) (make-bloblet 2 4))
(bloblet-set-byte! b 1 3)
(define c (bloblet (fields int) const) (bloblet-freeze b))
(define total (subr pure ((bloblet (fields int) const)) int)
  (lambda (x) (+ (bloblet-ref x 0) (bloblet-byte x 1))))
(total c)
