;; ! the bloblet's suffix is frozen
;; A frozen bloblet's bytes written through a name from before the freeze:
;; refused at run time, by the header's bit (`TODO.md` §367).
(define b (bloblet (fields) @buf) (make-bloblet 2))
(define c (bloblet (fields) const) (bloblet-freeze b))
(bloblet-set-byte! b 0 1)
