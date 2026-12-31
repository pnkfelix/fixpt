;; ! cannot be changed: its bytes are frozen
;; A frozen bloblet's bytes are frozen with its fields (`TODO.md` §367).
(define b (bloblet (fields) const)
  (bloblet-freeze (the (bloblet (fields) @buf) (make-bloblet 2))))
(bloblet-set-byte! b 0 1)
