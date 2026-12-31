;; ! a (subr pure () int) is expected here, and this is a (subr (read (const r)) () int)
;; Refused: reading a bloblet frozen at `r` is `(read (const r))`, so a
;; closure that reads it does not leave `letrena r` (accepted, read purely,
;; until `TODO.md` §367's second phase).
(define get (subr (alloc @heap) () (subr pure () int))
  (lambda ()
    (letrena r
      (let* ((b (the (bloblet (fields int) r) (make-bloblet 1 4242)))
             (c (bloblet-freeze b)))
        (the (subr pure () int) (lambda () (bloblet-ref c 0)))))))
((get))
