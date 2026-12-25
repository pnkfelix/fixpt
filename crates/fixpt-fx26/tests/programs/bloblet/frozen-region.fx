;; => 5
;; A bloblet frozen at a region that ends is at `(const r)`, the part of `r`
;; that is frozen (`TODO.md` §367): read there, masked with `r`, so `v` is
;; pure; frozen again, as it was. (At the top, not in a procedure called
;; from it: `TODO.md` §369.)
(define v int
  (letregion r
    (let* ((b (the (bloblet (fields int) r) (make-bloblet 1 5)))
           (c (the (bloblet (fields int) (const r)) (bloblet-freeze b)))
           (d (bloblet-freeze c)))
      (+ (bloblet-ref d 0) (bloblet-byte c 0)))))
v
