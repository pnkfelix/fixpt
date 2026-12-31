;; => 5
;; A bloblet frozen at a region that ends is at `(const r)`, the part of `r`
;; that is frozen (`TODO.md` §367): read there, masked with `r`, so `f` is
;; pure; frozen again, as it was. Called from the top: the definition
;; calling it, from its `.fasl` and from source alike, has register code,
;; `f`, which has none, not inlined into it (`TODO.md` §369).
(define f (subr pure () int)
  (lambda ()
    (letregion r
      (let* ((b (the (bloblet (fields int) r) (make-bloblet 1 5)))
             (c (the (bloblet (fields int) (const r)) (bloblet-freeze b)))
             (d (bloblet-freeze c)))
        (+ (bloblet-ref d 0) (bloblet-byte c 0))))))
(define v int (f))
v
