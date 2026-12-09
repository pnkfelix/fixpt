;; => (12 16 7 7)
;; `blobref-owner` and `blobref-offset`, standard procedures (`TODO.md`
;; §341, 3): called, given as values, and shadowed.
(define-type pt (bloblet (fields int) @b))
(define b pt (make-bloblet 32 7))
(define m (blobref pt i32) (blobref-at b 12))
(define u (blobref pt i32) (blobref-at b 16))
(define both (subr pure ((subr pure ((blobref pt i32)) int) (blobref pt i32) (blobref pt i32))
                      (listof int acyclic))
  (lambda (f r s) (list (f r) (f s))))
(define owner (subr pure ((blobref pt i32)) pt) (proj blobref-owner pt i32))
(append (both (proj blobref-offset pt i32) m u)
        (list (bloblet-ref (owner m) 0)
              (let ((blobref-offset (lambda ((r (blobref pt i32))) 7))) (blobref-offset m))))
