;; A module file whose one member reads a field (Heist's
;; `fixpt-inlined-member-extract.md`).
(define-type box (productof (#:count int)))
(define* cnt (subr pure (box) int) (lambda (t) (extract t #:count)))
