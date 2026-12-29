; Accepted: structural datatypes that name each other, `define-type`s, any
; sum of the same shape one of them.
(define-datatypes #:structural
  (tree (leaf int) (node forest))
  (forest (fnil) (fcons tree forest)))
(define-datatypes (one (a int)) (two (b one)))
(define-datatype three #:structural (c two))
(define t tree (sum leaf (product (1 3))))
(tagcase t (leaf (n) n) (node (f) 0))
