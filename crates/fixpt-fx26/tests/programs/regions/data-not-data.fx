; Rejected: `placing-in` builds in its place the sums, products and pairs
; `cons` makes there; `list` builds its pairs in the heap, which it would
; have to copy.
(letrena r (begin (placing-in r (list 1 2)) 0))
