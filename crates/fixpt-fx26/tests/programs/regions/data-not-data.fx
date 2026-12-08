; Rejected: `placing-in` builds sums and products in its place, not pairs:
; `cons` builds one in the heap, which it would have to copy.
(letrena r (begin (placing-in r (cons 1 nil)) 0))
