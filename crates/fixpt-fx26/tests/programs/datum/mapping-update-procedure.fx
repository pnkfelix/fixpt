; Rejected: `mapping-update!`'s procedure gives the value's type.
(define m (the (mapping symbol int @t) (make-mapping (identity-of symbol))))
(mapping-update! m 'a (lambda ((n int)) "one") 0)
