; Rejected: a `tempest` may not wait.
(define ic (icell int @i) (make-icell))
(tempest (icell-get ic))
