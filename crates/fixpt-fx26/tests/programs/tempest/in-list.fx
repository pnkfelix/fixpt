; Rejected: nor name a list of them.
(define cs (listof (ref int @tempest) acyclic) (cons (new 1) nil))
(null? cs)
