; Accepted: a test's cell in a datatype, taken apart in a `tempest`.
(define-datatype (box (r region)) (mk (ref int r)))
(define b (box @tempest) (mk (new 0)))
(tempest (tagcase b (mk (c) (set c 3))))
