; Accepted: a procedure counts its calls for proofs alone.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* bump!
  (subr (maxeff (read @ghost) (write @ghost) (read @r) (write @r)) () unit)
  (lambda () (begin (set real (+ (get real) 1)) (ghost (set moves (+ (get moves) 1))))))
(begin (bump!) (get real))
