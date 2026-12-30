; Accepted: a value kept for a later `assert`, in a ghost cell of its own.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* bump!
  (subr (maxeff (read @r) (write @r)) () unit)
  (lambda ()
    (let ((before (the (ref int @ghost) (new 0))))
      (begin
        (ghost (set before (get real)))
        (set real (+ (get real) 2))
        (ghost (assert (= (get real) (+ (get before) 2))))))))
(begin (bump!) (get real))
