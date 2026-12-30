; Unverified
;;; One way writes and does not count it, so the contract is false: that is
;;; for a proof to say, as no run has the count.
(define cell (ref int @r) (new 0))
(define writes (ref int @ghost) (new 0))
(define put
  (subr (maxeff (write @r) (read @ghost) (write @ghost) (read (globals cell writes)))
        ((n : int)) unit
        (ensures r (= (new (get writes)) (+ (old (get writes)) 1))))
  (lambda (n)
    (if (< n 0) (set cell 0) (begin (set cell n) (ghost (set writes (+ (get writes) 1)))))))
(put 1)
