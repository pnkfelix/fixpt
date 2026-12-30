; Verified
;;; A procedure's contract says how often a cell was written, by a count that
;;; no build keeps and no test sees; and a `ghost`'s `assert` is proved, of
;;; what was so before. That is kept in a region of its own: `put` may write
;;; any cell of `@ghost`.
(define cell (ref int @r) (new 0))
(define writes (ref int @ghost) (new 0))
(define put
  (subr (maxeff (read @r) (write @r) (read @ghost) (write @ghost) (read (globals cell writes)))
        ((n : int)) unit
        (ensures r
                 (and (= (new (get writes)) (+ (old (get writes)) 1)) (= (new (get cell)) n))))
  (lambda (n) (begin (set cell n) (ghost (set writes (+ (get writes) 1))))))
(define twice
  (subr (maxeff (read @r) (write @r) (read @ghost) (write @ghost) (alloc @ghost/before)
                (read (globals cell writes put))) ((n : int)) unit
        (ensures r (= (new (get writes)) (+ (old (get writes)) 2))))
  (lambda (n)
    (let ((before (the (ref int @ghost/before) (new 0))))
      (begin
        (ghost (set before (get writes)))
        (put n)
        (put (+ n 1))
        (ghost (assert (= (get cell) (+ n 1))) (assert (= (get writes) (+ (get before) 2))))))))
