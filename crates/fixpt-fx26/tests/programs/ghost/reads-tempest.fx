; Accepted: `ghost` code may read what a test keeps.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* note!
  (subr (maxeff (read @tempest) (read @ghost) (write @ghost)) () unit)
  (lambda () (ghost (set moves (+ (get moves) (get seen))))))
(note!)
