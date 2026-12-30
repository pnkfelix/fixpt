; Accepted: a ghost cell given and passed on, within `ghost`.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* tick!
  (subr (maxeff (read @ghost) (write @ghost)) ((c : (ref int @ghost))) unit)
  (lambda (c) (ghost (set c (+ (get c) 1)))))
(ghost (tick! moves))
