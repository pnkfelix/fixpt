; Rejected: a read `letregion` would mask is still of a ghost cell.
(define moves (ref int @ghost) (new 0))
(define seen (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define peek
  (subr (maxeff (alloc @ghost)) ((n : int)) int)
  (lambda (n) (let ((h (the (ref int @ghost) (new n)))) (get h))))
