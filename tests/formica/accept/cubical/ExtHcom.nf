(lambda (A u (k : dim) t (i : dim))
  (hcom 0 1 A (((= i 0) (x) u) ((= k 1) (z) (at (t z) i))) (at (t 0) i)))
