(lambda (L x y (j : dim))
  (hcom
    1
    0
    (Q ℕ)
    (((= j 0) (y*) (coe y* 1 (i) (Q (at L i)) (coe 0 y* (i) (Q (at L i)) x)))
     ((= j 1) (y*) (coe y* 1 (i) (Q (at L i)) (coe 0 y* (i) (Q (at L i)) y))))
    (gl ℕ (coe 0 1 (i) (Q (at L i)) x) (coe 0 1 (i) (Q (at L i)) y) j)))
