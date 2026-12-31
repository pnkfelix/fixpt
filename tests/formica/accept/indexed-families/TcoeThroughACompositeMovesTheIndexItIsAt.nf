(lambda (P e v w q (j : dim))
  (hcom
    0
    1
    (Fam (P 1) (coe 0 1 (z) (P z) e))
    (((= j 0) (k) (tcoe 0 1 (z) (Fam (P z)) (e) (at q k))))
    (tcoe 0 1 (z) (Fam (P z)) (e) v)))
