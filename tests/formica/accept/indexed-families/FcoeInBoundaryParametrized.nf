(lambda (A P)
  (-> ((n : ℕ) (q : (path ℕ n n)) (a : A) (x : (E A n)) (hx : (P n x)))
    (path-over
      (i)
      (P n (glue A n q a x i))
      hx
      (coe 0 1 (w) (P (at q w) (fcoe 0 w (z) (E A (at q z)) x)) hx))))
