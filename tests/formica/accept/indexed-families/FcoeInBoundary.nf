(->
  ((P : (-> ((n : ℕ) (_ : (E n))) (Type 0)))
   (n : ℕ)
   (q : (path ℕ n n))
   (x : (E n))
   (hx : (P n x)))
  (path-over
    (i)
    (P n (glue n q x i))
    hx
    (coe 0 1 (w) (P (at q w) (fcoe 0 w (z) (E (at q z)) x)) hx)))
