(lambda (G (i : dim) (j : dim) (k : dim) (holds (= i 0)) (holds (= k 1)))
  (product (0 (G (= j 0))) (1 (product (0 (G (= j 0))) (1 (G (= 0 1)))))))
