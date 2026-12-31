(lambda (A x y p (j : dim))
  (fcoe
    0
    1
    (z)
    (Vec (A 1) (suc zero))
    (hcom
      0
      1
      (Vec (A 1) (suc zero))
      (((= j 0)
        (k)
        (fcoe
          1
          0
          (z)
          (Vec (A 1) (suc zero))
          (vcons
            zero
            (coe 0 1 (z) (A z) (at p k))
            (fcoe
              0
              1
              (z)
              (Vec (A 1) zero)
              (fcoe 1 0 (z) (Vec (A 1) zero) vnil))))))
      (fcoe
        1
        0
        (z)
        (Vec (A 1) (suc zero))
        (vcons
          zero
          (coe 0 1 (z) (A z) x)
          (fcoe 0 1 (z) (Vec (A 1) zero) (fcoe 1 0 (z) (Vec (A 1) zero) vnil)))))))
