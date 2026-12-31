(lambda (A)
  (cube
    (i)
    (V
      i
      A
      A
      (product
        (0 (lambda (x) x))
        (1
          (lambda (b)
            (product
              (0 (product (0 b) (1 (cube (x) b))))
              (1
                (lambda (f)
                  (cube
                    (k)
                    (product
                      (0
                        (hcom
                          0
                          1
                          A
                          (((= k 0)
                            (m)
                            (hcom
                              1
                              0
                              A
                              (((= m 0) (n) b)
                               ((= m 1) (n) (at (extract f 1) n)))
                              b))
                           ((= k 1) (m) b))
                          b))
                      (1
                        (cube
                          (l)
                          (hcom
                            0
                            1
                            A
                            (((= k 0)
                              (m)
                              (hcom
                                1
                                l
                                A
                                (((= m 0) (n) b)
                                 ((= m 1) (n) (at (extract f 1) n)))
                                b))
                             ((= k 1) (m) b)
                             ((= l 1) (m) b))
                            b))))))))))))))
