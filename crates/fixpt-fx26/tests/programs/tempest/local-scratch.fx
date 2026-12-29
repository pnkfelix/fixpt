; Accepted: a `tempest` may write what it makes and no one else sees.
(tempest (letregion r
                    (let ((c (the (ref int r) (new 0))))
                      (begin (set c 3) (assert (= (get c) 3))))))
