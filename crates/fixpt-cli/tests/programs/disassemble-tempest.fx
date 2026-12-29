; A `tempest` a build has nothing of (`disassemble.rs`).
(define hist (ref int @tempest) (new 0))
(define real (ref int @r) (new 0))
(define* bump!
  (subr (maxeff (read @r) (write @r) (read @tempest) (write @tempest)) (int) unit)
  (lambda (n)
    (begin
      (set real (+ (get real) n))
      (tempest (set hist (+ (get hist) n)) (assert (= (get hist) (get real)))))))
