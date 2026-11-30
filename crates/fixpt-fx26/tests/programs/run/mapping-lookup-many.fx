;;; `TODO.md` §324: 200000 lookups, by a `tagcase` on the call, every other one found
;;; (`fixpt-cli/tests/mapping_lookup.rs` compares what each allocates).
(define m (the (mapping int int @t) (make-mapping (identity-of int))))
(mapping-set! m 1 5)
(define* loop (subr (maxeff spin (read @t)) (int int) int)
  (lambda (i acc)
    (if (= i 0) acc
        (loop (- i 1)
              (+ acc (tagcase (mapping-lookup m (modulo i 2)) (#:some v v) (#:none u 1)))))))
(loop 200000 0)
