;;; `fixpt disassemble`'s test (`tests/disassemble.rs`): a loop, and a
;;; `main` that says it ran, which disassembling must not call.
(define count (subr (maxeff spin (read (globals count))) (int int) int)
  (lambda (n k) (if (= n 0) k (count (- n 1) (+ k 1)))))
(define* main (subr (io stdout) () unit)
  (lambda () (tagcase (write-out "main ran") (#:done u #u) (#:failed e #u))))
