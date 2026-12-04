;; A file mapped by `mmap-file` (TODO.md §337, 2), cut short by another
;; program while it is mapped: the read past its new end ends the run,
;; said, with 70. It says when it has mapped the file, then waits half a
;; second for the cut.
(define main (subr (maxeff spin (io args) (io fs-read) (io stdout) (io clock) (alloc @t)) () int)
  (lambda ()
    (tagcase (mmap-file (car (the (listof string @t) (args))))
      (data b (begin (write-out "mapped\n")
                     (sleep-until (i64+ (clock) (int->i64 500000000)))
                     (bytes-u8-ref b 200002)))
      (full u 1)
      (failed e 1))))
