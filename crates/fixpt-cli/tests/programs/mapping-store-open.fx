;; A mapping's store, the directory the argument names, opened: what came
;; of it written, `data` and its count, `bad` and the offset, `failed` and
;; its kind (`tests/mapping_store.rs`).
(define-datatype item (atom symbol int) (num i64))
(define main (subr (maxeff (io args) (io fs-read) (io stdout) (alloc @t) (read @t)) () int)
  (lambda ()
    (begin
      (write-out
       (tagcase (mmap-mapping-store string item (car (the (listof string @t) (args))))
         (data s (string-append "data " (int->string (mapping-count s))))
         (bad k (string-append "bad " (int->string k)))
         (full u "full")
         (failed e (tagcase (extract e kind) (not-found u "failed not-found") (else y "failed")))))
      (write-out "\n")
      0)))
