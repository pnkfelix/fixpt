;; `mmap-file` (TODO.md §337, 2): a file as frozen bytes, mapped where it is
;; large enough, read where not; a directory and a missing file, failures;
;; one the system will not map, read. The arguments: the large file (byte
;; `i` is `7i mod 251`, 200,003 of them), a small one ("héllo"), a
;; directory, a missing file, one not mapped (sysfs's, on Linux). 0 if all
;; is as said, else which check failed, a bit each.
(define* large (subr (io fs-read) (string) int)
  (lambda (p)
    (tagcase (mmap-file p)
      (data b (if (and (= (bytes-length b) 200003) (= (bytes-u8-ref b 0) 0)
                       (= (bytes-u8-ref b 200002) 187)
                       (= (bytes-u32-ref b 100000 'little) 3923958740)
                       (= (bytes-u64-ref (bytes-slice b 150001 150020) 0 'big) 5355158598683817083))
                  0
                  1))
      (full u 1)
      (failed e 1))))
(define* small (subr (io fs-read) (string) int)
  (lambda (p)
    (tagcase (mmap-file p)
      (data b (tagcase (bytes-as-utf8 b) (text u (if (= (utf8-length u) 5) 0 2)) (bad k 2)))
      (full u 2)
      (failed e 2))))
(define* fails (subr (io fs-read) (string int) int)
  (lambda (p bit) (tagcase (mmap-file p) (data b bit) (full u bit) (failed e 0))))
;; Its bytes, as `read-file` reads them.
(define* unmapped (subr (maxeff (io fs-read) (alloc @t) (read @t)) (string) int)
  (lambda (p)
    (tagcase (mmap-file p)
      (data b (tagcase (the (sumof (#:data (bytevectorof @t)) (#:failed io-error)) (read-file p))
                (data v (if (and (> (bytes-length b) 0) (= (bytes-length b) (bytevector-length v)))
                            0
                            16))
                (failed e 16)))
      (full u 16)
      (failed e 16))))
(define main (subr (maxeff spin (read @globals) (io args) (io fs-read) (alloc @t) (read @t))
                   () int)
  (lambda ()
    (let ((xs (the (listof string @t) (args))))
      (+ (large (car xs))
         (+ (small (car (cdr xs)))
            (+ (fails (car (cdr (cdr xs))) 4)
               (+ (fails (car (cdr (cdr (cdr xs)))) 8)
                  (unmapped (car (cdr (cdr (cdr (cdr xs)))))))))))))
