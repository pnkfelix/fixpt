;; `mmap-file`'s `full` (2026-12-04, decided with the user): the argument
;; a file of 2 GiB, sparse, mapped again and again, each kept, until the
;; area mapped files share has no room even after the collection
;; `mmap-file` runs first; then, none kept, mapped again, which that
;; collection makes room for. 0 if all is as said, else which check failed,
;; a bit each.
(define* fill (subr (maxeff spin (io fs-read) (alloc @t) (read @t)) (string (listof bytes @t)) int)
  (lambda (p held)
    (tagcase (mmap-file p)
      (data b (fill p (cons b held)))
      (full u (list-length held))
      (failed e -1))))
(define main (subr (maxeff spin (read @globals) (io args) (io fs-read) (alloc @t) (read @t))
                   () int)
  (lambda ()
    (let* ((p (car (the (listof string @t) (args)))) (k (fill p nil)))
      (+ (if (and (>= k 2) (<= k 8)) 0 1)
         (tagcase (mmap-file p)
           (data b (if (= (bytes-length b) 2147483648) 0 2))
           (full u 4)
           (failed e 8))))))
