;; One of several programs at once on the store the first argument names
;; (`tests/mapping_store.rs`), as the second says: `merge`, merges until
;; the store has 100 keys, then one more; `read`, openings until then; each
;; opening's walk as many keys as its count; `check`, the store's keys each
;; writer's, its count and its walk's 100; else 25 layers added, each of
;; one key, that argument and a number. 0 if each was as said, else 1.
(define ms (load-module "fx26:mappings.fx"))
(define mapping-fold (with ms mapping-fold))
(define-datatype item (atom symbol int) (num i64))
(define-type mapped (mapping string item const))
(define rounds int 25)
(define* walked (subr (maxeff (read @globals) spin) (mapped) int)
  (lambda (s) (mapping-fold s (lambda ((k string) (v item) (n int)) (+ n 1)) 0)))
;; Whether `s` has each of writer `w`'s keys from `i` on, each's value its
;; number.
(define* has-all? (subr (maxeff (read @globals) spin) (mapped string int) bool)
  (lambda (s w i)
    (or (> i rounds)
        (and (eqv? (mapping-ref s (string-append w (int->string i)) (atom 'none 0))
                   (num (int->i64 i)))
             (has-all? s w (+ i 1))))))
(define* checked (subr (maxeff (io fs-read) (read @globals) spin) (string) int)
  (lambda (d)
    (tagcase (mmap-mapping-store string item d)
      (data s (if (and (= (mapping-count s) 100) (= (walked s) 100) (has-all? s "a" 1)
                       (has-all? s "b" 1) (has-all? s "c" 1) (has-all? s "d" 1))
                  0
                  1))
      (else y 1))))
(define* merged (subr (maxeff (io fs-read) (io fs-write)) (string) int)
  (lambda (d) (tagcase (mapping-store-merge! string item d) (done u 0) (else y 1))))
;; A merger's or a reader's openings, the `i`th on, at most 100000.
(define* until-full (subr (maxeff (io fs-read) (io fs-write) (read @globals) spin)
                          (string string int) int)
  (lambda (d who i)
    (if (> i 100000)
        1
        (tagcase (mmap-mapping-store string item d)
          (data s
            (cond ((not (= (walked s) (mapping-count s))) 1)
                  ((= (mapping-count s) 100) (if (string=? who "merge") (merged d) 0))
                  ((string=? who "read") (until-full d who (+ i 1)))
                  ((= (merged d) 0) (until-full d who (+ i 1)))
                  (else 1)))
          (else y 1)))))
(define* steps (subr (maxeff (io fs-read) (io fs-write) (alloc @t) (read @t) (write @t)
                             (read @globals) spin)
                     (string string int) int)
  (lambda (d who i)
    (if (> i rounds)
        0
        (let ((m (the (mapping string item @t) (make-mapping (identity-of string)))))
          (begin
            (mapping-set! m (string-append who (int->string i)) (num (int->i64 i)))
            (tagcase (mapping-store-add! string item d m nil)
              (done u (steps d who (+ i 1)))
              (else y 1)))))))
(define main (subr (maxeff spin (read @globals) (io args) (io fs-read) (io fs-write) (alloc @t)
                           (read @t) (write @t))
                   () int)
  (lambda ()
    (let* ((as (the (listof string @t) (args))) (d (car as)) (who (car (cdr as))))
      (cond ((string=? who "check") (checked d))
            ((or (string=? who "merge") (string=? who "read")) (until-full d who 1))
            (else (steps d who 1))))))
