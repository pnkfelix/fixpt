;; A mapping's store's transactions (the user's, 2026-12-07: optimistic),
;; in the directory the argument names: a snapshot's commit done, then a
;; conflict once the store moved, as a commit of nothing is; one against a
;; fresh snapshot done; a mapping that is no store's, `unstored`; a merge
;; made from the old snapshot, published as a file's bytes, the layer
;; committed since kept above it; the same bytes published against the old
;; version, a conflict, and as a merge again, nothing done; bytes that are
;; no mapping's file, `bad 0`, and one's of another shape, `bad 4`; and the
;; bytes published against the version the store is at, a layer added. 0
;; if each is as said, else a bit for each that is not.
(define-datatype item (atom symbol int) (num i64))
(define-type table (mapping string item @t))
(define-type mapped (mapping string item const))
(define-type store (sumof (#:data mapped) (#:bad int) (#:full unit) (#:failed io-error)))
(define key (->* (int) string) (lambda (n) (string-append "k" (int->string n))))
(define* fill! (subr (maxeff (read @t) (write @t) (alloc @t) spin) (table int int) unit)
  (lambda (m from to)
    (if (> from to)
        #u
        (begin (mapping-set! m (key from) (atom 'first from)) (fill! m (+ from 1) to)))))
(define* opened (subr (io fs-read) (string) store)
  (lambda (d) (mmap-mapping-store string item d)))
;; 0 if snapshot `s`'s commit of `m` comes to `want`, else `bit`.
(define* committed (subr (maxeff (io fs-read) (io fs-write) (read @t))
                         (mapped table symbol int) int)
  (lambda (s m want bit)
    (let ((got (tagcase (mapping-store-commit! string item s m nil)
                 (done u 'done) (conflict u 'conflict) (else y 'other))))
      (if (eq? got want) 0 bit))))
;; What publishing bytes `b` came to: 0 done, 1 a conflict, 2 + k bad at k.
(define* published (subr (maxeff (io fs-read) (io fs-write) (read @t))
                         (string (bytevectorof @t) int bool) int)
  (lambda (d b v merging)
    (tagcase (%mapping-store-publish! d b v merging)
      (done u 0) (conflict u 1) (bad k (+ 2 k)) (failed e -1))))
;; File `path`'s bytes; none if it cannot be read.
(define* bytes-of (subr (maxeff (io fs-read) (alloc @t)) (string) (bytevectorof @t))
  (lambda (path)
    (tagcase (the (sumof (#:data (bytevectorof @t)) (#:failed io-error)) (read-file path))
      (data b b) (failed e (make-bytevector 0 (int->u8 0))))))
;; How many names directory `d` has.
(define* names (subr (maxeff (io fs-read) (alloc @t) (read @t)) (string) int)
  (lambda (d)
    (tagcase (the (sumof (#:names (listof string @t)) (#:failed io-error)) (list-dir d))
      (names ns (list-length ns)) (failed e -1))))
;; 0 if the store in `d` has 10 keys, `k1`'s value `v1`, `k2`'s the first;
;; else `bit`.
(define* holds (subr (maxeff (io fs-read) (read @globals) spin) (string item int) int)
  (lambda (d v1 bit)
    (tagcase (opened d)
      (data s (if (and (= (mapping-count s) 10) (eqv? (mapping-ref s "k1" (atom 'none 0)) v1)
                       (eqv? (mapping-ref s "k2" (atom 'none 0)) (atom 'first 2)))
                  0
                  bit))
      (else y bit))))
(define main (subr (maxeff spin (read @globals) (io args) (io fs-read) (io fs-write) (alloc @t)
                           (read @t) (write @t))
                   () int)
  (lambda ()
    (let* ((d (string-append (car (the (listof string @t) (args))) "/store"))
           (made (make-directory d))
           (m1 (the table (make-mapping (identity-of string))))
           (m2 (the table (make-mapping (identity-of string))))
           (none (the table (make-mapping (identity-of string))))
           (other (the (mapping string int @t) (make-mapping (identity-of string))))
           (seven (num (int->i64 7))))
      (begin
        (fill! m1 1 10)
        (mapping-set! m2 "k1" seven)
        (mapping-set! other "k1" 1)
        (+ (tagcase (mapping-store-add! string item d m1 nil) (done u 0) (else y 1))
           (tagcase (opened d)
             (data s1
               (+ (+ (committed s1 m2 'done 2) (committed s1 m2 'conflict 4))
                  (+ (committed s1 none 'conflict 8)
                     (+ (tagcase (opened d)
                          (data s2 (+ (committed s2 none 'done 16) (holds d seven 32)))
                          (else y 48))
                        (+ (tagcase (mapping-store-commit! string item m1 m2 nil)
                             (unstored u 0) (else y 64))
                           (let* ((p1 (string-append d "/../s1.fxm"))
                                  (w (mapping->file string item s1 p1))
                                  (b1 (bytes-of p1))
                                  (p2 (string-append d "/../other.fxm"))
                                  (w2 (mapping->file string int other p2)))
                             (+ (+ (if (= (published d b1 2 #t) 0) 0 128) (holds d seven 256))
                                (+ (+ (if (= (names d) 4) 0 512)
                                      (if (= (published d b1 2 #f) 1) 0 1024))
                                   (+ (if (= (+ (published d b1 2 #t) (names d)) 4) 0 2048)
                                      (+ (if (= (published d (make-bytevector 3 (int->u8 1)) 4 #f)
                                                2)
                                             0
                                             4096)
                                         (+ (if (= (published d (bytes-of p2) 4 #f) 6) 0 8192)
                                            (+ (if (= (published d b1 4 #f) 0) 0 16384)
                                               (holds d (atom 'first 1) 32768)))))))))))))
             (else y 65534)))))))
