;; Fingerprints, FNV-1a 64 (TODO.md §337, 4): of bytes, a whole bytevector
;; and a slice; of a `utf8`'s; of a string's UTF-8, whole and a slice; each
;; against the value Python's FNV-1a 64 gives: 0 if each is, else a bit for
;; each that is not.
(define* bit (subr pure (i64 i64 int) int) (lambda (got want b) (if (i64= got want) 0 b)))
(define main (subr (maxeff spin (alloc @t) (read @t) (read @globals)) () int)
  (lambda ()
    (let* ((hello (the (bytevectorof @t) (utf8->bytes (string->utf8 "héllo"))))
           (odd "é→😀"))
      (+ (+ (+ (bit (bytes-fingerprint #u8"") -3750763034362895579 1)
               (bit (bytes-fingerprint #u8"a") -5808556873153909620 2))
            (+ (bit (bytes-fingerprint hello) -6674344407707008800 4)
               (bit (bytes-fingerprint (bytes-slice hello 3 6)) 1322768671180410398 8)))
         (+ (+ (bit (utf8-fingerprint (string->utf8 odd)) 727815674291993168 16)
               (bit (string-fingerprint odd) 727815674291993168 32))
            (+ (bit (string-fingerprint (str-slice "héllo" 2 5)) 1322768671180410398 64)
               (+ (bit (bytes-fingerprint #u8(0 255 7)) -2971250848813301755 128)
                  (bit (utf8-fingerprint #utf8"") -3750763034362895579 256))))))))
