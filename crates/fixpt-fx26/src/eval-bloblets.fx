;;; The FX-26 evaluator's bloblets and blobrefs (`docs/object-model.md`,
;;; `TODO.md` §77): a bloblet's fields and bytes, made and read and
;;; written; a blobref's owner and offset, and the flat data it points to,
;;; read as the checker found its layout. Apart from `eval-prims.fx` since
;;; 2026-10-31 (`TODO.md` §188); `eval-core.fx` uses it.
;;; A file of one expression (`load-input`, `TODO.md` §68): what makes the
;;; module, which the conductor (`conductor.fx`) applies to the evaluator's
;;; values.

;; Its types, and the signature of what it is given (`eval-types.fx`).
(let* ((eval-types (load-module "fx26:eval-types.fx"))
       (parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p))))
  ;; What it is given: the evaluator's values.
  (lambda ((values (select eval-types eval-values-sig)) (data (select eval-types eval-data-sig)))
    (module
(hide (include eval-types))
;; A flat array's operand taken apart (`k-array-operand`).
(import parser-types k-array-length k-array-size)
;; What it uses of the module it is given.
(import values as-f32 as-f64 as-int as-other efail efail-expected ev-arg ev-eq? the-unit
        as-bytesv as-strv as-bytes as-sym as-str as-utf8 as-bool apply-val)
;; Data as bytes (`eval-data.fx`).
(import data ev-data! ed-mapping->bytes ed-mapping-of ed-store-open ed-store-add ed-store-merge
        ed-store-commit ed-store-publish ev-io-sum ev-io-error)

;; How many `xs` there are.
(define ev-vals-count (->* (vals) int)
  (lambda (xs) (if (null? xs) 0 (+ 1 (ev-vals-count (cdr xs))))))

;; Elements `i` on of `a`, from `xs`.
(define ev-fill-array (->* ((arrayof val @v) vals int) unit)
  (lambda (a xs i)
    (if (null? xs) #u (begin (array-set! a i (car xs)) (ev-fill-array a (cdr xs) (+ i 1))))))

;; A bloblet of `n` bytes, its fields `xs`.
(define ev-make-bloblet (->* (vals) val)
  (lambda (xs)
    (let* ((n (as-int (ev-arg xs 0))) (fields (cdr xs))
           (fs (the (arrayof val @v) (make-array (ev-vals-count fields) the-unit))))
      (begin (ev-fill-array fs fields 0)
             (o-blob fs (the (arrayof int @v) (make-array n 0))
                     (the (arrayof bool @v) (make-array 1 #f)))))))

;;; ------------------------------------------------------------ blobrefs
;; A blobref to byte `at` of `owner`'s suffix, checked to be one of it.
(define ev-bref (->* (val int) val)
  (lambda (owner at)
    (tagcase (as-other owner "a bloblet")
      (o-blob (fs bs fz)
        (if (and (>= at 0) (< at (array-length bs)))
            (o-bref owner at)
            (efail "suffix ref: the bloblet's suffix has no such byte")))
      (else y (efail-expected "a bloblet")))))
;; New blobref `r`, back where its flat's `size` bytes lie in the suffix
;; (`Checker::note_fits`).
(define ev-fits (->* (val int) val)
  (lambda (r size)
    (let ((p (ev-bref-bytes r)))
      (if (<= (+ (cdr p) size) (array-length (car p)))
          r
          (efail (string-append "suffix ref: a flat of " (int->string size) " bytes at byte "
                                (int->string (cdr p)) " runs past the end of the suffix"))))))
;; Blobref `v`'s owner's suffix's bytes, and its offset.
(define ev-bref-bytes (->* (val) (pairof (arrayof int @v) int @v))
  (lambda (v)
    (tagcase (as-other v "a blobref")
      (o-bref (o at)
        (tagcase (as-other o "a bloblet")
          (o-blob (fs bs fz) (cons bs at))
          (else y (efail "a bloblet"))))
      (else y (efail-expected "a blobref")))))
;; The same, to write: refused if the owner is frozen.
(define ev-bref-bytes-w (->* (val) (pairof (arrayof int @v) int @v))
  (lambda (v)
    (tagcase (as-other (ev-bref-owner v) "a bloblet")
      (o-blob (fs bs fz)
        (if (array-ref fz 0)
            (efail "suffix ref: the bloblet's suffix is frozen")
            (ev-bref-bytes v)))
      (else y (efail "a bloblet")))))
;; 256 to the `w`, times `acc`.
(define ev-pow256 (->* (int int) int)
  (lambda (w acc) (if (= w 0) acc (ev-pow256 (- w 1) (* 256 acc)))))
;; Bytes `at` to `at` + `k`, little-endian, after `acc`: the highest first.
(define ev-bytes-int (->* ((arrayof int @v) int int int) int)
  (lambda (bs at k acc)
    (if (< k 0) acc (ev-bytes-int bs at (- k 1) (+ (* acc 256) (array-ref bs (+ at k)))))))
;; `w` bytes from `at` := `n`, not negative, little-endian.
(define ev-int-bytes! (->* ((arrayof int @v) int int int) unit)
  (lambda (bs at w n)
    (if (= w 0)
        #u
        (begin (array-set! bs at (modulo n 256))
               (ev-int-bytes! bs (+ at 1) (- w 1) (quotient n 256))))))
;; A scalar's width, by its layout (`fixpt_heap::layout::FLAT_*`).
(define ev-flat-width (->* (int) int)
  (lambda (code) (if (or (= code 2) (= code 3) (= code 5)) 8 4)))
;; The scalar of layout `code` at byte `at` of `bs`, as a value.
(define ev-scalar-get (->* ((arrayof int @v) int int) val)
  (lambda (bs at code)
    (let ((w (ev-flat-width code)))
      (if (> (+ at w) (array-length bs))
          (efail "suffix ref: the bloblet's suffix has no such byte")
          (let ((u (ev-bytes-int bs at (- w 1) 0)))
            (case code
              ((0) (if (>= u 2147483648) (- u 4294967296) u))
              ((2) (if (>= u 9223372036854775808) (- u 18446744073709551616) u))
              ((4) (bits->f32 (int->u32 u)))
              ((5) (bits->f64 (int->u64 u)))
              (else u)))))))
;; The scalar of layout `code` at byte `at` of `bs` := `v`.
(define ev-scalar-set! (->* ((arrayof int @v) int int val) unit)
  (lambda (bs at code v)
    (let ((w (ev-flat-width code)))
      (if (> (+ at w) (array-length bs))
          (efail "suffix ref: the bloblet's suffix has no such byte")
          (let ((n (case code
                     ((4) (u32->int (f32->bits (as-f32 v))))
                     ((5) (u64->int (f64->bits (as-f64 v))))
                     (else (as-int v)))))
            (ev-int-bytes! bs at w (if (< n 0) (+ n (ev-pow256 w 1)) n)))))))
;; Blobref operation `op` on `xs`; `i` the layout the checker found: a
;; scalar's (`blobref-get`, `-set!`), or an array's `n << 32 | size`.
(define ev-blobref (->* (symbol int vals) val)
  (lambda (op i xs)
    (if (symbol=? op 'blobref-at)
        (ev-fits (ev-bref (ev-arg xs 0) (as-int (ev-arg xs 1))) i)
        (let ((r (ev-arg xs 0)))
          (tagcase (as-other r "a blobref")
            (o-bref (o at)
              (case op
                ((blobref+) (ev-fits (ev-bref o (+ at (as-int (ev-arg xs 1)))) i))
                ((blobref-owner) o)
                ((blobref-offset) at)
                ((blobref-length) (ev-flat-length r (k-array-length i) (k-array-size i)))
                ((blobref-index)
                 (let* ((k (as-int (ev-arg xs 1))) (size (k-array-size i))
                        (n (ev-flat-length r (k-array-length i) size)))
                   (if (and (>= k 0) (< k n))
                       (ev-bref o (+ at (* k size)))
                       (efail "blobref-index: out of range"))))
                ((blobref-get) (let ((p (ev-bref-bytes r))) (ev-scalar-get (car p) at i)))
                ((blobref-variant!) (ev-flat-variant r i (ev-arg xs 1)))
                (else (let ((p (ev-bref-bytes-w r)))
                        (begin (ev-scalar-set! (car p) at i (ev-arg xs 1)) the-unit)))))
            (else y (efail-expected "a blobref")))))))

;; A flat array's length, `n` as the checker knew it, or, for one that runs
;; to the end of the suffix (`n` 268435455, `FLAT_TO_THE_END`), the whole
;; elements of `size` bytes left of the suffix after blobref `r` (`TODO.md`
;; §77).
(define ev-flat-length (->* (val int int) int)
  (lambda (r n size)
    (if (and (= n 268435455) (> size 0))
        (let ((p (ev-bref-bytes r))) (quotient (- (array-length (car p)) (cdr p)) size))
        n)))

;; A flat sum's tag, of layout `k` (`TODO.md` §77): `w` bytes, a number as
;; it is if the key is numeric; else the owner's field it indexes, which
;; holds the label (`%fx26-flat-tag`).
(define ev-flat-tag (->* (val int) val)
  (lambda (r k)
    (let* ((p (ev-bref-bytes r)) (bs (car p)) (at (cdr p)) (w (modulo k 8)))
      (if (> (+ at w) (array-length bs))
          (efail "suffix ref: the bloblet's suffix has no such byte")
          (let ((n (ev-bytes-int bs at (- w 1) 0)))
            (if (= (modulo (quotient k 8) 2) 1)
                n
                (tagcase (as-other (ev-bref-owner r) "a bloblet")
                  (o-blob (fs gs fz)
                    (if (< n (array-length fs))
                        (array-ref fs n)
                        (efail "flat sum: its tag names no field of its owner")))
                  (else y (efail-expected "a bloblet")))))))))
;; Whether tag `t` is label `l` of a flat sum of layout `k`: its number, or
;; the symbol.
(define ev-label-is? (->* (val symbol int) bool)
  (lambda (t l k)
    (typecase t
      (int n (and (= (modulo (quotient k 8) 2) 1) (string=? (int->string n) (§symbol->string l))))
      (symbol s (and (= (modulo (quotient k 8) 2) 0) (symbol=? s l)))
      (else #f))))
;; `blobref-variant!` (`%fx26-flat-variant!`): the tag made `label`'s, a
;; number as it is, or else the first of the owner's fields holding it; a
;; blobref to the variant.
(define ev-flat-variant (->* (val int val) val)
  (lambda (r k label)
    (let* ((p (ev-bref-bytes-w r)) (bs (car p)) (at (cdr p)) (w (modulo k 8))
           (n (if (= (modulo (quotient k 8) 2) 1)
                  (as-int label)
                  (tagcase (as-other (ev-bref-owner r) "a bloblet")
                    (o-blob (fs gs fz) (ev-field-holding fs label 0))
                    (else y (efail-expected "a bloblet"))))))
      (cond ((>= n (ev-pow256 w 1)) (efail "blobref-variant!: the tag does not fit its key"))
            ((> (+ at w) (array-length bs))
             (efail "suffix ref: the bloblet's suffix has no such byte"))
            (else (begin (ev-int-bytes! bs at w n)
                         (ev-bref (ev-bref-owner r) (+ at (quotient k 256)))))))))
(define ev-field-holding (->* ((arrayof val @v) val int) int)
  (lambda (fs label i)
    (cond ((= i (array-length fs))
           (efail "blobref-variant!: no field of the owner holds the label"))
          ((ev-eq? (array-ref fs i) label) i)
          (else (ev-field-holding fs label (+ i 1))))))
(define ev-bref-owner (->* (val) val)
  (lambda (r)
    (tagcase (as-other r "a blobref") (o-bref (o at) o) (else y (efail-expected "a blobref")))))

;; Bloblet operation `op`, at field `i`, of `xs`.
(define ev-bloblet (->* (symbol int vals) val)
  (lambda (op i xs)
    (case op
      ((rmake-bloblet) (ev-make-bloblet (cdr xs)))
      ;; A sum or product in a place (`placing-in`'s): the evaluator has one
      ;; heap, so the one made as its operand.
      ((placed placed-field) (ev-arg xs 1))
      ((make-bloblet) (ev-make-bloblet xs))
      ((blobref-at blobref+ blobref-owner blobref-offset blobref-get blobref-set! blobref-index
        blobref-length blobref-variant!)
       (ev-blobref op i xs))
      (else
       (tagcase (as-other (ev-arg xs 0) "a bloblet")
         (o-blob (fs bs fz)
           (case op
             ((bloblet-ref) (array-ref fs i))
             ((bloblet-set!)
              (if (array-ref fz 0)
                  (efail "bloblet field: the bloblet's fields are frozen")
                  (begin (array-set! fs i (ev-arg xs 1)) the-unit)))
             ;; Frozen whole, its fields and its bytes.
             ((bloblet-freeze) (begin (array-set! fz 0 #t) (ev-arg xs 0)))
             ((bloblet-byte) (array-ref bs (as-int (ev-arg xs 1))))
             ((bloblet-set-byte!)
              (if (array-ref fz 0)
                  (efail "bloblet byte: the bloblet's suffix is frozen")
                  (begin (array-set! bs (as-int (ev-arg xs 1)) (as-int (ev-arg xs 2))) the-unit)))
             (else (array-length bs))))
         (else y (efail-expected "a bloblet")))))))

;;; ---------------------------------------------------- byte integers
;; Multi-byte integers in bytes (`TODO.md` §337, 1), as the runtime has
;; them (`prim.rs`, `byte_int_ref`, `byte_int_set`). Endianness `e`: the
;; symbol `little` or `big`.
(define ev-big? (->* (val) bool)
  (lambda (e)
    (let ((n (§symbol->string (as-sym e))))
      (cond ((string=? n "big") #t)
            ((string=? n "little") #f)
            (else (efail "an endianness is `little` or `big`"))))))
;; Index `k` of `w` bytes, all within `len` of them, in `what`; or fails.
(define ev-int-at (->* (string int int int) int)
  (lambda (what k w len)
    (if (or (< k 0) (> (+ k w) len))
        (efail (string-append what (string-append " index out of range for "
                                                  (string-append (int->string w) " bytes"))))
        k)))
;; The `w` bytes of `b` from `k` as an unsigned integer, the first the most
;; significant if `big`; bytes `i` on, `acc` those before.
(define ev-bytes-uint (->* ((bytesof @v) int int bool int int) int)
  (lambda (b k w big i acc)
    (if (= i w)
        acc
        (ev-bytes-uint b k w big (+ i 1)
                       (+ (* acc 256)
                          (u8->int (bytes-u8-ref b (+ k (if big i (- (- w 1) i))))))))))
;; A read of `w` bytes, signed if `signed`, from buffer `bv` at `kv`, as
;; endianness `e` says; of a bytevector or a view, `what`.
(define ev-byte-int-ref (->* (val val val int bool string) int)
  (lambda (bv kv e w signed what)
    (let* ((b (as-bytesv bv)) (big (ev-big? e))
           (u (ev-bytes-uint b (ev-int-at what (as-int kv) w (bytes-length b)) w big 0 0)))
      (if (and signed (>= u (arithmetic-shift 1 (- (* 8 w) 1))))
          (- u (arithmetic-shift 1 (* 8 w)))
          u))))
;; Bits `x` written to `w` bytes of `b` from `k`, its low byte first, or
;; last if `big`; bytes `i` on.
(define ev-bytes-put! (->* ((bytevectorof @v) int int bool int int) unit)
  (lambda (b k w big i x)
    (if (= i w)
        #u
        (begin (bytevector-u8-set! b (+ k (if big (- (- w 1) i) i))
                                   (int->u8 (bitwise-and x 255)))
               (ev-bytes-put! b k w big (+ i 1) (arithmetic-shift x -8))))))
;; A write of integer `xv`, of `w` bytes and signed if `signed`, to
;; bytevector `bv` at `kv`, as endianness `e` says.
(define ev-bytes-set! (->* (val val val val int bool) val)
  (lambda (bv kv xv e w signed)
    (let* ((b (as-bytes bv)) (big (ev-big? e)) (x (as-int xv)) (bits (* 8 w))
           (lo (if signed (- 0 (arithmetic-shift 1 (- bits 1))) 0))
           (hi (arithmetic-shift 1 (if signed (- bits 1) bits)))
           (k (ev-int-at "bytevector" (as-int kv) w (bytevector-length b))))
      (if (or (< x lo) (>= x hi))
          (efail (string-append "not an integer of "
                                (string-append (if signed "s" "u")
                                               (string-append (int->string bits) "'s range"))))
          (begin (ev-bytes-put! b k w big 0 (if (< x 0) (+ x (arithmetic-shift 1 bits)) x))
                 the-unit)))))
;; Each width's three, given `prim!`.
(define ev-byte-ints! (->* ((subr (maxeff stores spin) (symbol vproc) unit)) unit)
  (lambda (prim!)
    (let ((one (lambda ((w string) (n int) (signed bool))
                 (let ((name (lambda ((pre string) (post string))
                               (§string->symbol (string-append pre (string-append w post))))))
                   (begin
                     (prim! (name "bytevector-" "-ref")
                            (lambda (xs) (ev-byte-int-ref (ev-arg xs 0) (ev-arg xs 1) (ev-arg xs 2)
                                                       n signed "bytevector")))
                     (prim! (name "bytes-" "-ref")
                            (lambda (xs) (ev-byte-int-ref (ev-arg xs 0) (ev-arg xs 1) (ev-arg xs 2)
                                                       n signed "bytes")))
                     (prim! (name "bytevector-" "-set!")
                            (lambda (xs) (ev-bytes-set! (ev-arg xs 0) (ev-arg xs 1) (ev-arg xs 2)
                                                        (ev-arg xs 3) n signed))))))))
      (begin (one "u16" 2 #f) (one "s16" 2 #t) (one "u32" 4 #f) (one "s32" 4 #t)
             (one "u64" 8 #f) (one "s64" 8 #t)))))

;;; ------------------------------------------------------------ files
;; Files appended to, renamed, deleted, and directories made (`TODO.md`
;; §337, 6), as the runtime has them: each one's sum as the evaluator's
;; value, a failure's `io-error` a product of its kind and detail, as
;; `eval-prims.fx`'s `ev-io-failed` makes it.
(define ev-files! (->* ((subr (maxeff stores spin) (symbol vproc) unit)) unit)
  (lambda (prim!)
    (let ((s (lambda ((xs vals) (i int)) (as-str (ev-arg xs i)))))
      (begin
        (prim! 'append-file
               (lambda (xs)
                 (tagcase (append-file (s xs 0) (as-bytesv (ev-arg xs 1)))
                   (done u (ev-io-sum 'done)) (failed e (ev-io-error e)))))
        (prim! 'rename-file
               (lambda (xs)
                 (tagcase (rename-file (s xs 0) (s xs 1))
                   (done u (ev-io-sum 'done)) (failed e (ev-io-error e)))))
        (prim! 'delete-file
               (lambda (xs)
                 (tagcase (delete-file (s xs 0))
                   (done u (ev-io-sum 'done)) (gone u (ev-io-sum 'gone))
                   (failed e (ev-io-error e)))))
        (prim! 'make-directory
               (lambda (xs)
                 (tagcase (make-directory (s xs 0))
                   (done u (ev-io-sum 'done)) (exists u (ev-io-sum 'exists))
                   (failed e (ev-io-error e)))))
        ;; Sockets (`TODO.md` §337, 7): the machines', their handles held.
        (ev-sockets! prim!)
        ;; A mapping's file (`TODO.md` §337, 5; `eval-data.fx`): read whole.
        (prim! '%mapping->file
               (lambda (xs)
                 (let ((r (ed-mapping->bytes (ev-arg xs 0) (ev-arg xs 1))))
                   (tagcase (as-other r "data")
                     (o-bytes (b) (tagcase (write-file (s xs 2) b)
                                    (done u (ev-io-sum 'done)) (failed e (ev-io-error e))))
                     (else y r)))))
        (prim! '%mmap-mapping-file
               (lambda (xs)
                 (tagcase (the (sumof (data (bytevectorof @v)) (failed io-error))
                               (read-file (s xs 1)))
                   (data b (ed-mapping-of (ev-arg xs 0) b))
                   (failed e (ev-io-error e)))))
        ;; A mapping's store (the user's, 2026-12-07; `eval-data.fx`).
        (prim! '%mmap-mapping-store (lambda (xs) (ed-store-open (ev-arg xs 0) (s xs 1))))
        (prim! '%mapping-store-add!
               (lambda (xs) (ed-store-add (ev-arg xs 0) (s xs 1) (ev-arg xs 2) (ev-arg xs 3))))
        (prim! '%mapping-store-merge! (lambda (xs) (ed-store-merge (ev-arg xs 0) (s xs 1))))
        (prim! '%mapping-store-commit!
               (lambda (xs)
                 (ed-store-commit (ev-arg xs 0) (ev-arg xs 1) (ev-arg xs 2) (ev-arg xs 3))))
        (prim! '%mapping-store-publish!
               (lambda (xs)
                 (ed-store-publish (s xs 0) (as-bytesv (ev-arg xs 1)) (as-int (ev-arg xs 2))
                                   (as-bool (ev-arg xs 3)))))))))

;; Fingerprints, FNV-1a 64 (`TODO.md` §337, 4), as the runtime has them.
(define ev-fingerprints! (->* ((subr (maxeff stores spin) (symbol vproc) unit)) unit)
  (lambda (prim!)
    (begin
      (prim! 'bytes-fingerprint (lambda (xs) (bytes-fingerprint (as-bytesv (ev-arg xs 0)))))
      (prim! 'utf8-fingerprint (lambda (xs) (utf8-fingerprint (as-utf8 (ev-arg xs 0)))))
      (prim! 'string-fingerprint (lambda (xs) (string-fingerprint (as-strv (ev-arg xs 0))))))))

;; Sockets (`TODO.md` §337, 7), as the machines have them: a handle held in
;; an `o-socket` or `o-listener`, what is read copied to `@v`.
(define ev-socket (->* (vals int) socket)
  (lambda (xs i)
    (tagcase (as-other (ev-arg xs i) "a socket") (o-socket (s) s) (else y (efail "a socket")))))
(define ev-listener (->* (vals int) listener)
  (lambda (xs i)
    (tagcase (as-other (ev-arg xs i) "a listener") (o-listener (l) l)
      (else y (efail "a listener")))))
(define ev-socket-sum (->* (symbol socket) val)
  (lambda (tag s) (the val (o-sum tag (the val (o-socket s))))))
(define ev-read-result (->* ((sumof (data bytes) (eof unit) (failed io-error))) val)
  (lambda (r)
    (tagcase r
      (data b (the val (o-sum 'data (the val (o-bytes (bytes->bytevector b))))))
      (eof u (ev-io-sum 'eof))
      (failed e (ev-io-error e)))))
(define ev-sockets! (->* ((subr (maxeff stores spin) (symbol vproc) unit)) unit)
  (lambda (prim!)
    (let ((s (lambda ((xs vals) (i int)) (as-str (ev-arg xs i)))))
      (begin
        (prim! 'listen-local
               (lambda (xs)
                 (tagcase (listen-local (s xs 0))
                   (listening l (the val (o-sum 'listening (the val (o-listener l)))))
                   (failed e (ev-io-error e)))))
        (prim! 'connect-local
               (lambda (xs)
                 (tagcase (connect-local (s xs 0))
                   (connected c (ev-socket-sum 'connected c)) (failed e (ev-io-error e)))))
        (prim! 'accept
               (lambda (xs)
                 (tagcase (accept (ev-listener xs 0))
                   (connected c (ev-socket-sum 'connected c)) (failed e (ev-io-error e)))))
        (prim! 'socket-read (lambda (xs) (ev-read-result (socket-read (ev-socket xs 0)))))
        (prim! 'socket-read-exactly
               (lambda (xs)
                 (ev-read-result (socket-read-exactly (ev-socket xs 0) (as-int (ev-arg xs 1))))))
        (prim! 'socket-write
               (lambda (xs)
                 (tagcase (socket-write (ev-socket xs 0) (as-bytesv (ev-arg xs 1)))
                   (done u (ev-io-sum 'done)) (failed e (ev-io-error e)))))
        (prim! 'socket-close (lambda (xs) (begin (socket-close (ev-socket xs 0)) the-unit)))
        (prim! 'listener-close (lambda (xs) (begin (listener-close (ev-listener xs 0)) the-unit)))
        (prim! 'sockets-reclaim! (lambda (xs) (sockets-reclaim!)))))))

;;; ------------------------------------------------------------ views
;; The primitives of views into bytes and into a string (`TODO.md` §310),
;; given `prim!`: as the machines have them, the host's, a slice an
;; `other` of its own; a whole buffer read as its view.
(define ev-views! (->* ((subr (maxeff stores spin) (symbol vproc) unit)) unit)
  (lambda (prim!)
    (let ((b (lambda ((xs vals) (i int)) (as-bytesv (ev-arg xs i))))
          (s (lambda ((xs vals) (i int)) (as-strv (ev-arg xs i))))
          (n (lambda ((xs vals) (i int)) (as-int (ev-arg xs i)))))
      (begin
        (prim! 'bytes-length (lambda (xs) (bytes-length (b xs 0))))
        (prim! 'bytes-u8-ref (lambda (xs) (u8->int (bytes-u8-ref (b xs 0) (n xs 1)))))
        (prim! 'bytes-slice (lambda (xs) (o-bytesv (bytes-slice (b xs 0) (n xs 1) (n xs 2)))))
        (prim! 'bytes=? (lambda (xs) (bytes=? (b xs 0) (b xs 1))))
        (prim! 'bytes->bytevector
               (lambda (xs) (o-bytes (the (bytevectorof @v) (bytes->bytevector (b xs 0))))))
        (prim! 'str-length (lambda (xs) (str-length (s xs 0))))
        (prim! 'str-ref (lambda (xs) (str-ref (s xs 0) (n xs 1))))
        (prim! 'str-slice (lambda (xs) (o-strv (str-slice (s xs 0) (n xs 1) (n xs 2)))))
        (prim! 'str=? (lambda (xs) (str=? (s xs 0) (s xs 1))))
        (prim! 'str<? (lambda (xs) (str<? (s xs 0) (s xs 1))))
        (prim! 'str->string (lambda (xs) (str->string (s xs 0))))
        ;; The evaluator's bytes are at `@v`, never `const`: copied, unseen,
        ;; since `bytes-as-utf8`'s are frozen.
        (prim! 'bytes-as-utf8
               (lambda (xs)
                 (tagcase (bytes->utf8 (b xs 0))
                   (text u (the val (o-sum 'text u)))
                   (bad k (the val (o-sum 'bad k))))))
        ;; And the multi-byte integers of bytes and views, and files.
        (ev-byte-ints! prim!)
        (ev-files! prim!)
        (ev-fingerprints! prim!)
        (ev-data! prim!)))))

;;; ------------------------------------------------------------ syscalls declared
;; The runtime's table of syscalls declared (`fixpt_runtime::syscall::declare`), the
;; program's own, made as it begins: each name's host name and type. Given `prim!`, and
;; `available`, the evaluator's `%syscall-available?`: a declaration's run, and whether a
;; name is there, at a type the evaluator has.
(define-type ev-declared (listof (productof (1 string) (2 string) (3 string)) acyclic))
(define ev-declared-of (->* (string ev-declared) ev-declared)
  (lambda (n ds)
    (cond ((null? ds) nil) ((string=? (extract (car ds) 1) n) (the ev-declared (list (car ds))))
          (else (ev-declared-of n (cdr ds))))))
(define ev-declares! (->* ((subr (maxeff stores spin) (symbol vproc) unit) val) unit)
  (lambda (prim! available)
    (let ((ds (the (ref ev-declared @v) (new nil))))
      (begin
        (prim! '%syscall-declare
               (lambda (xs)
                 (let* ((s (lambda ((i int)) (as-str (ev-arg xs i))))
                        (old (ev-declared-of (s 1) (get ds))))
                   (cond ((null? old)
                          (let ((d (product (1 (s 1)) (2 (s 2)) (3 (s 3)))))
                            (begin (set ds (the ev-declared (cons d (get ds)))) the-unit)))
                         ((and (string=? (extract (car old) 2) (s 2))
                               (string=? (extract (car old) 3) (s 3)))
                          the-unit)
                         (else (efail (string-append (s 0) ": `" (s 1)
                                                     "` is declared already, as \""
                                                     (extract (car old) 2) "\" at "
                                                     (extract (car old) 3))))))))
        (prim! '%syscall-declared?
               (lambda (xs)
                 (let ((old (ev-declared-of (as-str (ev-arg xs 0)) (get ds))))
                   (the val (and (not (null? old))
                                 (let ((h (the val (extract (car old) 2)))
                                       (t (the val (extract (car old) 3))))
                                   (as-bool (apply-val available (list h t))))))))))))))))
