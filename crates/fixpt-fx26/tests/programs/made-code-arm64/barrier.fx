;;; A store into an object made code is given, with the barrier its
;;; convention declares (`TODO.md` §347, `docs/research/
;;; declared-conventions.md`, "barrier"), on arm64: `(put! b v)` stores
;;; `v` into field 0 of bloblet `b` by `fx26:convention-arm64.fx`'s
;;; `cva-store`, one operation, made from the convention read as data. The
;;; same generator, given each of the two conventions this implementation
;;; supports (`native-conventions`), makes code for each: the one whose
;;; barrier marks a card after the store, and the one whose barrier calls a
;;; routine before it unless a test in line says nothing is needed, both
;;; declared here. Each `put!` stores new strings, and fixnums, into a
;;; bloblet that collections have made old, collections between; a store
;;; the barrier did not remember would leave the field stale after a minor
;;; collection. Then the checking mode (`cva-store-checked`): every store
;;; calls the runtime's `check`, told which skip held, which agrees with
;;; the declared skips, and fails at the first store where a fast path
;;; that always skips (a wrong one, read as data) passed a store the heap
;;; needs remembered. Where this machine runs no native code, the answers
;;; it would give. `made-code-x86_64/barrier.fx` is this on x86_64.

(define-convention arm64-native
  (target arm64)
  (registers
    (arguments x1 x2 x3 x4 x5 x6 x7 x8) (rest-in x8) (count x9) (result x0) (closure x10)
    (link x30) (frame x29) (pinned (state x24) (fuel x28) (stack-limit x27) (code-distance x26))
    (lost-across-calls all-but-pinned))
  (values
    (tags
      (fixnum 0) (pair 1) (suffix-ref 2) (immediate 3) (bloblet 4) (trailer 5) (header 6)
      (forward 7))
    (fixnum (shift 3) (bits 61))
    (immediates
      (false 3) (true 11) (null 19) (unit 27) (eof 35) (unspecified 43) (default 51) (unbound 59))
    (character (subtag 8) (payload-shift 8)) (pair (car -1) (cdr 7))
    (bloblet (reference suffix 4) (field-k-before-suffix 8))
    (header
      (tag 0 3) (kind 3 8) (large 11 1) (fields-frozen 12 1) (suffix-frozen 13 1) (fields 14 18)
      (bytes 32 32))
    (kinds
      (string 1) (symbol 2) (vector 3) (bytevector 4) (flonum 5) (bignum 6) (ratnum 7)
      (closure 8) (code 9) (box 10) (record 11) (record-type 12) (port 13) (continuation 14)
      (values 15) (promise 16) (hash-table 17) (environment 18) (primitive 19) (bloblet 32)
      (cellular-code 33) (compiled-code 34) (env-frame 35) (sum 36) (product 37)
      (cellular-closure 38) (cellular-continuation 39) (register-code 40) (native-closure 41)
      (flat-array 42) (eqtable 43) (weak-pair 44) (native-frame 45) (icell 46) (mailbox 47)
      (keyword 48) (utf8 49) (utf8-ascii 50) (utf8-slice 51) (bytes-slice 52) (str-slice 53)
      (mapped-table 54)))
  (closures (kind 41) (code-field 2) (first-free-field 3) (code-always-runs))
  (code (runs-at reference plus x26) (field-k-before-code 8))
  (frames
    (align 16) (header x29 -8) (link x29 0) (return x29 8)
    (map
      x29 16 (live-slots-below 48) (fields-above 48 link return map values) (all-live negative))
    (values-from x29 24) (raw-after-values) (keeps-its-code)
    (map-stored-before calls routines-that-collect) (made sub sp stp x29 x30 add x29 sp 8)
    (stub 32))
  (state
    (fuel 24) (reserve 552) (trap 32) (pc 40) (args 48) (nargs 192) (aux 184) (callout 112)
    (rust-sp 0) (native-sp 136) (fp 144) (top 152) (words 160) (alloc-limit 168) (code 176)
    (clo 200) (delta 208) (code-lo 216) (trap-stub 280) (foreign 288) (closure 296) (cards 304)
    (stack-limit 16) (overflow 480) (poll 560) (cons 568) (bloblet 576))
  (routines
    (foreign
      (entry state foreign) (in (closure x10) (count x9) (arguments x1 x2 x3 x4 x5 x6 x7 x8))
      (out x0) (may-collect))
    (overflow
      (when sp below x27 after-frame-made) (entry state overflow by x30)
      (in (code x16) (info x17 (arguments-held 0 8) (closure-read 8) (variadic 9)))
      (keeps x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))
    (poll (entry state poll) (in) (may-collect) (traps-when-spent 1))
    (cons (entry state cons) (in (car x1) (cdr x2)) (out x0) (may-collect))
    (bloblet
      (entry state bloblet) (in (bytes x1) (fields x2)) (out x0) (may-collect)
      (makes (kind bloblet) (trailer 1) zeroed) (traps-when-refused 3))
    (trap
      (entry state trap-stub) (in (kind x9))
      (kinds
        (1 evaluation-step-limit-exceeded) (2 stack-overflow) (3 a-primitive-failed)
        (4 car-or-cdr-of-a-non-pair) (5 division-by-zero))))
  (fuel (register x28) (subtract 1) (on entry back-edge) (borrow poll))
  (barrier (cards state cards) (card-shift 9) (mark 1)))

(define-convention arm64-before
  (target arm64)
  (registers
    (arguments x1 x2 x3 x4 x5 x6 x7 x8) (rest-in x8) (count x9) (result x0) (closure x10)
    (link x30) (frame x29) (pinned (state x24) (fuel x28) (stack-limit x27) (code-distance x26))
    (lost-across-calls all-but-pinned))
  (values
    (tags
      (fixnum 0) (pair 1) (suffix-ref 2) (immediate 3) (bloblet 4) (trailer 5) (header 6)
      (forward 7))
    (fixnum (shift 3) (bits 61))
    (immediates
      (false 3) (true 11) (null 19) (unit 27) (eof 35) (unspecified 43) (default 51) (unbound 59))
    (character (subtag 8) (payload-shift 8)) (pair (car -1) (cdr 7))
    (bloblet (reference suffix 4) (field-k-before-suffix 8))
    (header
      (tag 0 3) (kind 3 8) (large 11 1) (fields-frozen 12 1) (suffix-frozen 13 1) (fields 14 18)
      (bytes 32 32))
    (kinds
      (string 1) (symbol 2) (vector 3) (bytevector 4) (flonum 5) (bignum 6) (ratnum 7)
      (closure 8) (code 9) (box 10) (record 11) (record-type 12) (port 13) (continuation 14)
      (values 15) (promise 16) (hash-table 17) (environment 18) (primitive 19) (bloblet 32)
      (cellular-code 33) (compiled-code 34) (env-frame 35) (sum 36) (product 37)
      (cellular-closure 38) (cellular-continuation 39) (register-code 40) (native-closure 41)
      (flat-array 42) (eqtable 43) (weak-pair 44) (native-frame 45) (icell 46) (mailbox 47)
      (keyword 48) (utf8 49) (utf8-ascii 50) (utf8-slice 51) (bytes-slice 52) (str-slice 53)
      (mapped-table 54)))
  (closures (kind 41) (code-field 2) (first-free-field 3) (code-always-runs))
  (code (runs-at reference plus x26) (field-k-before-code 8))
  (frames
    (align 16) (header x29 -8) (link x29 0) (return x29 8)
    (map
      x29 16 (live-slots-below 48) (fields-above 48 link return map values) (all-live negative))
    (values-from x29 24) (raw-after-values) (keeps-its-code)
    (map-stored-before calls routines-that-collect) (made sub sp stp x29 x30 add x29 sp 8)
    (stub 32))
  (state
    (fuel 24) (reserve 552) (trap 32) (pc 40) (args 48) (nargs 192) (aux 184) (callout 112)
    (rust-sp 0) (native-sp 136) (fp 144) (top 152) (words 160) (alloc-limit 168) (code 176)
    (clo 200) (delta 208) (code-lo 216) (trap-stub 280) (foreign 288) (closure 296) (cards 304)
    (stack-limit 16) (overflow 480) (poll 560) (cons 568) (bloblet 576) (gens 656) (remember 680)
    (check 688))
  (routines
    (foreign
      (entry state foreign) (in (closure x10) (count x9) (arguments x1 x2 x3 x4 x5 x6 x7 x8))
      (out x0) (may-collect))
    (overflow
      (when sp below x27 after-frame-made) (entry state overflow by x30)
      (in (code x16) (info x17 (arguments-held 0 8) (closure-read 8) (variadic 9)))
      (keeps x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))
    (poll (entry state poll) (in) (may-collect) (traps-when-spent 1))
    (cons (entry state cons) (in (car x1) (cdr x2)) (out x0) (may-collect))
    (bloblet
      (entry state bloblet) (in (bytes x1) (fields x2)) (out x0) (may-collect)
      (makes (kind bloblet) (trailer 1) zeroed) (traps-when-refused 3))
    (trap
      (entry state trap-stub) (in (kind x9))
      (kinds
        (1 evaluation-step-limit-exceeded) (2 stack-overflow) (3 a-primitive-failed)
        (4 car-or-cdr-of-a-non-pair) (5 division-by-zero))))
  (fuel (register x28) (subtract 1) (on entry back-edge) (borrow poll))
  (barrier
    (before-store (entry state remember) (in (slot x16) (value x17)) (keeps general))
    (check (entry state check) (in (slot x16) (value x17) (skip x14)) (keeps general))
    (skip (eq (low (byte (state gens) slot 30) 7) 0))
    (skip
      (ne (low new 3) (tag pair)) (ne (low new 3) (tag bloblet))
      (ne (low new 3) (tag suffix-ref)))
    (skip
      (ne (low new 3) (tag suffix-ref))
      (le (low (byte (state gens) slot 30) 7) (low (byte (state gens) new 30) 7)))
    (skip
      (ne (low new 3) (tag suffix-ref)) (eq (low (byte (state gens) new 30) 7) 0)
      (ne (byte (state cards) slot 9) 0))))

(define cv (load-input "fx26:convention.fx"))
(define cvt (load-module "fx26:convention-types.fx"))
(define-type convention (select cvt convention))
(define a64 (load-input "fx26:arm64.fx"))
(define cva (load-input "fx26:convention-arm64.fx"))
(define-effect makes (maxeff (read @k) (read @globals) (alloc @k) (alloc @heap) (read @heap) spin))

;; `(put! b v)` for convention `c`, a leaf: `v`, the second argument,
;; stored into field 0 of `b`, the first, with the convention's barrier,
;; in the checking mode if `checked`; `v` returned. Its return address
;; kept in `x15` across the store, whose routine's call, if the barrier
;; makes one, writes the link. Scratch for the cards' mark: `x16` and `x17`.
(define* put-code (subr makes (convention bool) (listof int @k))
  (lambda (c checked)
    (let* ((rg (extract c registers)) (vs (extract c values))
           (b (car (extract rg arguments))) (v (car (cdr (extract rg arguments))))
           (field0 (- 0 (+ (* (extract vs field-k-before-suffix) 2)
                           (extract vs bloblet-past-suffix)))))
      (cons ((with a64 arm-mov) 15 (extract rg link))
            (append (if checked
                        ((with cva cva-store-checked) (extract c barrier) (extract rg state) b
                                                      field0 v 16 17)
                        ((with cva cva-store) (extract c barrier) (extract rg state) b field0 v
                                              16 17))
                    (cons ((with a64 arm-mov) (extract rg link) 15)
                          (cons ((with a64 arm-mov) (extract rg result) v)
                                (cons (with a64 arm-ret) nil))))))))
;; The instructions from byte `at` of `b`'s suffix, little-endian.
(define* put-all (subr (maxeff (write @heap) (read @heap) (read @k) spin)
                      ((bloblet (fields) @heap) int (listof int @k)) unit)
  (lambda (b at ws)
    (if (null? ws)
        #u
        (let ((w (car ws)))
          (begin (bloblet-set-byte! b at (modulo w 256))
                 (bloblet-set-byte! b (+ at 1) (modulo (quotient w 256) 256))
                 (bloblet-set-byte! b (+ at 2) (modulo (quotient w 65536) 256))
                 (bloblet-set-byte! b (+ at 3) (quotient w 16777216))
                 (put-all b (+ at 4) (cdr ws)))))))
;; The code, sealed.
(define* code (subr (maxeff makes (write @heap) (io native)) (convention bool)
                    (bloblet (fields) @heap))
  (lambda (c checked)
    (let* ((ws (put-code c checked))
           (b (the (bloblet (fields) @heap) (make-bloblet (* 4 (list-length ws))))))
      (begin (put-all b 0 ws) (seal-code b)))))

(define-type cell (bloblet (fields string) @heap))
(define-type count (bloblet (fields int) @heap))
;; Both native procedures, called alike: the conventions differ only in
;; what the code does at a store.
(define-type puts (subr (conv arm64-native) (write @heap) (cell string) string))
(define-type puts-before (subr (conv arm64-before) (write @heap) (cell string) string))
(define-type puts-int (subr (conv arm64-native) (write @heap) (count int) int))
(define-type puts-int-before (subr (conv arm64-before) (write @heap) (count int) int))

;; Some garbage: `n` new strings, kept a while, so that collections come.
(define* garbage (subr (maxeff (alloc @heap) (read @heap) spin) (int (listof string @heap)) int)
  (lambda (n acc)
    (if (= n 0) (list-length acc) (garbage (- n 1) (cons (int->string n) acc)))))
;; `i` stores, from `i` down, each of a new string into `b`'s field 0 by
;; `put` and of `i` into `k`'s by `put-int`, garbage made after each; how
;; many times the fields then held what was stored.
(define* stores (subr (maxeff (alloc @heap) (read @heap) (write @heap) spin)
                      (puts puts-int cell count int int)
                      int)
  (lambda (put put-int b k i acc)
    (if (= i 0)
        acc
        (let* ((s (put b (string-append "s" (int->string i)))) (j (put-int k i))
               (g (garbage 40 nil)))
          (stores put put-int b k (- i 1)
                  (+ acc (if (and (string=? (bloblet-ref b 0) s) (= (bloblet-ref k 0) j)) 1 0)))))))

;; The conventions supported: the cards', then the routine's.
(define cards convention
  (tagcase (car ((with cv cv-supported))) (ok c c) (refused why (error why))))
(define before convention
  (tagcase (car (cdr ((with cv cv-supported)))) (ok c c) (refused why (error why))))
;; The routine's convention, but for a fast path that always skips: wrong.
(define wrong convention
  (let* ((ts (the (listof string acyclic) (car (cdr (native-conventions)))))
         (cut (letrec ((at (subr (maxeff (read @globals) spin) (string int) int)
                             (lambda (t i)
                               (if (string=? (substring t i (+ i 8)) " (skip (")
                                   i
                                   (at t (+ i 1))))))
                at))
         (fix (letrec ((each (subr (maxeff (read @globals) (alloc @heap) spin)
                                   ((listof string acyclic)) (listof string acyclic))
                               (lambda (ts)
                                 (cond ((null? ts) nil)
                                       ((string=? (substring (car ts) 0 8) "(barrier")
                                        (cons (string-append (substring (car ts) 0 (cut (car ts) 0))
                                                             " (skip))")
                                              (each (cdr ts))))
                                       (else (cons (car ts) (each (cdr ts))))))))
                each)))
    (tagcase ((with cv cv-read-clauses) (fix ts)) (ok c c) (refused why (error why)))))
;; Old: kept across the collections the garbage makes.
(define b1 cell (make-bloblet 0 "a")) (define k1 count (make-bloblet 0 0))
(define b2 cell (make-bloblet 0 "a")) (define k2 count (make-bloblet 0 0))
(define b3 cell (make-bloblet 0 "a")) (define k3 count (make-bloblet 0 0))
(garbage 20000 nil)
(if (native-code?)
    (stores (the puts (native-procedure (code cards #f)))
            (the puts-int (native-procedure (code cards #f))) b1 k1 3000 0)
    3000)
(if (native-code?)
    (stores (the puts-before (native-procedure (code before #f)))
            (the puts-int-before (native-procedure (code before #f))) b2 k2 3000 0)
    3000)
(if (native-code?)
    (stores (the puts-before (native-procedure (code before #t)))
            (the puts-int-before (native-procedure (code before #t))) b3 k3 3000 0)
    3000)
(if (native-code?)
    (stores (the puts-before (native-procedure (code wrong #t)))
            (the puts-int-before (native-procedure (code wrong #t))) b3 k3 3000 0)
    (error "the barrier's skip 1 passed a store that needs the barrier"))
