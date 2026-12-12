;;; A store into an object made code is given, with the barrier its
;;; convention declares (`TODO.md` §347, `docs/research/
;;; declared-conventions.md`, "barrier"), on x86_64: `(put! b v)` stores
;;; `v` into field 0 of bloblet `b` by `fx26:convention-x86_64.fx`'s
;;; `cvx-store`, one operation, made from the convention read as data. The
;;; same generator, given each of the two conventions this implementation
;;; supports (`native-conventions`), makes code for each: the one whose
;;; barrier marks a card after the store, and the one whose barrier calls a
;;; routine before it unless a test in line says nothing is needed, both
;;; declared here. Each `put!` stores new strings, and fixnums, into a
;;; bloblet that collections have made old, collections between; a store
;;; the barrier did not remember would leave the field stale after a minor
;;; collection. Then the checking mode (`cvx-store-checked`): every store
;;; calls the runtime's `check`, told which skip held, which agrees with
;;; the declared skips, and fails at the first store where a fast path
;;; that always skips (a wrong one, read as data) passed a store the heap
;;; needs remembered. Where this machine runs no native code, the answers
;;; it would give. `made-code-arm64/barrier.fx` is this on arm64.

(define-convention x86_64-native
  (target x86_64)
  (registers
    (arguments rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8))
    (rest-in (state reg8)) (count r10) (result rax) (closure rbx) (link pushed) (frame rbp)
    (pinned
      (state r15) (fuel (state fuel)) (stack-limit (state stack-limit))
      (code-distance (state delta)))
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
      (string 1) (symbol 2) (vector 3) (bytevector 4) (flonum 5) (bignum 6) (ratnum 7) (closure 8)
      (code 9) (box 10) (record 11) (record-type 12) (port 13) (continuation 14) (values 15)
      (promise 16) (hash-table 17) (environment 18) (primitive 19) (bloblet 32) (cellular-code 33)
      (compiled-code 34) (env-frame 35) (sum 36) (product 37) (cellular-closure 38)
      (cellular-continuation 39) (register-code 40) (native-closure 41) (flat-array 42) (eqtable 43)
      (weak-pair 44) (native-frame 45) (icell 46) (mailbox 47) (keyword 48) (utf8 49)
      (utf8-ascii 50) (utf8-slice 51) (bytes-slice 52) (str-slice 53) (mapped-table 54)))
  (closures (kind 41) (code-field 2) (first-free-field 3) (code-always-runs))
  (code (runs-at reference plus (state delta)) (field-k-before-code 8))
  (frames
    (align 16) (header rbp -8) (link rbp 0) (return rbp 8)
    (map rbp 16 (live-slots-below 48) (fields-above 48 link return map values) (all-live negative))
    (values-from rbp 24) (raw-after-values) (keeps-its-code)
    (map-stored-before calls routines-that-collect)
    (made pop return sub rsp store rbp rsp 8 store return rsp 16 lea rbp rsp 8) (stub 32))
  (state
    (fuel 24) (reserve 552) (trap 32) (pc 40) (args 48) (nargs 192) (aux 184) (callout 112)
    (rust-sp 0) (native-sp 136) (fp 144) (top 152) (words 160) (alloc-limit 168) (code 176)
    (clo 200) (delta 208) (code-lo 216) (trap-stub 280) (foreign 288) (closure 296) (cards 304)
    (stack-limit 16) (overflow 480) (poll 560) (cons 568) (bloblet 576) (reg4 616) (reg5 624)
    (reg6 632) (reg7 640) (reg8 648))
  (routines
    (foreign
      (entry state foreign)
      (in
        (closure rbx) (count r10)
        (arguments rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8)))
      (out rax) (may-collect))
    (overflow
      (when rsp below (state stack-limit) after-frame-made) (entry state overflow by call)
      (in (code r9) (info r14 (arguments-held 0 8) (closure-read 8) (variadic 9)))
      (keeps
        rax rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8) r10 rbx))
    (poll (entry state poll) (in) (may-collect) (traps-when-spent 1))
    (cons (entry state cons) (in (car rdi) (cdr rsi)) (out rax) (may-collect))
    (bloblet
      (entry state bloblet) (in (bytes rdi) (fields rsi)) (out rax) (may-collect)
      (makes (kind bloblet) (trailer 1) zeroed) (traps-when-refused 3))
    (trap
      (entry state trap-stub) (in (kind r10))
      (kinds
        (1 evaluation-step-limit-exceeded) (2 stack-overflow) (3 a-primitive-failed)
        (4 car-or-cdr-of-a-non-pair) (5 division-by-zero))))
  (fuel (state fuel) (subtract 1) (on entry back-edge) (borrow poll))
  (barrier (cards state cards) (card-shift 9) (mark 1)))

(define-convention x86_64-before
  (target x86_64)
  (registers
    (arguments rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8))
    (rest-in (state reg8)) (count r10) (result rax) (closure rbx) (link pushed) (frame rbp)
    (pinned
      (state r15) (fuel (state fuel)) (stack-limit (state stack-limit))
      (code-distance (state delta)))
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
  (code (runs-at reference plus (state delta)) (field-k-before-code 8))
  (frames
    (align 16) (header rbp -8) (link rbp 0) (return rbp 8)
    (map
      rbp 16 (live-slots-below 48) (fields-above 48 link return map values) (all-live negative))
    (values-from rbp 24) (raw-after-values) (keeps-its-code)
    (map-stored-before calls routines-that-collect)
    (made pop return sub rsp store rbp rsp 8 store return rsp 16 lea rbp rsp 8) (stub 32))
  (state
    (fuel 24) (reserve 552) (trap 32) (pc 40) (args 48) (nargs 192) (aux 184) (callout 112)
    (rust-sp 0) (native-sp 136) (fp 144) (top 152) (words 160) (alloc-limit 168) (code 176)
    (clo 200) (delta 208) (code-lo 216) (trap-stub 280) (foreign 288) (closure 296) (cards 304)
    (stack-limit 16) (overflow 480) (poll 560) (cons 568) (bloblet 576) (gens 656) (remember 680)
    (check 688) (reg4 616) (reg5 624) (reg6 632) (reg7 640) (reg8 648))
  (routines
    (foreign
      (entry state foreign)
      (in
        (closure rbx) (count r10)
        (arguments rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8)))
      (out rax) (may-collect))
    (overflow
      (when rsp below (state stack-limit) after-frame-made) (entry state overflow by call)
      (in (code r9) (info r14 (arguments-held 0 8) (closure-read 8) (variadic 9)))
      (keeps
        rax rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8) r10 rbx))
    (poll (entry state poll) (in) (may-collect) (traps-when-spent 1))
    (cons (entry state cons) (in (car rdi) (cdr rsi)) (out rax) (may-collect))
    (bloblet
      (entry state bloblet) (in (bytes rdi) (fields rsi)) (out rax) (may-collect)
      (makes (kind bloblet) (trailer 1) zeroed) (traps-when-refused 3))
    (trap
      (entry state trap-stub) (in (kind r10))
      (kinds
        (1 evaluation-step-limit-exceeded) (2 stack-overflow) (3 a-primitive-failed)
        (4 car-or-cdr-of-a-non-pair) (5 division-by-zero))))
  (fuel (state fuel) (subtract 1) (on entry back-edge) (borrow poll))
  (barrier
    (before-store (entry state remember) (in (slot r11) (value r9)) (keeps general))
    (check (entry state check) (in (slot r11) (value r9) (skip r10)) (keeps general))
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
(define x86 (load-input "fx26:x86_64.fx"))
(define cvx (load-input "fx26:convention-x86_64.fx"))
(define-type ins (listof int @k))
(define-effect makes (maxeff (read @k) (read @globals) (alloc @k) (alloc @heap) (read @heap) spin))

;; `(put! b v)` for convention `c`, a leaf: `v`, the second argument,
;; stored into field 0 of `b`, the first, with the convention's barrier,
;; in the checking mode if `checked`; `v` returned. Scratch for the
;; cards' mark: `r9` and `r11`.
(define* put-code (subr makes (convention bool) (listof ins @heap))
  (lambda (c checked)
    (let* ((rg (extract c registers)) (vs (extract c values))
           (b (car (extract rg arguments))) (v (car (cdr (extract rg arguments))))
           (field0 (- 0 (+ (* (extract vs field-k-before-suffix) 2)
                           (extract vs bloblet-past-suffix)))))
      (list (if checked
                ((with cvx cvx-store-checked) (extract c barrier) (extract rg state) b field0 v
                                              9 11)
                ((with cvx cvx-store) (extract c barrier) (extract rg state) b field0 v 9 11))
            ((with x86 x86-mov) (extract rg result) v)
            ((with x86 x86-ret))))))
;; `i`'s bytes, then `rest`.
(define* copy (subr (maxeff (read @k) (alloc @heap) spin) (ins (listof int @heap))
                    (listof int @heap))
  (lambda (i rest) (if (null? i) rest (cons (car i) (copy (cdr i) rest)))))
(define* flat (subr (maxeff (read @k) (read @heap) (alloc @heap) spin) ((listof ins @heap))
                    (listof int @heap))
  (lambda (is) (if (null? is) nil (copy (car is) (flat (cdr is))))))
;; The bytes from byte `at` of `b`'s suffix.
(define* put-all (subr (maxeff (write @heap) (read @heap) spin)
                      ((bloblet (fields) @heap) int (listof int @heap)) unit)
  (lambda (b at bs)
    (if (null? bs) #u (begin (bloblet-set-byte! b at (car bs)) (put-all b (+ at 1) (cdr bs))))))
;; The code, sealed.
(define* code (subr (maxeff makes (write @heap) (io native)) (convention bool)
                    (bloblet (fields) @heap))
  (lambda (c checked)
    (let* ((bs (flat (put-code c checked)))
           (b (the (bloblet (fields) @heap) (make-bloblet (list-length bs)))))
      (begin (put-all b 0 bs) (seal-code b)))))

(define-type cell (bloblet (fields string) @heap))
(define-type count (bloblet (fields int) @heap))
;; Both native procedures, called alike: the conventions differ only in
;; what the code does at a store.
(define-type puts (subr (conv x86_64-native) (write @heap) (cell string) string))
(define-type puts-before (subr (conv x86_64-before) (write @heap) (cell string) string))
(define-type puts-int (subr (conv x86_64-native) (write @heap) (count int) int))
(define-type puts-int-before (subr (conv x86_64-before) (write @heap) (count int) int))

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
