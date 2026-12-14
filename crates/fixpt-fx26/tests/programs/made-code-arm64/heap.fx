;;; An allocation made in line (`TODO.md` §350, `docs/research/
;;; convention-states.md`), on arm64: `(build n)`, the list `(n … 1)`, each
;;; pair made in line by `fx26:convention-arm64.fx`'s `cva-bump`, or by the
;;; convention's `cons` routine where the nursery has no room, after the
;;; recursive call, so that 100000 frames deep the stack cache flushes them
;;; and returns into them; collections move the heap under it (a small
;;; nursery). The list is summed, after garbage made where its last pairs
;;; are. `made-code-x86_64/heap.fx` is this on x86_64, and in the state
;;; that holds the heap in registers too, which arm64 does not support.
;;; Where this machine runs no native code, the answer it would give.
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
      (string 1) (symbol 2) (vector 3) (bytevector 4) (flonum 5) (bignum 6) (ratnum 7) (closure 8)
      (code 9) (box 10) (record 11) (record-type 12) (port 13) (continuation 14) (values 15)
      (promise 16) (hash-table 17) (environment 18) (primitive 19) (bloblet 32) (cellular-code 33)
      (compiled-code 34) (env-frame 35) (sum 36) (product 37) (cellular-closure 38)
      (cellular-continuation 39) (register-code 40) (native-closure 41) (flat-array 42)
      (eqtable 43) (weak-pair 44) (native-frame 45) (icell 46) (mailbox 47) (keyword 48) (utf8 49)
      (utf8-ascii 50) (utf8-slice 51) (bytes-slice 52)
      (str-slice 53) (mapped-table 54)))
  (closures (kind 41) (code-field 2) (first-free-field 3) (native-when-code-at-least code-lo))
  (code (runs-at reference plus x26) (field-k-before-code 8))
  (frames
    (align 16) (header x29 -8) (link x29 0) (return x29 8)
    (map x29 16
      (live-slots-below 48) (fields-above 48 link return map values) (all-live negative))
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

(define cv (load-input "fx26:convention.fx"))
(define cvt (load-module "fx26:convention-types.fx"))
(define-type convention (select cvt convention))
(define a64 (load-input "fx26:arm64.fx"))
(define cva (load-input "fx26:convention-arm64.fx"))
;; An instruction's words.
(define-type ins (listof int @k))
(define-effect makes (maxeff (read @k) (read @globals) (alloc @k) (alloc @heap) (read @heap) spin))

;; The `k`th of `xs`, from 0; 0 past the end (a first pass's, which has none).
(define* nth (subr (maxeff (read @heap) spin) ((listof int @heap) int) int)
  (lambda (xs k) (cond ((null? xs) 0) ((= k 0) (car xs)) (else (nth (cdr xs) (- k 1))))))
;; The number of `name` in `ns`.
(define* number-of (subr (maxeff (read @globals) spin)
                         ((listof (productof (name string) (number int)) acyclic) string) int)
  (lambda (ns name)
    (cond ((null? ns) -1)
          ((string=? (extract (car ns) name) name) (extract (car ns) number))
          (else (number-of (cdr ns) name)))))

;; `build`, in convention `c`, its instructions placed at `at` (none, the
;; first pass): a frame of three value slots, `n`, its own code bloblet and
;; its closure, which its call is given and a `poll` loses; the stack's
;; limit checked once it is made (`overflow`); fuel (`poll`). Its pair made
;; by `cva-bump`, its car and cdr stored and its reference the address
;; plus the pair's tag, or by `cons`. Scratch: `x15`, `x16`, `x17` and
;; the link, which the frame keeps.
(define* code (subr makes (convention (listof int @heap)) (listof ins @heap))
  (lambda (c at)
    (let* ((rg (extract c registers)) (vs (extract c values)) (fr (extract c frames))
           (rs (extract c routines)) (o (extract rs overflow))
           (fp (extract rg frame)) (lr (extract rg link)) (s (extract rg state))
           (cl (extract rg closure)) (a1 (car (extract rg arguments))) (ret (extract rg result))
           (fixnum (lambda ((k int)) (arithmetic-shift k (extract vs fixnum-shift))))
           (slot (lambda ((k int)) (+ (extract fr values-from) (* 8 k))))
           (size (let ((a (extract fr align)) (b (- (slot 3) (extract fr header))))
                   (* a (quotient (+ b (- a 1)) a))))
           (code-at (- 0 (+ (* (extract vs field-k-before-suffix)
                               (extract (extract c closures) code-field))
                            (extract vs bloblet-past-suffix))))
           (fields (quotient (- (slot 3) (extract fr link)) 8))
           (live (fixnum (+ (arithmetic-shift fields (extract fr fields-above)) 7)))
           (pair-tag (number-of (extract vs tags) "pair"))
           (null (number-of (extract vs immediates) "null"))
           (cons-in (extract (extract rs cons) in))
           (car-reg (car (extract (car cons-in) registers)))
           (cdr-reg (car (extract (car (cdr cons-in)) registers)))
           (ldr (with a64 arm-ldr)) (str (with a64 arm-str)) (lo 3) (ne 1) (sp 31)
           (w (lambda ((x int)) (the ins (cons x nil))))
           ;; A branch at `j` to `t`, in words from itself.
           (to (lambda ((j int) (t int)) (- (nth at t) (nth at j))))
           (b (lambda ((j int) (t int)) (w ((with a64 arm-b) (to j t)))))
           (b-cond (lambda ((k int) (j int) (t int)) (w ((with a64 arm-b-cond) k (to j t)))))
           (pair-at (lambda ((k int)) (+ pair-tag k))))
      (list
       (w ((with a64 arm-sub-imm) sp sp size))                               ;  0  the frame
       (w ((with a64 arm-stp) fp lr sp (- (extract fr link) (extract fr header))))
       (w ((with a64 arm-add-imm) fp sp (- 0 (extract fr header))))
       (w ((with a64 arm-add-imm) 16 sp 0))                                  ;  3  past it?
       (w ((with a64 arm-cmp) 16 (extract rg stack-limit)))
       (b-cond lo 5 39)
       (w ((with a64 arm-ldur) 16 cl code-at))                               ;  6  its code
       (w (str a1 fp (slot 0)))                                              ;  7  n
       (w (str 16 fp (slot 1)))
       (w (str cl fp (slot 2)))                                              ;  9  its closure
       (w ((with a64 arm-movz) 17 (modulo live 65536) 0))                    ; 10  the map
       (w ((with a64 arm-movk) 17 (quotient live 281474976710656) 3))
       (w (str 17 fp (extract fr map)))
       (w ((with a64 arm-subs-imm) (extract rg fuel) (extract rg fuel)       ; 13  fuel
                                   (extract (extract c fuel) subtract)))
       (b-cond lo 14 35)
       (w (ldr a1 fp (slot 0)))                                              ; 15  n
       (w ((with a64 arm-cmp-imm) a1 0))
       (b-cond ne 17 20)
       (w ((with a64 arm-movz) ret null 0))                                  ; 18  ()
       (b 19 32)
       (w ((with a64 arm-sub-imm) a1 a1 (fixnum 1)))                         ; 20
       (w ((with a64 arm-bl) (to 21 0)))                                     ; 21  build
       ((with cva cva-bump) (extract c heap) s 2 15 16 17 (- (nth at 28) (nth at 23)))
       (w (ldr 16 fp (slot 0)))                                              ; 23  car
       (w (str 16 15 (pair-at (extract vs car))))
       (w (str ret 15 (pair-at (extract vs cdr))))                           ; 25  cdr
       (w ((with a64 arm-add-imm) ret 15 pair-tag))
       (b 27 32)
       (w ((with a64 arm-mov) cdr-reg ret))                                  ; 28  `cons`
       (w (ldr car-reg fp (slot 0)))
       (w (ldr 16 s (extract (extract rs cons) entry)))
       (w ((with a64 arm-blr) 16))
       (w ((with a64 arm-ldp) fp lr sp (- (extract fr link) (extract fr header)))) ; 32
       (w ((with a64 arm-add-imm) sp sp size))
       (w (with a64 arm-ret))
       (w (ldr 16 s (extract (extract rs poll) entry)))                      ; 35  `poll`
       (w ((with a64 arm-blr) 16))
       (w (ldr cl fp (slot 2)))
       (b 38 15)
       (w ((with a64 arm-ldur) (extract o code) cl code-at))                 ; 39  `overflow`
       (w ((with a64 arm-movz) (extract o info)
                               (+ (arithmetic-shift 1 (extract o held-at))
                                  (arithmetic-shift 1 (extract o closure-read)))
                               0))
       (w (ldr lr s (extract o entry)))
       (w ((with a64 arm-blr) lr))
       (b 43 6)))))                                                          ; 43

;; Where each of `is` starts, in words from `at`, and where the last ends.
(define* offsets (subr (maxeff (read @k) (read @heap) (alloc @heap) spin)
                       ((listof ins @heap) int) (listof int @heap))
  (lambda (is at)
    (cons at (if (null? is) nil (offsets (cdr is) (+ at (list-length (car is))))))))
;; `i`'s words, then `rest`.
(define* copy (subr (maxeff (read @k) (alloc @heap) spin) (ins (listof int @heap))
                    (listof int @heap))
  (lambda (i rest) (if (null? i) rest (cons (car i) (copy (cdr i) rest)))))
(define* flat (subr (maxeff (read @k) (read @heap) (alloc @heap) spin) ((listof ins @heap))
                    (listof int @heap))
  (lambda (is) (if (null? is) nil (copy (car is) (flat (cdr is))))))
;; The instructions from byte `at` of `b`'s suffix, little-endian.
(define* put-all (subr (maxeff (write @heap) (read @heap) spin)
                      ((bloblet (fields) @heap) int (listof int @heap)) unit)
  (lambda (b at ws)
    (if (null? ws)
        #u
        (let ((w (car ws)))
          (begin (bloblet-set-byte! b at (modulo w 256))
                 (bloblet-set-byte! b (+ at 1) (modulo (quotient w 256) 256))
                 (bloblet-set-byte! b (+ at 2) (modulo (quotient w 65536) 256))
                 (bloblet-set-byte! b (+ at 3) (quotient w 16777216))
                 (put-all b (+ at 4) (cdr ws)))))))

(define-type builder
  (subr (conv arm64-native) (maxeff (alloc @heap) (read @globals) spin) (int)
        (listof int @heap)))
;; The code, placed, then made again with each branch's distance, sealed.
(define* made (subr (maxeff makes (write @heap) (io native)) (convention) builder)
  (lambda (c)
    (let* ((ws (flat (code c (offsets (code c nil) 0))))
           (b (the (bloblet (fields) @heap) (make-bloblet (* 4 (list-length ws))))))
      (begin (put-all b 0 ws) (the builder (native-procedure (seal-code b)))))))
(define* total (subr (maxeff (read @heap) spin) ((listof int @heap) int) int)
  (lambda (xs acc) (if (null? xs) acc (total (cdr xs) (+ acc (car xs))))))
;; Some garbage: `n` new strings, made after a list was built, where its
;; last pairs would be if the heap's next word had not been moved past them.
(define* garbage (subr (maxeff (alloc @heap) (read @heap) spin) (int (listof string @heap)) int)
  (lambda (n acc)
    (if (= n 0) (list-length acc) (garbage (- n 1) (cons (int->string n) acc)))))
;; `n` built by `b`, garbage made, then summed.
(define* built (subr (maxeff (alloc @heap) (read @heap) (read @globals) spin) (builder int) int)
  (lambda (b n) (let* ((xs (b n)) (g (garbage 100 nil))) (+ (total xs 0) (- g 100)))))

(define own convention
  (tagcase ((with cv cv-native)) (ok c c) (refused why (error why))))
(if (native-code?) (built (made own) 100000) 5000050000)
