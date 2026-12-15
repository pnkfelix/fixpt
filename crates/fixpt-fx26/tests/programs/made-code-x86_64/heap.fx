;;; An allocation made in line, in each state of the heap (`TODO.md` §350,
;;; `docs/research/convention-states.md`), on x86_64: `(build n)`, the list
;;; `(n … 1)`, each pair made in line by `fx26:convention-x86_64.fx`'s
;;; `cvx-bump`, or by the convention's `cons` routine where the nursery has
;;; no room, after the recursive call, so that 100000 frames deep the stack
;;; cache flushes them and returns into them. One generator, given two
;;; conventions this machine supports (`native-conventions`): fixpt's own,
;;; its heap's next word in its home, and the one that holds it in `r12`
;;; and `r13`, kept by every call and routine (`held-cons`, `held-poll`,
;;; `held-overflow`). Each made procedure is entered in fixpt's own state
;;; (an entry that takes the heap's next word and limit from their homes
;;; into the registers, calls `build`, and gives the next word back,
;;; `cvx-heap-load` and `cvx-heap-save`): nothing in fixpt's code keeps
;;; them. Collections move the heap under made code (a small nursery);
;;; the list made is summed, after garbage made where its last pairs would
;;; be had the next word not been given back. Where this machine runs no
;;; native code, the answers it would give.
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
      (cellular-continuation 39) (register-code 40) (native-closure 41) (flat-array 42)
      (eqtable 43) (weak-pair 44) (native-frame 45) (icell 46) (mailbox 47) (keyword 48) (utf8 49)
      (utf8-ascii 50) (utf8-slice 51) (bytes-slice 52)
      (str-slice 53) (mapped-table 54)))
  (closures (kind 41) (code-field 2) (first-free-field 3) (native-when-code-at-least code-lo))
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
      (keeps rax rdi rsi r8
        (state reg4) (state reg5) (state reg6) (state reg7) (state reg8) r10 rbx))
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

;; The program types the entry, in fixpt's own state; the convention that
;; holds the heap in registers is read as data only (`states.fx` names it,
;; `TODO.md` §352).

(define cv (load-input "fx26:convention.fx"))
(define cvt (load-module "fx26:convention-types.fx"))
(define-type convention (select cvt convention))
(define x86 (load-input "fx26:x86_64.fx"))
(define cvx (load-input "fx26:convention-x86_64.fx"))
;; An instruction's bytes, as the encoder makes them.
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

;; The code: the entry, in convention `co` (fixpt's own), then `build`, in
;; `ci`, its instructions placed at `at` (none, the first pass). Each a
;; frame of three value slots, `n`, its own code bloblet and its closure,
;; which `build`'s calls are given and a `poll` loses; the stack's
;; limit checked once it is made (`overflow`); fuel (`poll`). `build`'s
;; pair made by `cvx-bump`, its car and cdr stored and its reference the
;; address plus the pair's tag, or by `cons`. Scratch: `r9`, `r11` and
;; `r14`, which no call keeps and `ci`'s heap does not name.
(define* code (subr makes (convention convention (listof int @heap)) (listof ins @heap))
  (lambda (co ci at)
    (let* ((rg (extract co registers)) (vs (extract co values)) (fr (extract co frames))
           (in-state (with cv cv-in-state))
           (fp (extract rg frame)) (s (extract rg state)) (cl (extract rg closure))
           (a1 (car (extract rg arguments))) (ret (extract rg result))
           (fixnum (lambda ((k int)) (arithmetic-shift k (extract vs fixnum-shift))))
           (slot (lambda ((k int)) (+ (extract fr values-from) (* 8 k))))
           (size (let ((a (extract fr align)) (b (- (slot 3) (extract fr header))))
                   (* a (quotient (+ b (- a 1)) a))))
           (code-at (- 0 (+ (* (extract vs field-k-before-suffix)
                               (extract (extract co closures) code-field))
                            (extract vs bloblet-past-suffix))))
           (fields (quotient (- (slot 3) (extract fr link)) 8))
           (live (fixnum (+ (arithmetic-shift fields (extract fr fields-above)) 7)))
           (link-at (- (extract fr link) (extract fr header)))
           (return-at (- (extract fr return) (extract fr header)))
           (pair-tag (number-of (extract vs tags) "pair"))
           (null (number-of (extract vs immediates) "null"))
           (load (with x86 x86-load)) (store (with x86 x86-store))
           (call-m (with x86 x86-call-m)) (jcc (with x86 x86-jcc)) (jmp (with x86 x86-jmp))
           (sub 5) (add 0) (cmp 7) (b 2) (ne 5) (sp 4) (r11 11) (r9 9) (r14 14)
           (to (lambda ((j int) (t int)) (- (nth at t) (nth at (+ j 1)))))
           (with-place (lambda ((op int) (r int) (p int))
                         (if (>= p in-state)
                             ((with x86 x86-alu-rm) op r s (- p in-state))
                             ((with x86 x86-alu) op r p))))
           (fuel (lambda ((c convention))
                   (let ((f (extract (extract c registers) fuel))
                         (k (extract (extract c fuel) subtract)))
                     (if (>= f in-state)
                         ((with x86 x86-alu-mi) sub s (- f in-state) k)
                         ((with x86 x86-alu-imm) sub f k)))))
           ;; The frame made; its limit checked, to `ov`; `n`, the code and
           ;; the closure kept, the map stored; fuel, to `pl`. From
           ;; instruction `j`.
           (prologue (lambda ((c convention) (j int) (ov int) (pl int))
                       (the (listof ins @heap)
                       (list ((with x86 x86-pop) r11)
                             ((with x86 x86-alu-imm) sub sp size)
                             (store sp link-at fp)
                             (store sp return-at r11)
                             ((with x86 x86-lea) fp sp (- 0 (extract fr header)))
                             (with-place cmp sp (extract (extract c registers) stack-limit))
                             (jcc b (to (+ j 6) ov))
                             (load r9 cl code-at)
                             (store fp (slot 0) a1)
                             (store fp (slot 1) r9)
                             (store fp (slot 2) cl)
                             ((with x86 x86-mov-imm) r14 live)
                             (store fp (extract fr map) r14)
                             (fuel c)
                             (jcc b (to (+ j 14) pl))))))
           (epilogue (the (listof ins @heap)
                     (list (load r11 fp (extract fr return))
                           (load fp fp (extract fr link))
                           ((with x86 x86-alu-imm) add sp (- size 8))
                           (store sp 0 r11)
                           ((with x86 x86-ret)))))
           ;; `poll`, the closure taken again, back to `back`; `overflow`,
           ;; which keeps it, back to `again`.
           (outs (lambda ((c convention) (j int) (back int) (again int))
                   (let ((o (extract (extract c routines) overflow)))
                     (the (listof ins @heap)
                     (list (call-m s (extract (extract (extract c routines) poll) entry))
                           (load cl fp (slot 2))
                           (jmp (to (+ j 2) back))
                           (load (extract o code) cl code-at)
                           ((with x86 x86-mov-imm)
                            (extract o info)
                            (+ (arithmetic-shift 1 (extract o held-at))
                               (arithmetic-shift 1 (extract o closure-read))))
                           (call-m s (extract o entry))
                           (jmp (to (+ j 6) again)))))))
           (cons-in (extract (extract (extract ci routines) cons) in))
           (car-reg (car (extract (car cons-in) registers)))
           (cdr-reg (car (extract (car (cdr cons-in)) registers))))
      (append
       ;; The entry, from 0, in `co`: the heap's next word and limit taken
       ;; into `ci`'s registers around the call of `build`.
       (append (prologue co 0 27 24)                                         ;  0
               (append (list ((with cvx cvx-heap-load) (extract ci heap) s r9)  ; 15
                             (load a1 fp (slot 0))
                             ((with x86 x86-call) (to 17 31))                ; 17  build
                             ((with cvx cvx-heap-save) (extract ci heap) s r9 r11))
                       (append epilogue (outs co 24 15 7))))                 ; 19, 24
       ;; `build`, from 31, in `ci`.
       (append (prologue ci 31 70 67)                                        ; 31
               (append
                (list (load a1 fp (slot 0))                                  ; 46  n
                      ((with x86 x86-alu-imm) cmp a1 0)
                      (jcc ne (to 48 51))
                      ((with x86 x86-mov-imm) ret null)                      ; 49  ()
                      (jmp (to 50 62))
                      ((with x86 x86-alu-imm) sub a1 (fixnum 1))             ; 51
                      ((with x86 x86-call) (to 52 31))                       ; 52  build
                      ((with cvx cvx-bump) (extract ci heap) s 2 r14 r9 r11 (to 53 59))
                      (load r9 fp (slot 0))                                  ; 54  car
                      (store r14 (+ pair-tag (extract vs car)) r9)
                      (store r14 (+ pair-tag (extract vs cdr)) ret)          ; 56  cdr
                      ((with x86 x86-lea) ret r14 pair-tag)
                      (jmp (to 58 62))
                      (load car-reg fp (slot 0))                             ; 59  `cons`
                      ((with x86 x86-mov) cdr-reg ret)
                      (call-m s (extract (extract (extract ci routines) cons) entry)))
                (append epilogue (outs ci 67 46 38))))))))                   ; 62, 67

;; Where each of `is` starts, from `at`, and where the last ends.
(define* offsets (subr (maxeff (read @k) (read @heap) (alloc @heap) spin)
                       ((listof ins @heap) int) (listof int @heap))
  (lambda (is at)
    (cons at (if (null? is) nil (offsets (cdr is) (+ at (list-length (car is))))))))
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

(define-type builder
  (subr (conv x86_64-native) (maxeff (alloc @heap) (read @globals) spin) (int)
        (listof int @heap)))
;; The code, placed, then made again with each displacement, sealed.
(define* made (subr (maxeff makes (write @heap) (io native)) (convention convention) builder)
  (lambda (co ci)
    (let* ((bs (flat (code co ci (offsets (code co ci nil) 0))))
           (b (the (bloblet (fields) @heap) (make-bloblet (list-length bs)))))
      (begin (put-all b 0 bs) (the builder (native-procedure (seal-code b)))))))
(define* total (subr (maxeff (read @heap) spin) ((listof int @heap) int) int)
  (lambda (xs acc) (if (null? xs) acc (total (cdr xs) (+ acc (car xs))))))
;; Some garbage: `n` new strings, made after a list was built, where its
;; last pairs would be if the heap's next word had not been given back.
(define* garbage (subr (maxeff (alloc @heap) (read @heap) spin) (int (listof string @heap)) int)
  (lambda (n acc)
    (if (= n 0) (list-length acc) (garbage (- n 1) (cons (int->string n) acc)))))
;; `n` built by `b`, garbage made, then summed.
(define* built (subr (maxeff (alloc @heap) (read @heap) (read @globals) spin) (builder int) int)
  (lambda (b n) (let* ((xs (b n)) (g (garbage 100 nil))) (+ (total xs 0) (- g 100)))))

;; The conventions: fixpt's own, and the one that holds the heap in
;; registers, the third this machine supports.
(define read-conv (subr (maxeff (read @globals) spin) ((listof string acyclic)) convention)
  (lambda (ts) (tagcase ((with cv cv-read-clauses) ts) (ok c c) (refused why (error why)))))
(define all (listof (listof string acyclic) acyclic)
  (the (listof (listof string acyclic) acyclic) (native-conventions)))
(define own convention (read-conv (car all)))
(define held convention (read-conv (car (cdr (cdr all)))))
(define n int 100000)
(if (native-code?) (built (made own own) n) 5000050000)
(if (native-code?) (built (made own held) n) 5000050000)
