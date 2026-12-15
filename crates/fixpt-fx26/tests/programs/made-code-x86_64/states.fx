;;; Procedures of another state called from the program, and the program's
;;; given to them (`TODO.md` §352, `docs/research/convention-states.md`), on
;;; x86_64: `walk`, made code of the convention that holds the heap's next
;;; word and limit in `r12` and `r13` (`native-x86_64-held.conv`, named
;;; here by `define-convention`), `(walk n f)` the list of `(f n)` … `(f 1)`,
;;; each pair made in line after `f` returned (`cvx-bump`), or by the state's
;;; `cons` routine. The checkers convert where states meet: `walk` called by
;;; the program, through an adapter out of its state; `f`, the program's
;;; procedure, given to it through one into it; `walk` as `fx`, as a
;;; `native` procedure (`convention`), and given to a procedure polymorphic
;;; in its argument's convention, whose binder is then `native`; and in a
;;; small procedure's body, which is then never inlined. Run in a
;;; small nursery, so that collections in `f` move the heap under `walk`,
;;; and in a small stack cache, so that `walk`'s frames are flushed and
;;; returned into. Where this machine runs no native code, the answers it
;;; would give.

(define-convention x86_64-held
  (target x86_64)
  (registers
    (arguments rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8))
    (rest-in (state reg8)) (count r10) (result rax) (closure rbx) (link pushed) (frame rbp)
    (pinned
      (state r15) (fuel (state fuel)) (stack-limit (state stack-limit))
      (code-distance (state delta)))
    (lost-across-calls all-but-pinned-and-heap))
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
    (stack-limit 16) (overflow 480) (poll 560) (cons 568) (bloblet 576) (held-cons 696)
    (held-bloblet 704) (held-poll 712) (held-foreign 720) (held-overflow 728) (held-trap 736)
    (reg4 616) (reg5 624) (reg6 632) (reg7 640) (reg8 648))
  (routines
    (foreign
      (entry state held-foreign)
      (in
        (closure rbx) (count r10)
        (arguments rdi rsi r8 (state reg4) (state reg5) (state reg6) (state reg7) (state reg8)))
      (out rax) (may-collect))
    (overflow
      (when rsp below (state stack-limit) after-frame-made) (entry state held-overflow by call)
      (in (code r9) (info r14 (arguments-held 0 8) (closure-read 8) (variadic 9)))
      (keeps rax rdi rsi r8
        (state reg4) (state reg5) (state reg6) (state reg7) (state reg8) r10 rbx))
    (poll (entry state held-poll) (in) (may-collect) (traps-when-spent 1))
    (cons (entry state held-cons) (in (car rdi) (cdr rsi)) (out rax) (may-collect))
    (bloblet
      (entry state held-bloblet) (in (bytes rdi) (fields rsi)) (out rax) (may-collect)
      (makes (kind bloblet) (trailer 1) zeroed) (traps-when-refused 3))
    (trap
      (entry state held-trap) (in (kind r10))
      (kinds
        (1 evaluation-step-limit-exceeded) (2 stack-overflow) (3 a-primitive-failed)
        (4 car-or-cdr-of-a-non-pair) (5 division-by-zero))))
  (fuel (state fuel) (subtract 1) (on entry back-edge) (borrow poll))
  (heap
    (next r12 (home (through (state top)) (index 8 (state words))))
    (limit r13 (home (state alloc-limit) (index 8 (state words)))))
  (barrier (cards state cards) (card-shift 9) (mark 1)))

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


;; `walk`'s code, of convention `ci`, its instructions placed at `at` (none,
;; the first pass). A frame of five value slots: `n`, its own code bloblet,
;; its closure (which a `poll` loses), `f`, and the list made of the rest;
;; the stack's limit checked once it is made (`overflow`); fuel (`poll`).
;; `f` called as native code calls any closure, its count in the count
;; register; the pair of its value and the rest made by `cvx-bump`, or by
;; `cons`. Scratch: `r9`, `r11` and `r14`, which no call keeps and `ci`'s
;; heap does not name.
(define* code (subr makes (convention (listof int @heap)) (listof ins @heap))
  (lambda (ci at)
    (let* ((rg (extract ci registers)) (vs (extract ci values)) (fr (extract ci frames))
           (in-state (with cv cv-in-state))
           (fp (extract rg frame)) (s (extract rg state)) (cl (extract rg closure))
           (a1 (car (extract rg arguments))) (a2 (car (cdr (extract rg arguments))))
           (ret (extract rg result)) (count (extract rg count))
           (fixnum (lambda ((k int)) (arithmetic-shift k (extract vs fixnum-shift))))
           (slot (lambda ((k int)) (+ (extract fr values-from) (* 8 k))))
           (size (let ((a (extract fr align)) (b (- (slot 5) (extract fr header))))
                   (* a (quotient (+ b (- a 1)) a))))
           (code-at (- 0 (+ (* (extract vs field-k-before-suffix)
                               (extract (extract ci closures) code-field))
                            (extract vs bloblet-past-suffix))))
           (fields (quotient (- (slot 5) (extract fr link)) 8))
           (live (fixnum (+ (arithmetic-shift fields (extract fr fields-above)) 31)))
           (link-at (- (extract fr link) (extract fr header)))
           (return-at (- (extract fr return) (extract fr header)))
           (pair-tag (number-of (extract vs tags) "pair"))
           (null (number-of (extract vs immediates) "null"))
           (load (with x86 x86-load)) (store (with x86 x86-store))
           (call-m (with x86 x86-call-m)) (jcc (with x86 x86-jcc)) (jmp (with x86 x86-jmp))
           (mov-imm (with x86 x86-mov-imm))
           (sub 5) (add 0) (cmp 7) (b 2) (ne 5) (sp 4) (r11 11) (r9 9) (r14 14)
           (to (lambda ((j int) (t int)) (- (nth at t) (nth at (+ j 1)))))
           (with-place (lambda ((op int) (r int) (p int))
                         (if (>= p in-state)
                             ((with x86 x86-alu-rm) op r s (- p in-state))
                             ((with x86 x86-alu) op r p))))
           (fuel (let ((f (extract rg fuel)) (k (extract (extract ci fuel) subtract)))
                   (if (>= f in-state)
                       ((with x86 x86-alu-mi) sub s (- f in-state) k)
                       ((with x86 x86-alu-imm) sub f k))))
           (routines (extract ci routines))
           (o (extract routines overflow))
           (cons-in (extract (extract routines cons) in))
           (car-reg (car (extract (car cons-in) registers)))
           (cdr-reg (car (extract (car (cdr cons-in)) registers))))
      (the (listof ins @heap)
      (list
       ;; The frame made, its limit checked; `n`, the code, the closure, `f`
       ;; and the rest (`()` until it is made) kept, the map stored; fuel.
       ((with x86 x86-pop) r11)                                          ;  0
       ((with x86 x86-alu-imm) sub sp size)
       (store sp link-at fp)
       (store sp return-at r11)
       ((with x86 x86-lea) fp sp (- 0 (extract fr header)))
       (with-place cmp sp (extract rg stack-limit))                      ;  5
       (jcc b (to 6 50))                                                 ;  6  overflow
       (load r9 cl code-at)                                              ;  7
       (store fp (slot 0) a1)
       (store fp (slot 1) r9)
       (store fp (slot 2) cl)                                            ; 10
       (store fp (slot 3) a2)
       (mov-imm r14 null)
       (store fp (slot 4) r14)
       (mov-imm r14 live)
       (store fp (extract fr map) r14)                                   ; 15
       fuel
       (jcc b (to 17 47))                                                ; 17  poll
       (load a1 fp (slot 0))                                             ; 18  n
       ((with x86 x86-alu-imm) cmp a1 0)
       (jcc ne (to 20 23))                                               ; 20
       (mov-imm ret null)                                                ;     ()
       (jmp (to 22 42))
       ((with x86 x86-alu-imm) sub a1 (fixnum 1))                        ; 23
       (load a2 fp (slot 3))
       ((with x86 x86-call) (to 25 0))                                   ; 25  walk
       (store fp (slot 4) ret)
       (load a1 fp (slot 0))                                             ; 27  (f n)
       (load cl fp (slot 3))
       (mov-imm count 1)
       (load r9 cl code-at)                                              ; 30
       (with-place add r9 (extract rg code-distance))
       ((with x86 x86-call-r) r9)
       ((with cvx cvx-bump) (extract ci heap) s 2 r14 r9 r11 (to 33 39)) ; 33
       (store r14 (+ pair-tag (extract vs car)) ret)
       (load r9 fp (slot 4))                                             ; 35
       (store r14 (+ pair-tag (extract vs cdr)) r9)
       ((with x86 x86-lea) ret r14 pair-tag)
       (jmp (to 38 42))
       ((with x86 x86-mov) car-reg ret)                                  ; 39  `cons`
       (load cdr-reg fp (slot 4))
       (call-m s (extract (extract routines cons) entry))
       (load r11 fp (extract fr return))                                 ; 42  back
       (load fp fp (extract fr link))
       ((with x86 x86-alu-imm) add sp (- size 8))
       (store sp 0 r11)
       ((with x86 x86-ret))
       (call-m s (extract (extract routines poll) entry))                ; 47  poll
       (load cl fp (slot 2))
       (jmp (to 49 18))
       (load (extract o code) cl code-at)                                ; 50  overflow
       (mov-imm (extract o info)
                (+ (arithmetic-shift 2 (extract o held-at))
                   (arithmetic-shift 1 (extract o closure-read))))
       (call-m s (extract o entry))
       (jmp (to 53 7)))))))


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

;; What `walk` is given, and what it is: of the other state, each.
(define-type given (subr (conv x86_64-held) (maxeff (alloc @heap)) (int) (listof int @heap)))
(define-type walker
  (subr (conv x86_64-held) (maxeff (alloc @heap) (read @globals) spin) (int given)
        (listof (listof int @heap) @heap)))
;; The code, placed, then made again with each displacement, sealed.
(define* made (subr (maxeff makes (write @heap) (io native)) (convention) walker)
  (lambda (ci)
    (let* ((bs (flat (code ci (offsets (code ci nil) 0))))
           (b (the (bloblet (fields) @heap) (make-bloblet (list-length bs)))))
      (begin (put-all b 0 bs) (the walker (native-procedure (seal-code b)))))))
;; The sum of every list's numbers.
(define* total (subr (maxeff (read @heap) spin) ((listof (listof int @heap) @heap) int) int)
  (lambda (xss acc)
    (if (null? xss) acc
        (total (cdr xss) (+ acc (+ (car (car xss)) (car (cdr (car xss)))))))))

(define read-conv (subr (maxeff (read @globals) spin) ((listof string acyclic)) convention)
  (lambda (ts) (tagcase ((with cv cv-read-clauses) ts) (ok c c) (refused why (error why)))))
(define all (listof (listof string acyclic) acyclic)
  (the (listof (listof string acyclic) acyclic) (native-conventions)))
(define n int 20000)
;; `(f k)` is `(k 2k)`: the sum of all, `3 n (n + 1) / 2`.
(define twice (subr (maxeff (alloc @heap)) (int) (listof int @heap))
  (lambda ((k int)) (list k (* 2 k))))
(define want int (quotient (* 3 (* n (+ n 1))) 2))
(define walk walker
  (if (native-code?) (made (read-conv (car (cdr (cdr all)))))
      (the walker (lambda ((k int) (f given)) nil))))
;; Called by the program, given the program's procedure: each converted.
(if (native-code?) (total (walk n twice) 0) want)
;; `twice` made of the other state once, as a value: given to `walk` as it
;; is, and called by the program through an adapter out of that state.
(define held-twice given twice)
(if (native-code?) (total (walk n held-twice) (- (car (held-twice 1)) 1)) want)
;; `walk` as `fx`, and as `native`: each an adapter out of its state.
(define fx-walk (subr (conv fx) (maxeff (alloc @heap) (read @globals) spin) (int given)
                      (listof (listof int @heap) @heap))
  walk)
(if (native-code?) (total (fx-walk n twice) 0) want)
(if (native-code?) (total ((convention native walk) n twice) 0) want)
;; Given to a procedure polymorphic in its argument's convention: the binder
;; solved to `native`, `walk` converted.
(define* apply-to (poly ((c conv))
                    (subr (maxeff (alloc @heap) (read @globals) spin)
                          ((subr (conv c) (maxeff (alloc @heap) (read @globals) spin) (int given)
                                 (listof (listof int @heap) @heap))
                           int)
                          (listof (listof int @heap) @heap)))
  (lambda (g k) (g k twice)))
(if (native-code?) (total (apply-to walk n) 0) want)
;; A small procedure whose body converts: never inlined, so its conversions
;; stay with it (a driver compiling form by form, the REPL in the native
;; convention, would inline it into a later form without them).
(define* walk-twice (subr (maxeff (alloc @heap) (read @globals) spin) (int)
                          (listof (listof int @heap) @heap))
  (lambda (k) (walk k twice)))
(if (native-code?) (total (walk-twice n) 0) want)
