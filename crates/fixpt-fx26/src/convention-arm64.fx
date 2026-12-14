;;; A native convention's own operations, emitted for arm64 (`TODO.md`
;;; §347, `docs/research/declared-conventions.md`, "barrier"), as
;;; `convention-x86_64.fx` emits them for x86_64: a store of a value into a
;;; field of a heap object, with the barrier the convention declares, the
;;; cards' or a routine's before the store; and in the checking mode,
;;; every store calling the runtime's `check` (`cva-store-checked`). Its
;;; words, each an instruction.

;; A file of one expression (`load-input`): the module, of no state and
;; given nothing.
(let ((convention-types (load-module "fx26:convention-types.fx"))
      (arm64-types (load-module "fx26:arm64-types.fx")))
  (let ((a64 (load-input "fx26:arm64.fx")))
    (module
(hide (include convention-types) (include arm64-types))

;; What emitting does: read the convention and the encoders, make words.
(define-effect cva-emits (maxeff (read @k) (read @globals) (alloc @k) (read @heap) spin))
;; The link register, which a call writes: the third the test may use.
(define cva-link int 30)

;; One word, as a list.
(define cva-one (subr cva-emits (int) arm-code) (lambda (w) (cons w nil)))
;; `d = n + k`, `k` in reach of one `add` or `sub`.
(define cva-plus (subr cva-emits (int int int) arm-code)
  (lambda (d n k)
    (cva-one (if (< k 0) ((with a64 arm-sub-imm) d n (- 0 k)) ((with a64 arm-add-imm) d n k)))))
;; The term `t` into register `d`, using no other but the link: the field
;; at `[obj + off]`, `v` the value, `st` the state's register.
(define cva-term (subr cva-emits (cv-term int int int int int) arm-code)
  (lambda (t d obj off v st)
    (tagcase t
      (ct-value (n) (cond ((string=? n "new") (cva-one ((with a64 arm-mov) d v)))
                          ((string=? n "old") (cva-one ((with a64 arm-ldur) d obj off)))
                          (else (cva-plus d obj off))))
      (ct-int (k) ((with a64 arm-mov-imm64) d k))
      (ct-tag (g) ((with a64 arm-mov-imm64) d (extract g number)))
      (ct-state (k) (cva-one ((with a64 arm-ldr) d st k)))
      ;; `ubfx d, d, #0, #width`.
      (ct-low (l) (append (cva-term (extract l of) d obj off v st)
                          (cva-one ((with a64 arm-ubfx) d d 0 (extract l width)))))
      ;; `lsr d, d, #shift`; `ldr x30, [st, #table]`; `add d, x30, d`;
      ;; `ldrb wd, [d]`.
      (ct-byte (b) (append (cva-term (extract b of) d obj off v st)
                           (cons ((with a64 arm-lsr-imm) d d (extract b shift))
                                 (cons ((with a64 arm-ldr) cva-link st (extract b table))
                                       (cons ((with a64 arm-add) d cva-link d)
                                             (cva-one ((with a64 arm-ldrb) d d))))))))))
;; The condition under which comparison `op` fails, after `cmp a, b`: `ne`,
;; `eq`, or `hi` (higher, unsigned).
(define cva-fails (subr pure (string) int)
  (lambda (op) (cond ((string=? op "eq") 1) ((string=? op "ne") 0) (else 8))))
;; The condition under which it holds: `eq`, `ne`, or `ls`.
(define cva-holds (subr pure (string) int)
  (lambda (op) (cond ((string=? op "eq") 0) ((string=? op "ne") 1) (else 9))))
;; A constant term's value, or -1 if it is none or out of `cmp`'s
;; immediate's reach (0 to 4095).
(define cva-constant (subr pure (cv-term) int)
  (lambda (t)
    (let ((k (tagcase t (ct-int (n) n) (ct-tag (g) (extract g number)) (else x -1))))
      (if (and (>= k 0) (< k 4096)) k -1))))
;; `cmp ra, b`, `a` already in `ra`: of a constant `b`, an immediate; of
;; any other, `b` into `rb` first.
(define cva-cmp (subr cva-emits (cv-term int int int int int int) arm-code)
  (lambda (b ra rb obj off v st)
    (if (>= (cva-constant b) 0)
        (cva-one ((with a64 arm-cmp-imm) ra (cva-constant b)))
        (append (cva-term b rb obj off v st) (cva-one ((with a64 arm-cmp) ra rb))))))
;; A skip's comparisons, `a` into `ra` and `b` into `rb`, each but the
;; last that fails branching past the skip's end, the last that holds
;; branching `done` words past it (none, a branch there). A branch's
;; offset is from itself.
(define cva-atoms (subr cva-emits (cv-skip int int int int int int int) arm-code)
  (lambda (as done ra rb obj off v st)
    (if (null? as)
        (cva-one ((with a64 arm-b) (+ done 1)))
        (let* ((a (car as))
               (cmp (append (cva-term (extract a a) ra obj off v st)
                            (cva-cmp (extract a b) ra rb obj off v st))))
          (if (null? (cdr as))
              (append cmp (cva-one ((with a64 arm-b-cond) (cva-holds (extract a op)) (+ done 1))))
              (let ((rest (cva-atoms (cdr as) done ra rb obj off v st)))
                (append cmp (cons ((with a64 arm-b-cond) (cva-fails (extract a op))
                                                         (+ (list-length rest) 1))
                                  rest))))))))
;; The skips `ss`, then the routine's call: the field's address and the
;; value in its registers, its entry loaded into the link, which `blr`
;; writes anyway.
(define cva-skips (subr cva-emits (cv-skips cv-before int int int int) arm-code)
  (lambda (ss b obj off v st)
    (let ((ra (extract b slot)) (rb (extract b value)))
      (if (null? ss)
          (append (cva-plus ra obj off)
                  (cons ((with a64 arm-mov) rb v)
                        (cons ((with a64 arm-ldr) cva-link st (extract b entry))
                              (cva-one ((with a64 arm-blr) cva-link)))))
          (let ((rest (cva-skips (cdr ss) b obj off v st)))
            (append (cva-atoms (car ss) (list-length rest) ra rb obj off v st) rest))))))
;; `v` stored into the field at `[obj + off]` of a heap object (`off`
;; within `stur`'s reach, -256 to 255), with the barrier `ba` declares,
;; `st` the state's register. Lost: `t1` and `t2`, for the cards' mark;
;; the routine's registers and the link, for its test and its call, and
;; the flags. None of those may be `obj`, `v` or `st`.
(define cva-store (subr cva-emits (cv-barrier int int int int int int) arm-code)
  (lambda (ba st obj off v t1 t2)
    (let ((store (cva-one ((with a64 arm-stur) v obj off))))
      (tagcase ba
        (cards c (append store
                         (append (cva-plus t1 obj off)
                                 (list ((with a64 arm-lsr-imm) t1 t1 (extract c card-shift))
                                       ((with a64 arm-ldr) t2 st (extract c cards))
                                       ((with a64 arm-add) t2 t2 t1)
                                       ((with a64 arm-movz) t1 (extract c mark) 0)
                                       ((with a64 arm-strb) t1 t2)))))
        (before b (append (cva-skips (extract b skips) b obj off v st) store))))))

;; A skip's comparisons, each that fails branching past the skip's end,
;; `after` words past them.
(define cva-all (subr cva-emits (cv-skip int int int int int int int) arm-code)
  (lambda (as after ra rb obj off v st)
    (if (null? as)
        nil
        (let* ((a (car as))
               (rest (cva-all (cdr as) after ra rb obj off v st))
               (cmp (append (cva-term (extract a a) ra obj off v st)
                            (cva-cmp (extract a b) ra rb obj off v st))))
          (append cmp (cons ((with a64 arm-b-cond) (cva-fails (extract a op))
                                                   (+ (+ (list-length rest) after) 1))
                            rest))))))
;; The skips `ss`, the first numbered `k` (from 1): each that holds puts its
;; number in the check's register and branches to the check's call; none
;; holding, 0 there.
(define cva-checks (subr cva-emits (cv-skips cv-before int int int int int) arm-code)
  (lambda (ss b k obj off v st)
    (let ((ri (extract b check-skip)))
      (if (null? ss)
          (cva-one ((with a64 arm-movz) ri 0 0))
          (let* ((rest (cva-checks (cdr ss) b (+ k 1) obj off v st))
                 (tail (the arm-code
                            (cons ((with a64 arm-movz) ri k 0)
                                  (cva-one ((with a64 arm-b) (+ (list-length rest) 1)))))))
            (append (cva-all (car ss) (list-length tail) (extract b slot) (extract b value)
                             obj off v st)
                    (append tail rest)))))))
;; `cva-store`, in the checking mode: the routine's form calls the
;; runtime's `check` at every store, told which skip held (`cva-checks`),
;; before the store, its entry loaded into the link. Lost besides: the
;; check's register for the skip. Refused for a convention whose runtime
;; offers no check.
(define cva-store-checked (subr cva-emits (cv-barrier int int int int int int) arm-code)
  (lambda (ba st obj off v t1 t2)
    (tagcase ba
      (cards c (cva-store ba st obj off v t1 t2))
      (before b
        (if (extract b checks)
            (append (cva-checks (extract b skips) b 1 obj off v st)
                    (append (cva-plus (extract b slot) obj off)
                            (list ((with a64 arm-mov) (extract b value) v)
                                  ((with a64 arm-ldr) cva-link st (extract b check-entry))
                                  ((with a64 arm-blr) cva-link)
                                  ((with a64 arm-stur) v obj off))))
            (error "cva-store-checked: the convention's runtime offers no check"))))))

;;; ------------------------------------------------------------ the heap
;;; An allocation made in line, and the heap's next word and limit taken
;;; from their homes and given back (`TODO.md` §350), as
;;; `convention-x86_64.fx`'s `cvx-bump`, `cvx-heap-load` and
;;; `cvx-heap-save`; the link a third register they may use.

;; `d` := what place `p` holds, `t` the word it is read through.
(define cva-place-load (subr cva-emits (cv-place int int int) arm-code)
  (lambda (p st d t)
    (cond ((>= (extract p reg) 0) (cva-one ((with a64 arm-mov) d (extract p reg))))
          ((extract p through)
           (list ((with a64 arm-ldr) t st (extract p state)) ((with a64 arm-ldr) d t 0)))
          (else (cva-one ((with a64 arm-ldr) d st (extract p state)))))))
;; Place `p` := `v`, `t` as `cva-place-load`'s.
(define cva-place-store (subr cva-emits (cv-place int int int) arm-code)
  (lambda (p st v t)
    (cond ((>= (extract p reg) 0) (cva-one ((with a64 arm-mov) (extract p reg) v)))
          ((extract p through)
           (list ((with a64 arm-ldr) t st (extract p state)) ((with a64 arm-str) v t 0)))
          (else (cva-one ((with a64 arm-str) v st (extract p state)))))))
;; How far 1 is shifted to make `k`, a power of two.
(define cva-log2 (subr spin (int) int)
  (lambda (k) (if (<= k 1) 0 (+ 1 (cva-log2 (arithmetic-shift k -1))))))
;; `d`, a word's index as place `p` holds it, as an address; as it is, if
;; `p` holds an address. Lost: the link.
(define cva-address (subr cva-emits (cv-place int int) arm-code)
  (lambda (p st d)
    (if (= (extract p scale) 0)
        nil
        (list ((with a64 arm-lsl-imm) d d (cva-log2 (extract p scale)))
              ((with a64 arm-ldr) cva-link st (extract p base))
              ((with a64 arm-add) d d cva-link)))))
;; The reverse: address `d` as the index place `p` holds. Lost: the link.
(define cva-index (subr cva-emits (cv-place int int) arm-code)
  (lambda (p st d)
    (if (= (extract p scale) 0)
        nil
        (list ((with a64 arm-ldr) cva-link st (extract p base))
              ((with a64 arm-sub) d d cva-link)
              ((with a64 arm-lsr-imm) d d (cva-log2 (extract p scale)))))))
;; Room for `words` words, made in line, as `cvx-bump`: if there is none, a
;; branch `miss` words past the end of what this emits. Lost: `t1`, `t2`,
;; the link and the flags.
(define cva-bump (subr cva-emits (cv-heap int int int int int int) arm-code)
  (lambda (h st words d t1 t2 miss)
    (let* ((n (extract (extract h next) at)) (l (extract (extract h limit) at))
           (k (if (= (extract n scale) 0) (* 8 words) words)))
      (if (or (not (extract h stated)) (not (= (extract n scale) (extract l scale)))
              (and (> (extract n scale) 0) (not (= (extract n base) (extract l base))))
              (extract l through))
          (error "cva-bump: the convention states no heap this allocates in")
          (let ((tail (append (cva-place-store n st t2 t1) (cva-address n st d))))
            (append (cva-place-load n st d t1)
                    (append (cva-plus t2 d k)
                            (append (if (>= (extract l reg) 0)
                                        (cva-one ((with a64 arm-cmp) t2 (extract l reg)))
                                        (list ((with a64 arm-ldr) cva-link st (extract l state))
                                              ((with a64 arm-cmp) t2 cva-link)))
                                    (cons ((with a64 arm-b-cond) 8
                                                                 (+ (+ (list-length tail) miss) 1))
                                          tail)))))))))
;; A value the convention holds in a register, taken from its home.
(define cva-held-load (subr cva-emits (cv-held int int) arm-code)
  (lambda (v st t)
    (let ((r (extract (extract v at) reg)))
      (if (and (extract v homed) (>= r 0))
          (append (cva-place-load (extract v home) st r t) (cva-address (extract v home) st r))
          nil))))
;; As `cvx-heap-load`. Lost: `t` and the link.
(define cva-heap-load (subr cva-emits (cv-heap int int) arm-code)
  (lambda (h st t)
    (append (cva-held-load (extract h next) st t) (cva-held-load (extract h limit) st t))))
;; As `cvx-heap-save`. Lost: `t1`, `t2` and the link.
(define cva-heap-save (subr cva-emits (cv-heap int int int) arm-code)
  (lambda (h st t1 t2)
    (let* ((v (extract h next)) (r (extract (extract v at) reg)))
      (if (and (extract v homed) (>= r 0))
          (cons ((with a64 arm-mov) t1 r)
                (append (cva-index (extract v home) st t1)
                        (cva-place-store (extract v home) st t1 t2)))
          nil))))
)))
