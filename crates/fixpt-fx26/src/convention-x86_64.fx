;;; A native convention's own operations, emitted for x86_64 (`TODO.md`
;;; §347, `docs/research/declared-conventions.md`, "barrier"): what a
;;; generator emits as one operation, made from the convention read as data
;;; (`convention.fx`), so that the generator never composes the barrier
;;; itself and runs wherever the convention it is given is supported.
;;; `convention-arm64.fx` is the same for arm64.
;;;
;;; A store of a value into a field of a heap object, with the barrier the
;;; convention declares (`cv-barrier`): the cards' (the store, then the
;;; card's byte marked), or a routine's before the store (each `skip`'s
;;; comparisons in line, in order, the first that holds going straight to
;;; the store; none, the routine called with the field's address and the
;;; value in its registers; then the store). In the checking mode
;;; (`cvx-store-checked`), every store calls the runtime's `check` routine
;;; instead, told which skip held, which fails where a skip passed a store
;;; the heap needs remembered: a test of the declared skips, store by store.

;; A file of one expression (`load-input`): the module, of no state and
;; given nothing.
(let ((convention-types (load-module "fx26:convention-types.fx"))
      (x86-64-types (load-module "fx26:x86_64-types.fx")))
  (let ((x86 (load-input "fx26:x86_64.fx")))
    (module
(hide (include convention-types) (include x86-64-types))

;; What emitting does: read the convention and the encoders, make bytes.
(define-effect cvx-emits (maxeff (read @k) (read @globals) (alloc @k) (read @heap) spin))

;; The term `t` into register `d`, using no other: the field at `[obj +
;; off]`, `v` the value, `st` the state's register. A `ct-value` not
;; `new` or `old` is the field's address (`slot`).
(define cvx-term (subr cvx-emits (cv-term int int int int int) x86-bytes)
  (lambda (t d obj off v st)
    (tagcase t
      (ct-value (n) (cond ((string=? n "new") ((with x86 x86-mov) d v))
                          ((string=? n "old") ((with x86 x86-load) d obj off))
                          (else ((with x86 x86-lea) d obj off))))
      (ct-int (k) ((with x86 x86-mov-imm) d k))
      (ct-tag (g) ((with x86 x86-mov-imm) d (extract g number)))
      (ct-state (k) ((with x86 x86-load) d st k))
      ;; `and d, 2^width - 1`.
      (ct-low (l) (append (cvx-term (extract l of) d obj off v st)
                          ((with x86 x86-alu-imm) 4 d
                                                  (- (arithmetic-shift 1 (extract l width)) 1))))
      ;; `shr d, shift`; `add d, [st + table]`; `movzx d, byte [d]`.
      (ct-byte (b) (append (cvx-term (extract b of) d obj off v st)
                           (append ((with x86 x86-shift-imm) 5 d (extract b shift))
                                   (append ((with x86 x86-alu-rm) 0 d st (extract b table))
                                           ((with x86 x86-load8) d d 0))))))))
;; The condition under which comparison `op` fails, after `cmp a, b`: `ne`,
;; `e`, or `a` (above, unsigned).
(define cvx-fails (subr pure (string) int)
  (lambda (op) (cond ((string=? op "eq") 5) ((string=? op "ne") 4) (else 7))))
;; The condition under which it holds: `e`, `ne`, or `be`.
(define cvx-holds (subr pure (string) int)
  (lambda (op) (cond ((string=? op "eq") 4) ((string=? op "ne") 5) (else 6))))
;; A constant term's value, or -1 if it is none or out of a signed 32-bit
;; immediate's reach.
(define cvx-constant (subr pure (cv-term) int)
  (lambda (t)
    (let ((k (tagcase t (ct-int (n) n) (ct-tag (g) (extract g number)) (else x -1))))
      (if (and (>= k 0) (< k 2147483648)) k -1))))
;; `cmp ra, b`, `a` already in `ra`: of a constant `b`, an immediate; of
;; any other, `b` into `rb` first.
(define cvx-cmp (subr cvx-emits (cv-term int int int int int int) x86-bytes)
  (lambda (b ra rb obj off v st)
    (if (>= (cvx-constant b) 0)
        ((with x86 x86-alu-imm) 7 ra (cvx-constant b))
        (append (cvx-term b rb obj off v st) ((with x86 x86-alu) 7 ra rb)))))
;; A skip's comparisons, `a` into `ra` and `b` into `rb`, each but the
;; last that fails jumping past the skip's end, the last that holds
;; jumping `done` bytes past it (none, a jump there).
(define cvx-atoms (subr cvx-emits (cv-skip int int int int int int int) x86-bytes)
  (lambda (as done ra rb obj off v st)
    (if (null? as)
        ((with x86 x86-jmp) done)
        (let* ((a (car as))
               (cmp (append (cvx-term (extract a a) ra obj off v st)
                            (cvx-cmp (extract a b) ra rb obj off v st))))
          (if (null? (cdr as))
              (append cmp ((with x86 x86-jcc) (cvx-holds (extract a op)) done))
              (let ((rest (cvx-atoms (cdr as) done ra rb obj off v st)))
                (append cmp (append ((with x86 x86-jcc) (cvx-fails (extract a op))
                                                        (list-length rest))
                                    rest))))))))
;; The skips `ss`, then the routine's call: the field's address and the
;; value in its registers, called through its entry in the state.
(define cvx-skips (subr cvx-emits (cv-skips cv-before int int int int) x86-bytes)
  (lambda (ss b obj off v st)
    (let ((ra (extract b slot)) (rb (extract b value)))
      (if (null? ss)
          (append ((with x86 x86-lea) ra obj off)
                  (append ((with x86 x86-mov) rb v) ((with x86 x86-call-m) st (extract b entry))))
          (let ((rest (cvx-skips (cdr ss) b obj off v st)))
            (append (cvx-atoms (car ss) (list-length rest) ra rb obj off v st) rest))))))
;; `v` stored into the field at `[obj + off]` of a heap object, with the
;; barrier `ba` declares, `st` the state's register. Lost: `t1` and `t2`,
;; for the cards' mark; the routine's registers, for its test and its
;; call, and the flags. None of those may be `obj`, `v` or `st`.
(define cvx-store (subr cvx-emits (cv-barrier int int int int int int) x86-bytes)
  (lambda (ba st obj off v t1 t2)
    (let ((store ((with x86 x86-store) obj off v)))
      (tagcase ba
        (cards c (append store
                         (append ((with x86 x86-lea) t1 obj off)
                                 (append ((with x86 x86-shift-imm) 5 t1 (extract c card-shift))
                                         (append ((with x86 x86-load) t2 st (extract c cards))
                                                 ((with x86 x86-store8-imm) t2 t1 1 0
                                                                            (extract c mark)))))))
        (before b (append (cvx-skips (extract b skips) b obj off v st) store))))))

;; A skip's comparisons, each that fails jumping past the skip's end,
;; `after` bytes past them.
(define cvx-all (subr cvx-emits (cv-skip int int int int int int int) x86-bytes)
  (lambda (as after ra rb obj off v st)
    (if (null? as)
        nil
        (let* ((a (car as))
               (rest (cvx-all (cdr as) after ra rb obj off v st))
               (cmp (append (cvx-term (extract a a) ra obj off v st)
                            (cvx-cmp (extract a b) ra rb obj off v st))))
          (append cmp (append ((with x86 x86-jcc) (cvx-fails (extract a op))
                                                  (+ (list-length rest) after))
                              rest))))))
;; The skips `ss`, the first numbered `k` (from 1): each that holds puts its
;; number in the check's register and jumps to the check's call; none
;; holding, 0 there.
(define cvx-checks (subr cvx-emits (cv-skips cv-before int int int int int) x86-bytes)
  (lambda (ss b k obj off v st)
    (let ((ri (extract b check-skip)))
      (if (null? ss)
          ((with x86 x86-mov-imm) ri 0)
          (let* ((rest (cvx-checks (cdr ss) b (+ k 1) obj off v st))
                 (tail (append ((with x86 x86-mov-imm) ri k)
                               ((with x86 x86-jmp) (list-length rest)))))
            (append (cvx-all (car ss) (list-length tail) (extract b slot) (extract b value)
                             obj off v st)
                    (append tail rest)))))))
;; `cvx-store`, in the checking mode: the routine's form calls the
;; runtime's `check` at every store, told which skip held (`cvx-checks`),
;; before the store. Lost besides: the check's register for the skip.
;; Refused for a convention whose runtime offers no check.
(define cvx-store-checked (subr cvx-emits (cv-barrier int int int int int int) x86-bytes)
  (lambda (ba st obj off v t1 t2)
    (tagcase ba
      (cards c (cvx-store ba st obj off v t1 t2))
      (before b
        (if (extract b checks)
            (append (cvx-checks (extract b skips) b 1 obj off v st)
                    (append ((with x86 x86-lea) (extract b slot) obj off)
                            (append ((with x86 x86-mov) (extract b value) v)
                                    (append ((with x86 x86-call-m) st (extract b check-entry))
                                            ((with x86 x86-store) obj off v)))))
            (error "cvx-store-checked: the convention's runtime offers no check"))))))

;;; ------------------------------------------------------------ the heap
;;; An allocation made in line (`TODO.md` §350, `cv-heap`), and the heap's
;;; next word and limit, where the convention holds them in registers,
;;; taken from their homes and given back (`docs/research/
;;; convention-states.md`, Q6): what a routine of the convention does
;;; around its work (`fixpt_native`'s `held_save` and `held_load`), and an
;;; entry from code of another state around what it calls.

;; `d` := what place `p` holds, `t` the word it is read through.
(define cvx-place-load (subr cvx-emits (cv-place int int int) x86-bytes)
  (lambda (p st d t)
    (cond ((>= (extract p reg) 0) ((with x86 x86-mov) d (extract p reg)))
          ((extract p through)
           (append ((with x86 x86-load) t st (extract p state)) ((with x86 x86-load) d t 0)))
          (else ((with x86 x86-load) d st (extract p state))))))
;; Place `p` := `v`, `t` as `cvx-place-load`'s.
(define cvx-place-store (subr cvx-emits (cv-place int int int) x86-bytes)
  (lambda (p st v t)
    (cond ((>= (extract p reg) 0) ((with x86 x86-mov) (extract p reg) v))
          ((extract p through)
           (append ((with x86 x86-load) t st (extract p state)) ((with x86 x86-store) t 0 v)))
          (else ((with x86 x86-store) st (extract p state) v)))))
;; How far 1 is shifted to make `k`, a power of two.
(define cvx-log2 (subr spin (int) int)
  (lambda (k) (if (<= k 1) 0 (+ 1 (cvx-log2 (arithmetic-shift k -1))))))
;; `d`, a word's index as place `p` holds it, as an address: shifted by
;; its scale, plus the state's word at its base; as it is, if `p` holds an
;; address.
(define cvx-address (subr cvx-emits (cv-place int int) x86-bytes)
  (lambda (p st d)
    (if (= (extract p scale) 0)
        nil
        (append ((with x86 x86-shift-imm) 4 d (cvx-log2 (extract p scale)))
                ((with x86 x86-alu-rm) 0 d st (extract p base))))))
;; The reverse: address `d` as the index place `p` holds.
(define cvx-index (subr cvx-emits (cv-place int int) x86-bytes)
  (lambda (p st d)
    (if (= (extract p scale) 0)
        nil
        (append ((with x86 x86-alu-rm) 5 d st (extract p base))
                ((with x86 x86-shift-imm) 5 d (cvx-log2 (extract p scale)))))))
;; Room for `words` words, made in line: the first's address in `d`, the
;; heap's next word moved past them; if there is none, a jump `miss` bytes
;; past the end of what this emits, nothing moved, for the generator's
;; call of the routine. Lost: `t1`, `t2` and the flags; none of them may be
;; `d`, `st`, or a register the `heap` clause names. Refused for a
;; convention that states no heap, or whose next word and limit are not
;; alike (both addresses, or both indexes of one base), or whose limit is
;; read through a word. What is made is the generator's to fill, whole,
;; before anything that may collect.
(define cvx-bump (subr cvx-emits (cv-heap int int int int int int) x86-bytes)
  (lambda (h st words d t1 t2 miss)
    (let* ((n (extract (extract h next) at)) (l (extract (extract h limit) at))
           (k (if (= (extract n scale) 0) (* 8 words) words)))
      (if (or (not (extract h stated)) (not (= (extract n scale) (extract l scale)))
              (and (> (extract n scale) 0) (not (= (extract n base) (extract l base))))
              (extract l through))
          (error "cvx-bump: the convention states no heap this allocates in")
          (let ((tail (append (cvx-place-store n st t2 t1) (cvx-address n st d))))
            (append (cvx-place-load n st d t1)
                    (append ((with x86 x86-lea) t2 d k)
                            (append (if (>= (extract l reg) 0)
                                        ((with x86 x86-alu) 7 t2 (extract l reg))
                                        ((with x86 x86-alu-rm) 7 t2 st (extract l state)))
                                    (append ((with x86 x86-jcc) 7 (+ (list-length tail) miss))
                                            tail)))))))))
;; A value the convention holds in a register, taken from its home.
(define cvx-held-load (subr cvx-emits (cv-held int int) x86-bytes)
  (lambda (v st t)
    (let ((r (extract (extract v at) reg)))
      (if (and (extract v homed) (>= r 0))
          (append (cvx-place-load (extract v home) st r t) (cvx-address (extract v home) st r))
          nil))))
;; The heap's next word and limit, where the convention holds them in
;; registers, taken from their homes: before code of the convention runs,
;; entered from code that keeps the heap there. Lost: `t`.
(define cvx-heap-load (subr cvx-emits (cv-heap int int) x86-bytes)
  (lambda (h st t)
    (append (cvx-held-load (extract h next) st t) (cvx-held-load (extract h limit) st t))))
;; The heap's next word, where the convention holds it in a register, given
;; back to its home: before a return to code that keeps the heap there.
;; The limit is never written by code, so there is nothing of it to give
;; back. Lost: `t1` and `t2`.
(define cvx-heap-save (subr cvx-emits (cv-heap int int int) x86-bytes)
  (lambda (h st t1 t2)
    (let* ((v (extract h next)) (r (extract (extract v at) reg)))
      (if (and (extract v homed) (>= r 0))
          (append ((with x86 x86-mov) t1 r)
                  (append (cvx-index (extract v home) st t1)
                          (cvx-place-store (extract v home) st t1 t2)))
          nil))))
)))
