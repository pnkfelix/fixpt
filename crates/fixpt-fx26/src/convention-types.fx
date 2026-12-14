;;; The types of `convention.fx`: a native convention as data a generator
;;; reads (`TODO.md` §97, `docs/research/declared-conventions.md`, step 6).
;;; A place is a register's number: arm64's `x0` 0 to `x30` 30, `sp` 31;
;;; x86_64's as the hardware numbers them, `rax` 0 to `r15` 15 (`rsp` 4);
;;; or, where a machine keeps it in the state, `cv-in-state` (4096) plus
;;; the offset of the state's field; or -2, `pushed`, a return address on
;;; the stack's top. An offset in the state is in bytes from the state's
;;; register; a frame's are from the frame's register. A module file of no
;;; state, which `convention.fx` loads, and so may its clients, to name the
;;; types.

;; A text read: a name, an integer, or a list of them.
(define-datatype cv-sx (cx-name string) (cx-int int) (cx-list (listof cv-sx acyclic)))
(define-type cv-sxs (listof cv-sx acyclic))
;; What reading does: read the module's procedures, and count down.
(define-effect cvr (maxeff (read @globals) spin))
;; A text read from a place in a string, and the place after it.
(define-type cv-at (productof (x cv-sx) (at int)))
(define-type cv-sxs-at (productof (xs cv-sxs) (at int)))

;; Names and their numbers, in the declaration's order: tags, immediates,
;; kinds, a trap's kinds.
(define-type cv-names (listof (productof (name string) (number int)) acyclic))
(define-type cv-ints (listof int acyclic))
(define-type cv-strs (listof string acyclic))
;; Roles and their places: a routine's inputs.
(define-type cv-regs (listof (productof (name string) (registers cv-ints)) acyclic))

(define-type cv-registers
  (productof (arguments cv-ints) (rest-in int) (count int) (result int) (closure int)
             (link int) (frame int)
             ;; Pinned (or in the state, x86_64's but `state`): never
             ;; changed by code, but fuel as `cv-fuel` says.
             (state int) (fuel int) (stack-limit int) (code-distance int)))

;; A header's field: its first bit and its width.
(define-type cv-bits (listof (productof (name string) (at int) (width int)) acyclic))
(define-type cv-values
  (productof (tags cv-names) (fixnum-shift int) (fixnum-bits int) (immediates cv-names)
             (char-subtag int) (char-payload-shift int)
             ;; A pair's fields, from its reference.
             (car int) (cdr int)
             ;; A bloblet's reference: its suffix plus this, the tag; field
             ;; `k` is `8k` + this before the suffix.
             (bloblet-past-suffix int) (field-k-before-suffix int)
             (header cv-bits) (kinds cv-names)))

;; `code-field` is the code bloblet's. With `code-always-runs` (the clause
;; `(code-always-runs)`, `docs/research/code-stubs.md`), its code runs,
;; native code or a stub that enters `foreign`. Else it is native code when
;; at or past the state's field at `native-when-code-at-least`, and the
;; callee is called through `foreign` when it is not: a test that holds
;; still where the code always runs, so that field is the state's
;; `code-lo` then, for a generator written before.
(define-type cv-closures
  (productof (kind int) (code-field int) (first-free-field int)
             (native-when-code-at-least int) (code-always-runs bool)))

;; A code bloblet's code runs at its reference plus the code distance's
;; register; field `k` is `8k` + this before its first instruction.
(define-type cv-code (productof (field-k-before-code int)))

;; A frame, from its register: its header, link, return, stack map and
;; first value slot. A map's bit `k` below `live-below` is value slot `k`
;; live; above `fields-above`, the count of the frame's fields; negative,
;; every value live. `stub` is a stub's frame's size.
(define-type cv-frames
  (productof (align int) (header int) (link int) (return int) (map int) (values-from int)
             (live-below int) (fields-above int) (stub int)))

;; The state's fields that code reads or writes, by offset; `reg4` is
;; x86_64's REG4, REG5 … REG8 the four words after it, 0 where a machine
;; has none (arm64, whose are registers). `names`, every field the
;; declaration names, in its order, these and any other (a barrier's, say),
;; which a place in the state is named by.
(define-type cv-state
  (productof (fuel int) (reserve int) (trap int) (pc int) (args int) (nargs int) (aux int)
             (callout int) (rust-sp int) (native-sp int) (fp int) (top int) (words int)
             (alloc-limit int) (code int) (clo int) (delta int) (code-lo int) (trap-stub int)
             (foreign int) (closure int) (cards int) (stack-limit int) (overflow int) (poll int)
             (cons int) (bloblet int) (reg4 int) (names cv-names)))

;; A routine: its entry's offset in the state, called by `blr` (by `call`
;; on x86_64); its inputs, each a role and its places; its output's place,
;; -1 for none; whether it may collect.
(define-type cv-routine
  (productof (entry int) (in cv-regs) (out int) (may-collect bool)))
;; `overflow`, when `sp` is below the stack's limit once a frame is made:
;; its entry called with the return in `x30` (pushed, on x86_64), the code
;; bloblet in
;; `code`, in `info` the arguments held (`held-width` bits from `held-at`),
;; whether the closure was read and whether the procedure is variadic (bits
;; `closure-read`, `variadic`). It keeps the registers in `keeps`.
(define-type cv-overflow
  (productof (entry int) (code int) (info int) (held-at int) (held-width int)
             (closure-read int) (variadic int) (keeps cv-ints)))
;; `trap`: its kind in `kind`, each kind's number and name.
(define-type cv-trap (productof (entry int) (kind int) (kinds cv-names)))
(define-type cv-routines
  (productof (foreign cv-routine) (overflow cv-overflow) (poll cv-routine) (cons cv-routine)
             (bloblet cv-routine) (trap cv-trap)))

;; Fuel: in the place `register`, less `subtract` on entry and on a back
;; edge; below zero, a call of `poll`.
(define-type cv-fuel (productof (register int) (subtract int)))
;; A store of a value into a heap object's field, and its barrier
;; (`TODO.md` §347): `cards`, after the store, `mark` stored at the card
;; table (at `cards` in the state) plus the field's address shifted right
;; by `card-shift`; or `before`, a routine called before the store unless
;; a test in line says nothing is needed.
(define-type cv-cards (productof (cards int) (card-shift int) (mark int)))
;; A barrier's test reads terms: `new`, the value to be stored, `old`, what
;; the field holds, `slot`, its address (a `ct-value` of one of those
;; names); an integer; a tag's number, by its name; a word of the state, by
;; its offset; the low `width` bits of a term; the byte of a table (a word
;; of the state, by its offset) at a term shifted right by `shift`, a
;; table biased as the card table is.
(define-datatype cv-term
  (ct-value string) (ct-int int) (ct-tag (productof (name string) (number int))) (ct-state int)
  (ct-low (productof (of cv-term) (width int)))
  (ct-byte (productof (table int) (of cv-term) (shift int))))
;; A comparison, `op` "eq", "ne" or "le" (unsigned): `a` and `b`, equal,
;; not, `a` no more than `b`.
(define-type cv-atom (productof (op string) (a cv-term) (b cv-term)))
;; A `skip`: the routine is not called when all its comparisons hold; the
;; skips, tried in order, the first that holds deciding.
(define-type cv-skip (listof cv-atom acyclic))
(define-type cv-skips (listof cv-skip acyclic))
;; The routine: its entry's offset in the state, called before the store,
;; the field's address in `slot` and the value in `value`; it keeps
;; `keeps`, "all" registers or every "general" one (none of the
;; floating-point ones), but what the call itself writes (arm64's `x30`),
;; and never collects. With `checks`, the runtime offers a routine that
;; checks what the skips decided, for code made in the checking mode: its
;; entry, called as the routine is, given the same and, in `check-skip`,
;; which skip held, counted from 1, or 0 if none; it fails if a skip passed
;; a store the heap needs remembered, and does the routine's work if none
;; held. Then the skips.
(define-type cv-before
  (productof (entry int) (slot int) (value int) (keeps string) (checks bool) (check-entry int)
             (check-skip int) (check-keeps string) (skips cv-skips)))
(define-type cv-barrier (sumof (cards cv-cards) (before cv-before)))

;; Where the heap's next free word and its limit are (`TODO.md` §350,
;; `docs/research/convention-states.md`), for an allocation made in line:
;; `next + bytes <= limit`, the object written from `next` and `next` moved
;; past it; else the `cons` or `bloblet` routine. A place: a register's
;; number (`reg`); or -1, and a word of the state (`state`, its offset),
;; or the word that word points to (`through`). A place that holds a word's
;; index holds an address `scale` times it past the state's word at `base`
;; (`scale` 0: an address). A value in a register is required on entry and
;; ensured on exit of every call and routine; its `home`, if it has one
;; (`homed`), is where it is given back and taken again from. `stated`:
;; whether the declaration has a `heap` clause; with none, nothing is made
;; in line.
(define-type cv-place (productof (reg int) (state int) (through bool) (scale int) (base int)))
(define-type cv-held (productof (at cv-place) (homed bool) (home cv-place)))
(define-type cv-heap (productof (stated bool) (next cv-held) (limit cv-held)))

(define-type convention
  (productof (target string) (registers cv-registers) (values cv-values)
             (closures cv-closures) (code cv-code) (frames cv-frames) (state cv-state)
             (routines cv-routines) (fuel cv-fuel) (barrier cv-barrier) (heap cv-heap)))

;; How a convention names its places, as printed: x86_64's or arm64's
;; registers, and the state's fields, each its name and offset.
(define-type cv-nm (productof (x86 bool) (sn cv-names)))

;; A declaration read: the convention, or why not.
(define-type cv-read (sumof (ok convention) (refused string)))
