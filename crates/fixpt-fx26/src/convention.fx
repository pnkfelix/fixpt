;;; A native convention as data a generator reads (`TODO.md` §97,
;;; `docs/research/declared-conventions.md`, step 6): a declaration's
;;; clauses, as `native-convention` gives them (canonical: atoms apart by one
;;; space, integers in decimal), read into a `convention`
;;; (`convention-types.fx`), whose registers, offsets and routines' entries a
;;; generator takes rather than numbers copied out of fixpt. So a generator
;;; is parametric in the convention it is given.
;;;
;;; Reading is total: what a clause does not say reads as 0, or -1 for a
;;; register. Then the convention is printed back, and a declaration it does
;;; not print back to, clause for clause, is refused, naming the first such
;;; clause: one a `convention` cannot hold, or misread, is never handed on.
;;; The rules a declaration states besides its numbers (nothing kept across
;;; a call but the pinned registers, the map stored before every call, …)
;;; are what a `convention` means, and are printed as they are.

;; A file of one expression (`load-input`): the module, of no state and
;; given nothing. Its types (`convention-types.fx`) are loaded around it, so
;; that they are not among its values.
(let ((convention-types (load-module "fx26:convention-types.fx"))
      (convention-standard (load-module "fx26:convention-standard.fx")))
  (module
(hide (include convention-types))

;;; ------------------------------------------------------------ reading

;; The character at `i` of `t`: a character, not a string of it, which each
;; test would allocate (`TODO.md` §172).
(define cv-ch (->* (string int) char) (lambda (t i) (string-ref t i)))
;; Where the atom from `i` of `t` ends: at a space, a parenthesis or the end.
(define cv-atom-end (->* (string int) int)
  (lambda (t i)
    (if (or (>= i (string-length t)) (char=? (cv-ch t i) #\space) (char=? (cv-ch t i) #\()
            (char=? (cv-ch t i) #\)))
        i
        (cv-atom-end t (+ i 1)))))
;; The decimal digits of `s` from `i`, after `acc`; -1 if one is no digit.
(define cv-digits (->* (string int int) int)
  (lambda (s i acc)
    (cond ((= i (string-length s)) acc)
          ((char-numeric? (string-ref s i))
           (cv-digits s (+ i 1) (+ (* acc 10) (- (char->integer (string-ref s i)) 48))))
          (else -1))))
;; An atom: an integer, in decimal, perhaps negative; else a name.
(define cv-atom (->* (string) cv-sx)
  (lambda (a)
    (let* ((neg (and (> (string-length a) 1) (char=? (string-ref a 0) #\-)))
           (n (if (= (string-length a) 0) -1 (cv-digits a (if neg 1 0) 0))))
      (cond ((< n 0) (cx-name a))
            (neg (cx-int (- 0 n)))
            (else (cx-int n))))))
(define-rec
  ;; What is at `i` of `t`, and where it ends.
  (cv-read-at (->* (string int) cv-at)
    (lambda (t i)
      (cond ((>= i (string-length t)) (product (x (cx-list nil)) (at i)))
            ((char=? (cv-ch t i) #\()
             (let ((r (cv-read-items t (+ i 1))))
               (product (x (cx-list (extract r xs))) (at (extract r at)))))
            (else (let ((e (cv-atom-end t i)))
                    (product (x (cv-atom (substring t i e))) (at e)))))))
  ;; The items from `i` of `t` to the `)` that ends them, and the place past it.
  (cv-read-items (->* (string int) cv-sxs-at)
    (lambda (t i)
      (cond ((>= i (string-length t)) (product (xs nil) (at i)))
            ((char=? (cv-ch t i) #\)) (product (xs nil) (at (+ i 1))))
            ((char=? (cv-ch t i) #\space) (cv-read-items t (+ i 1)))
            (else (let* ((r (cv-read-at t i)) (rest (cv-read-items t (extract r at))))
                    (product (xs (the cv-sxs (cons (extract r x) (extract rest xs))))
                             (at (extract rest at)))))))))

;;; ------------------------------------------------------------ looking up

;; A list's items; none of anything else.
(define cx-items (->* (cv-sx) cv-sxs)
  (lambda (x) (tagcase x (cx-list (xs) xs) (else y nil))))
;; A name, or "".
(define cx-name-of (->* (cv-sx) string)
  (lambda (x) (tagcase x (cx-name (n) n) (else y ""))))
;; An integer, or 0.
(define cx-int-of (->* (cv-sx) int)
  (lambda (x) (tagcase x (cx-int (n) n) (else y 0))))
;; A clause's role: the name it begins with.
(define cx-role (->* (cv-sx) string)
  (lambda (x) (let ((xs (cx-items x))) (if (null? xs) "" (cx-name-of (car xs))))))
;; What follows `role` in the first of `xs` that is `(role …)`; none if none is.
(define cx-get (->* (cv-sxs string) cv-sxs)
  (lambda (xs role)
    (cond ((null? xs) nil)
          ((string=? (cx-role (car xs)) role) (cdr (cx-items (car xs))))
          (else (cx-get (cdr xs) role)))))
;; Whether one of `xs` is `(role …)`.
(define cx-has? (->* (cv-sxs string) bool)
  (lambda (xs role)
    (cond ((null? xs) #f) ((string=? (cx-role (car xs)) role) #t) (else (cx-has? (cdr xs) role)))))
;; The `k`th of `xs`, from 0; an empty list past the end.
(define cx-nth (->* (cv-sxs int) cv-sx)
  (lambda (xs k)
    (cond ((null? xs) (cx-list nil)) ((= k 0) (car xs)) (else (cx-nth (cdr xs) (- k 1))))))
;; In `xs`, `(role n …)`'s `n`; `(role a n …)`'s.
(define cx-int-at (->* (cv-sxs string) int)
  (lambda (xs role) (cx-int-of (cx-nth (cx-get xs role) 0))))
(define cx-int2-at (->* (cv-sxs string) int)
  (lambda (xs role) (cx-int-of (cx-nth (cx-get xs role) 1))))
;; Where a place in the state starts (`convention-types.fx`).
(define cv-in-state int 4096)
;; x86_64's registers, as the hardware numbers them.
(define cv-x86-regs (->* () cv-strs)
  (lambda ()
    (list "rax" "rcx" "rdx" "rbx" "rsp" "rbp" "rsi" "rdi" "r8" "r9" "r10" "r11" "r12" "r13"
          "r14" "r15")))
;; Where `n` is in `ns`, from `k`; -1 if it is not.
(define cv-index (->* (cv-strs string int) int)
  (lambda (ns n k)
    (cond ((null? ns) -1) ((string=? (car ns) n) k) (else (cv-index (cdr ns) n (+ k 1))))))
;; A place (`convention-types.fx`): `xN` N, `sp` 31, x86_64's by number,
;; `(state field)` past `cv-in-state` by the field's offset in `st`,
;; `pushed` -2; -1 for anything else.
(define cx-reg (->* (cv-sxs cv-sx) int)
  (lambda (st x)
    (let ((n (cx-name-of x)))
      (cond ((string=? (cx-role x) "state")
             (+ cv-in-state (cx-int-at st (cx-name-of (cx-nth (cx-items x) 1)))))
            ((string=? n "sp") 31)
            ((string=? n "pushed") -2)
            ((and (> (string-length n) 1) (char=? (string-ref n 0) #\x)) (cv-digits n 1 0))
            (else (cv-index (cv-x86-regs) n 0))))))
(define cx-reg-at (->* (cv-sxs cv-sxs string) int)
  (lambda (st xs role) (cx-reg st (cx-nth (cx-get xs role) 0))))
(define cx-regs (->* (cv-sxs cv-sxs) cv-ints)
  (lambda (st xs)
    (if (null? xs) nil (the cv-ints (cons (cx-reg st (car xs)) (cx-regs st (cdr xs)))))))
;; `((name n) …)`, each name and its number; `((n name) …)`, a trap's kinds.
(define cx-names (->* (cv-sxs) cv-names)
  (lambda (xs)
    (if (null? xs)
        nil
        (let ((i (cx-items (car xs))))
          (the cv-names
               (cons (product (name (cx-name-of (cx-nth i 0))) (number (cx-int-of (cx-nth i 1))))
                              (cx-names (cdr xs))))))))
(define cx-numbered (->* (cv-sxs) cv-names)
  (lambda (xs)
    (if (null? xs)
        nil
        (let ((i (cx-items (car xs))))
          (the cv-names
               (cons (product (name (cx-name-of (cx-nth i 1))) (number (cx-int-of (cx-nth i 0))))
                              (cx-numbered (cdr xs))))))))
;; `((name at width) …)`: a header's fields.
(define cx-bits (->* (cv-sxs) cv-bits)
  (lambda (xs)
    (if (null? xs)
        nil
        (let ((i (cx-items (car xs))))
          (the cv-bits (cons (product (name (cx-name-of (cx-nth i 0))) (at (cx-int-of (cx-nth i 1)))
                                      (width (cx-int-of (cx-nth i 2))))
                             (cx-bits (cdr xs))))))))
;; `((role place …) …)`: a routine's inputs.
(define cx-in (->* (cv-sxs cv-sxs) cv-regs)
  (lambda (st xs)
    (if (null? xs)
        nil
        (let ((i (cx-items (car xs))))
          (the cv-regs (cons (product (name (cx-name-of (car i))) (registers (cx-regs st (cdr i))))
                             (cx-in st (cdr xs))))))))
;; The first of `xs` that is `(role …)`; an empty list if none is.
(define cx-find (->* (cv-sxs string) cv-sx)
  (lambda (xs role)
    (cond ((null? xs) (cx-list nil))
          ((string=? (cx-role (car xs)) role) (car xs))
          (else (cx-find (cdr xs) role)))))
;; The offset of the state's field that `(role state field …)` in `xs` names.
(define cx-state-at (->* (cv-sxs string cv-sxs) int)
  (lambda (xs role st) (cx-int-at st (cx-name-of (cx-nth (cx-get xs role) 1)))))

;;; ------------------------------------------------------------ the clauses

(define cv-registers-of (->* (cv-sxs cv-sxs) cv-registers)
  (lambda (rg st)
    (let ((pin (cx-get rg "pinned"))
          (at (lambda ((xs cv-sxs) (role string)) (cx-reg-at st xs role))))
      (product (arguments (cx-regs st (cx-get rg "arguments"))) (rest-in (at rg "rest-in"))
               (count (at rg "count")) (result (at rg "result"))
               (closure (at rg "closure")) (link (at rg "link"))
               (frame (at rg "frame")) (state (at pin "state"))
               (fuel (at pin "fuel")) (stack-limit (at pin "stack-limit"))
               (code-distance (at pin "code-distance"))))))
(define cv-values-of (->* (cv-sxs) cv-values)
  (lambda (vs)
    (let ((fx (cx-get vs "fixnum")) (ch (cx-get vs "character")) (pr (cx-get vs "pair"))
          (bl (cx-get vs "bloblet")))
      (product (tags (cx-names (cx-get vs "tags"))) (fixnum-shift (cx-int-at fx "shift"))
               (fixnum-bits (cx-int-at fx "bits")) (immediates (cx-names (cx-get vs "immediates")))
               (char-subtag (cx-int-at ch "subtag"))
               (char-payload-shift (cx-int-at ch "payload-shift"))
               (car (cx-int-at pr "car")) (cdr (cx-int-at pr "cdr"))
               (bloblet-past-suffix (cx-int2-at bl "reference"))
               (field-k-before-suffix (cx-int-at bl "field-k-before-suffix"))
               (header (cx-bits (cx-get vs "header"))) (kinds (cx-names (cx-get vs "kinds")))))))
(define cv-closures-of (->* (cv-sxs cv-sxs) cv-closures)
  (lambda (cl st)
    (product (kind (cx-int-at cl "kind")) (code-field (cx-int-at cl "code-field"))
             (first-free-field (cx-int-at cl "first-free-field"))
             (native-when-code-at-least
              (if (cx-has? cl "code-always-runs")
                  (cx-int-at st "code-lo")
                  (cx-int-at st
                             (cx-name-of (cx-nth (cx-get cl "native-when-code-at-least") 0)))))
             (code-always-runs (cx-has? cl "code-always-runs")))))
(define cv-frames-of (->* (cv-sxs) cv-frames)
  (lambda (fr)
    (let ((m (cx-get fr "map")))
      (product (align (cx-int-at fr "align")) (header (cx-int2-at fr "header"))
               (link (cx-int2-at fr "link")) (return (cx-int2-at fr "return"))
               (map (cx-int-of (cx-nth m 1))) (values-from (cx-int2-at fr "values-from"))
               (live-below (cx-int-at m "live-slots-below"))
               (fields-above (cx-int-at m "fields-above"))
               (stub (cx-int-at fr "stub"))))))
(define cv-state-of (->* (cv-sxs) cv-state)
  (lambda (st)
    (let ((at (lambda ((n string)) (cx-int-at st n))))
      (product (fuel (at "fuel")) (reserve (at "reserve")) (trap (at "trap")) (pc (at "pc"))
               (args (at "args")) (nargs (at "nargs")) (aux (at "aux")) (callout (at "callout"))
               (rust-sp (at "rust-sp")) (native-sp (at "native-sp")) (fp (at "fp")) (top (at "top"))
               (words (at "words")) (alloc-limit (at "alloc-limit")) (code (at "code"))
               (clo (at "clo"))
               (delta (at "delta")) (code-lo (at "code-lo")) (trap-stub (at "trap-stub"))
               (foreign (at "foreign")) (closure (at "closure")) (cards (at "cards"))
               (stack-limit (at "stack-limit")) (overflow (at "overflow")) (poll (at "poll"))
               (cons (at "cons")) (bloblet (at "bloblet")) (reg4 (at "reg4"))
               (names (cx-names st))))))
(define cv-routine-of (->* (cv-sxs cv-sxs) cv-routine)
  (lambda (r st)
    (product (entry (cx-state-at r "entry" st)) (in (cx-in st (cx-get r "in")))
             (out (if (cx-has? r "out") (cx-reg-at st r "out") -1))
             (may-collect (cx-has? r "may-collect")))))
(define cv-overflow-of (->* (cv-sxs cv-sxs) cv-overflow)
  (lambda (o st)
    (let* ((in (cx-get o "in")) (info (cx-get in "info")) (held (cx-get info "arguments-held")))
      (product (entry (cx-state-at o "entry" st)) (code (cx-reg-at st in "code"))
               (info (cx-reg st (cx-nth info 0))) (held-at (cx-int-of (cx-nth held 0)))
               (held-width (cx-int-of (cx-nth held 1)))
               (closure-read (cx-int-at info "closure-read"))
               (variadic (cx-int-at info "variadic")) (keeps (cx-regs st (cx-get o "keeps")))))))
(define cv-routines-of (->* (cv-sxs cv-sxs) cv-routines)
  (lambda (rt st)
    (let ((t (cx-get rt "trap")))
      (product (foreign (cv-routine-of (cx-get rt "foreign") st))
               (overflow (cv-overflow-of (cx-get rt "overflow") st))
               (poll (cv-routine-of (cx-get rt "poll") st))
               (cons (cv-routine-of (cx-get rt "cons") st))
               (bloblet (cv-routine-of (cx-get rt "bloblet") st))
               (trap (product (entry (cx-state-at t "entry" st))
                              (kind (cx-reg-at st (cx-get t "in") "kind"))
                              (kinds (cx-numbered (cx-get t "kinds")))))))))
;; The number of name `n` in `ns`; -1 if none.
(define cv-number-of (->* (cv-names string) int)
  (lambda (ns n)
    (cond ((null? ns) -1)
          ((string=? (extract (car ns) name) n) (extract (car ns) number))
          (else (cv-number-of (cdr ns) n)))))
;; A barrier's term, `tags` the values' (`cv-term`). What is none reads as
;; one that prints back otherwise: a value of no name, a tag of no number.
(define cv-term-of (->* (cv-sxs cv-names cv-sx) cv-term)
  (lambda (st tags x)
    (let ((n (cx-name-of x)) (r (cx-role x)) (xs (cx-items x)))
      (cond ((or (string=? n "new") (string=? n "old") (string=? n "slot")) (ct-value n))
            ((tagcase x (cx-int (k) #t) (else y #f)) (ct-int (cx-int-of x)))
            ((string=? r "tag")
             (ct-tag (product (name "") (number (cv-number-of tags (cx-name-of (cx-nth xs 1)))))))
            ((string=? r "state") (ct-state (cx-int-at st (cx-name-of (cx-nth xs 1)))))
            ((string=? r "low")
             (ct-low (product (of (cv-term-of st tags (cx-nth xs 1)))
                              (width (cx-int-of (cx-nth xs 2))))))
            ((string=? r "byte")
             (ct-byte (product (table (cx-int-at st
                                                 (cx-name-of (cx-nth (cx-items (cx-nth xs 1)) 1))))
                               (of (cv-term-of st tags (cx-nth xs 2)))
                               (shift (cx-int-of (cx-nth xs 3))))))
            (else (ct-value ""))))))
;; `(op a b)`: an op not known reads as none, "".
(define cv-atom-of (->* (cv-sxs cv-names cv-sx) cv-atom)
  (lambda (st tags x)
    (let ((xs (cx-items x)) (op (cx-role x)))
      (product (op (if (or (string=? op "eq") (string=? op "ne") (string=? op "le")) op ""))
               (a (cv-term-of st tags (cx-nth xs 1))) (b (cv-term-of st tags (cx-nth xs 2)))))))
(define cv-atoms-of (->* (cv-sxs cv-names cv-sxs) cv-skip)
  (lambda (st tags xs)
    (if (null? xs)
        nil
        (the cv-skip (cons (cv-atom-of st tags (car xs)) (cv-atoms-of st tags (cdr xs)))))))
;; Each `(skip …)` of `xs`, in order.
(define cv-skips-of (->* (cv-sxs cv-names cv-sxs) cv-skips)
  (lambda (st tags xs)
    (cond ((null? xs) nil)
          ((string=? (cx-role (car xs)) "skip")
           (the cv-skips (cons (cv-atoms-of st tags (cdr (cx-items (car xs))))
                               (cv-skips-of st tags (cdr xs)))))
          (else (cv-skips-of st tags (cdr xs))))))
;; The barrier: a routine's before the store, or the cards'.
(define cv-barrier-of (->* (cv-sxs cv-sxs cv-names) cv-barrier)
  (lambda (ba st tags)
    (if (cx-has? ba "before-store")
        (let* ((bs (cx-get ba "before-store")) (in (cx-get bs "in"))
               (keeps (lambda ((xs cv-sxs))
                        (let ((k (cx-name-of (cx-nth (cx-get xs "keeps") 0))))
                          (if (or (string=? k "all") (string=? k "general")) k ""))))
               (ch (cx-get ba "check")) (cin (cx-get ch "in")))
          (sum before (product (entry (cx-state-at bs "entry" st))
                               (slot (cx-reg-at st in "slot")) (value (cx-reg-at st in "value"))
                               (keeps (keeps bs)) (checks (cx-has? ba "check"))
                               (check-entry (cx-state-at ch "entry" st))
                               (check-skip (cx-reg-at st cin "skip")) (check-keeps (keeps ch))
                               (skips (cv-skips-of st tags ba)))))
        (sum cards (product (cards (cx-state-at ba "cards" st))
                            (card-shift (cx-int-at ba "card-shift"))
                            (mark (cx-int-at ba "mark")))))))
;; A place of the `heap` clause, the first of `xs`: a register, `(state
;; f)`, or `(through (state f))`; then `(index scale (state base))` if it
;; holds a word's index.
(define cv-place-of (->* (cv-sxs cv-sxs) cv-place)
  (lambda (st xs)
    (let* ((x (cx-nth xs 0)) (th (string=? (cx-role x) "through"))
           (p (if th (cx-nth (cx-items x) 1) x)) (in (string=? (cx-role p) "state"))
           (ix (cx-get xs "index")) (indexed (cx-has? xs "index")))
      (product (reg (if in -1 (cx-reg st p)))
               (state (if in (cx-int-at st (cx-name-of (cx-nth (cx-items p) 1))) -1))
               (through th) (scale (if indexed (cx-int-of (cx-nth ix 0)) 0))
               (base (if indexed (cx-int-at st (cx-name-of (cx-nth (cx-items (cx-nth ix 1)) 1)))
                         -1))))))
;; `(next place … (home place …))`'s, after the role.
(define cv-held-of (->* (cv-sxs cv-sxs) cv-held)
  (lambda (st xs)
    (product (at (cv-place-of st xs)) (homed (cx-has? xs "home"))
             (home (cv-place-of st (cx-get xs "home"))))))
(define cv-heap-of (->* (cv-sxs cv-sxs) cv-heap)
  (lambda (cs st)
    (let ((h (cx-get cs "heap")))
      (product (stated (cx-has? cs "heap")) (next (cv-held-of st (cx-get h "next")))
               (limit (cv-held-of st (cx-get h "limit")))))))
;; A declaration's clauses, read.
(define cv-of (->* (cv-sxs) convention)
  (lambda (cs)
    (let ((st (cx-get cs "state")) (fu (cx-get cs "fuel")) (ba (cx-get cs "barrier")))
      (product (target (cx-name-of (cx-nth (cx-get cs "target") 0)))
               (registers (cv-registers-of (cx-get cs "registers") st))
               (values (cv-values-of (cx-get cs "values")))
               (closures (cv-closures-of (cx-get cs "closures") st))
               (code (product (field-k-before-code (cx-int-at (cx-get cs "code")
                                                              "field-k-before-code"))))
               (frames (cv-frames-of (cx-get cs "frames"))) (state (cv-state-of st))
               (routines (cv-routines-of (cx-get cs "routines") st))
               ;; In a register, or, x86_64's, in the state.
               (fuel (product (register (if (cx-has? fu "register")
                                            (cx-reg-at st fu "register")
                                            (cx-reg st (cx-find fu "state"))))
                              (subtract (cx-int-at fu "subtract"))))
               (barrier (cv-barrier-of ba st (cx-names (cx-get (cx-get cs "values") "tags"))))
               (heap (cv-heap-of cs st))))))

;;; ------------------------------------------------------------ printing

;; `xs` apart by one space.
(define cv-cat (->* (cv-strs) string)
  (lambda (xs)
    (cond ((null? xs) "")
          ((null? (cdr xs)) (car xs))
          (else (string-append (car xs) " " (cv-cat (cdr xs)))))))
;; `(role part …)`; `(role n)`.
(define cv-par (->* (string cv-strs) string)
  (lambda (role parts) (string-append "(" (cv-cat (the cv-strs (cons role parts))) ")")))
(define cv-kv (->* (string int) string)
  (lambda (role n) (cv-par role (list (int->string n)))))
;; The `k`th of `ns`, from 0; "" past the end.
(define cv-str-at (->* (cv-strs int) string)
  (lambda (ns k) (cond ((null? ns) "") ((= k 0) (car ns)) (else (cv-str-at (cdr ns) (- k 1))))))
;; The name of the field at `k` in `ns`; "" if none is.
(define cv-name-at (->* (cv-names int) string)
  (lambda (ns k)
    (cond ((null? ns) "")
          ((= (extract (car ns) number) k) (extract (car ns) name))
          (else (cv-name-at (cdr ns) k)))))
;; A place, as `nm` names it.
(define cv-reg (->* (cv-nm int) string)
  (lambda (nm r)
    (cond ((>= r cv-in-state)
           (cv-par "state" (list (cv-name-at (extract nm sn) (- r cv-in-state)))))
          ((= r -2) "pushed")
          ((extract nm x86) (cv-str-at (cv-x86-regs) r))
          ((= r 31) "sp")
          (else (string-append "x" (int->string r))))))
;; The stack's register.
(define cv-sp (->* (cv-nm) string) (lambda (nm) (cv-reg nm (if (extract nm x86) 4 31))))
(define cv-pr-regs (->* (cv-nm cv-ints) cv-strs)
  (lambda (nm rs)
    (if (null? rs) nil (the cv-strs (cons (cv-reg nm (car rs)) (cv-pr-regs nm (cdr rs)))))))
(define cv-pr-names (->* (cv-names) cv-strs)
  (lambda (ns)
    (if (null? ns)
        nil
        (the cv-strs
             (cons (cv-kv (extract (car ns) name) (extract (car ns) number))
                   (cv-pr-names (cdr ns)))))))
(define cv-pr-numbered (->* (cv-names) cv-strs)
  (lambda (ns)
    (if (null? ns)
        nil
        (the cv-strs
             (cons (cv-par (int->string (extract (car ns) number)) (list (extract (car ns) name)))
                           (cv-pr-numbered (cdr ns)))))))
;; The state's fields, each its name and offset, in the declaration's order.
(define cv-state-names (->* (cv-state) cv-names) (lambda (s) (extract s names)))

(define cv-pr-registers (->* (cv-nm cv-registers bool) string)
  (lambda (nm r held)
    (let ((one (lambda ((role string) (n int)) (cv-par role (list (cv-reg nm n))))))
      (cv-par "registers"
              (list (cv-par "arguments" (cv-pr-regs nm (extract r arguments)))
                    (one "rest-in" (extract r rest-in))
                    (one "count" (extract r count)) (one "result" (extract r result))
                    (one "closure" (extract r closure)) (one "link" (extract r link))
                    (one "frame" (extract r frame))
                    (cv-par "pinned"
                            (list (one "state" (extract r state)) (one "fuel" (extract r fuel))
                                           (one "stack-limit" (extract r stack-limit))
                                           (one "code-distance" (extract r code-distance))))
                    (if held
                        "(lost-across-calls all-but-pinned-and-heap)"
                        "(lost-across-calls all-but-pinned)"))))))
(define cv-pr-bits (->* (cv-bits) cv-strs)
  (lambda (bs)
    (if (null? bs)
        nil
        (let ((b (car bs)))
          (the cv-strs (cons (cv-par (extract b name) (list (int->string (extract b at))
                                                            (int->string (extract b width))))
                             (cv-pr-bits (cdr bs))))))))
(define cv-pr-values (->* (cv-values) string)
  (lambda (v)
    (cv-par "values"
            (list (cv-par "tags" (cv-pr-names (extract v tags)))
                  (cv-par "fixnum" (list (cv-kv "shift" (extract v fixnum-shift))
                                         (cv-kv "bits" (extract v fixnum-bits))))
                  (cv-par "immediates" (cv-pr-names (extract v immediates)))
                  (cv-par "character" (list (cv-kv "subtag" (extract v char-subtag))
                                            (cv-kv "payload-shift" (extract v char-payload-shift))))
                  (cv-par "pair" (list (cv-kv "car" (extract v car)) (cv-kv "cdr" (extract v cdr))))
                  (cv-par "bloblet"
                          (list (cv-par "reference"
                                        (list "suffix"
                                              (int->string (extract v bloblet-past-suffix))))
                                (cv-kv "field-k-before-suffix" (extract v field-k-before-suffix))))
                  (cv-par "header" (cv-pr-bits (extract v header)))
                  (cv-par "kinds" (cv-pr-names (extract v kinds)))))))
;; How a frame is made: arm64's `sub`, `stp` and `add`; x86_64's return
;; address popped, the link and it stored, and the frame's register set.
(define cv-pr-made (->* (cv-nm cv-frames int int) string)
  (lambda (nm f fp lr)
    (let ((sp (cv-sp nm)) (above (lambda ((k int)) (int->string (- k (extract f header))))))
      (cv-par "made"
              (if (extract nm x86)
                  (list "pop" "return" "sub" sp "store" (cv-reg nm fp) sp (above (extract f link))
                        "store" "return" sp (above (extract f return)) "lea" (cv-reg nm fp) sp
                        (above 0))
                  (list "sub" sp "stp" (cv-reg nm fp) (cv-reg nm lr) "add" (cv-reg nm fp) sp
                        (above 0)))))))
(define cv-pr-frames (->* (cv-nm cv-frames int int) string)
  (lambda (nm f fp lr)
    (let ((at (lambda ((role string) (k int)) (cv-par role (list (cv-reg nm fp) (int->string k))))))
      (cv-par "frames"
              (list (cv-kv "align" (extract f align)) (at "header" (extract f header))
                    (at "link" (extract f link)) (at "return" (extract f return))
                    (cv-par "map" (list (cv-reg nm fp) (int->string (extract f map))
                                        (cv-kv "live-slots-below" (extract f live-below))
                                        (cv-par "fields-above"
                                                (list (int->string (extract f fields-above))
                                                      "link" "return" "map" "values"))
                                        "(all-live negative)"))
                    (at "values-from" (extract f values-from)) "(raw-after-values)"
                    "(keeps-its-code)" "(map-stored-before calls routines-that-collect)"
                    (cv-pr-made nm f fp lr)
                    (cv-kv "stub" (extract f stub)))))))
;; `(entry state field)`, the field's name from its offset.
(define cv-pr-entry (->* (cv-names int) string)
  (lambda (sn k) (cv-par "entry" (list "state" (cv-name-at sn k)))))
(define cv-pr-in (->* (cv-nm cv-regs) cv-strs)
  (lambda (nm rs)
    (if (null? rs)
        nil
        (the cv-strs
             (cons (cv-par (extract (car rs) name) (cv-pr-regs nm (extract (car rs) registers)))
                           (cv-pr-in nm (cdr rs)))))))
;; A routine, `more` after what every routine says.
(define cv-pr-routine (->* (string cv-routine cv-nm cv-strs) string)
  (lambda (name r nm more)
    (let* ((tail (if (extract r may-collect) (the cv-strs (cons "(may-collect)" more)) more))
           (tail (if (= (extract r out) -1)
                     tail
                     (the cv-strs (cons (cv-par "out" (list (cv-reg nm (extract r out)))) tail)))))
      (cv-par name (the cv-strs (cons (cv-pr-entry (extract nm sn) (extract r entry))
                                      (cons (cv-par "in" (cv-pr-in nm (extract r in))) tail)))))))
(define cv-pr-overflow (->* (cv-overflow cv-nm int int) string)
  (lambda (o nm limit lr)
    (cv-par "overflow"
            (list (cv-par "when" (list (cv-sp nm) "below" (cv-reg nm limit) "after-frame-made"))
                  (cv-par "entry" (list "state" (cv-name-at (extract nm sn) (extract o entry)) "by"
                                        (if (= lr -2) "call" (cv-reg nm lr))))
                  (cv-par "in"
                          (list (cv-par "code" (list (cv-reg nm (extract o code))))
                                (cv-par "info"
                                        (list (cv-reg nm (extract o info))
                                              (cv-par "arguments-held"
                                                      (list (int->string (extract o held-at))
                                                            (int->string (extract o held-width))))
                                              (cv-kv "closure-read" (extract o closure-read))
                                              (cv-kv "variadic" (extract o variadic))))))
                  (cv-par "keeps" (cv-pr-regs nm (extract o keeps)))))))
(define cv-pr-routines (->* (convention cv-nm) string)
  (lambda (c nm)
    (let ((rs (extract c routines)) (sn (extract nm sn)) (rg (extract c registers)))
      (cv-par "routines"
              (list (cv-pr-routine "foreign" (extract rs foreign) nm nil)
                    (cv-pr-overflow (extract rs overflow) nm (extract rg stack-limit)
                                    (extract rg link))
                    (cv-pr-routine "poll" (extract rs poll) nm (list "(traps-when-spent 1)"))
                    (cv-pr-routine "cons" (extract rs cons) nm nil)
                    (cv-pr-routine "bloblet" (extract rs bloblet) nm
                                   (list "(makes (kind bloblet) (trailer 1) zeroed)"
                                         "(traps-when-refused 3)"))
                    (let ((t (extract rs trap)))
                      (cv-par "trap"
                              (list (cv-pr-entry sn (extract t entry))
                                    (cv-par "in"
                                            (list (cv-par "kind"
                                                          (list (cv-reg nm (extract t kind))))))
                                    (cv-par "kinds" (cv-pr-numbered (extract t kinds)))))))))))
;; A barrier's term, its tag by its number, its state's words by offset.
(define cv-pr-term (->* (cv-nm cv-names cv-term) string)
  (lambda (nm tags t)
    (let ((field (lambda ((k int)) (cv-par "state" (list (cv-name-at (extract nm sn) k))))))
      (tagcase t
        (ct-value (n) n)
        (ct-int (k) (int->string k))
        (ct-tag (g) (cv-par "tag" (list (cv-name-at tags (extract g number)))))
        (ct-state (k) (field k))
        (ct-low (l) (cv-par "low" (list (cv-pr-term nm tags (extract l of))
                                        (int->string (extract l width)))))
        (ct-byte (b) (cv-par "byte" (list (field (extract b table))
                                          (cv-pr-term nm tags (extract b of))
                                          (int->string (extract b shift)))))))))
(define cv-pr-atoms (->* (cv-nm cv-names cv-skip) cv-strs)
  (lambda (nm tags as)
    (if (null? as)
        nil
        (let ((a (car as)))
          (the cv-strs (cons (cv-par (extract a op) (list (cv-pr-term nm tags (extract a a))
                                                         (cv-pr-term nm tags (extract a b))))
                             (cv-pr-atoms nm tags (cdr as))))))))
(define cv-pr-skips (->* (cv-nm cv-names cv-skips) cv-strs)
  (lambda (nm tags ss)
    (if (null? ss)
        nil
        (the cv-strs (cons (cv-par "skip" (cv-pr-atoms nm tags (car ss)))
                           (cv-pr-skips nm tags (cdr ss)))))))
(define cv-pr-barrier (->* (cv-nm cv-names cv-barrier) string)
  (lambda (nm tags ba)
    (tagcase ba
      (cards c (cv-par "barrier"
                       (list (cv-par "cards"
                                     (list "state" (cv-name-at (extract nm sn) (extract c cards))))
                             (cv-kv "card-shift" (extract c card-shift))
                             (cv-kv "mark" (extract c mark)))))
      (before b
        (let* ((in (lambda ((role string) (r int)) (cv-par role (list (cv-reg nm r)))))
               (slot (in "slot" (extract b slot))) (value (in "value" (extract b value)))
               (check-skip (in "skip" (extract b check-skip)))
               (skips (cv-pr-skips nm tags (extract b skips))))
          (cv-par "barrier"
                  (the cv-strs
                       (cons (cv-par "before-store"
                                     (list (cv-pr-entry (extract nm sn) (extract b entry))
                                           (cv-par "in" (list slot value))
                                           (cv-par "keeps" (list (extract b keeps)))))
                             (if (extract b checks)
                                 (the cv-strs
                                      (cons (cv-par "check"
                                                    (list (cv-pr-entry (extract nm sn)
                                                                       (extract b check-entry))
                                                          (cv-par "in" (list slot value check-skip))
                                                          (cv-par "keeps"
                                                                  (list (extract b check-keeps)))))
                                            skips))
                                 skips)))))))))
;; A place of the `heap` clause, as `cv-place-of` reads it.
(define cv-pr-place (->* (cv-nm cv-place) cv-strs)
  (lambda (nm p)
    (let* ((field (lambda ((k int)) (cv-par "state" (list (cv-name-at (extract nm sn) k)))))
           (at (if (>= (extract p reg) 0) (cv-reg nm (extract p reg)) (field (extract p state))))
           (at (if (extract p through) (cv-par "through" (list at)) at)))
      (if (= (extract p scale) 0)
          (list at)
          (list at (cv-par "index" (list (int->string (extract p scale))
                                         (field (extract p base)))))))))
(define cv-pr-held (->* (cv-nm string cv-held) string)
  (lambda (nm role h)
    (cv-par role (if (extract h homed)
                     (append (cv-pr-place nm (extract h at))
                             (list (cv-par "home" (cv-pr-place nm (extract h home)))))
                     (cv-pr-place nm (extract h at))))))
;; Whether the heap's next free word is in a register.
(define cv-heap-held? (->* (convention) bool)
  (lambda (c)
    (let ((h (extract c heap)))
      (and (extract h stated) (>= (extract (extract (extract h next) at) reg) 0)))))
;; How `c` names its places.
(define cv-naming (->* (convention) cv-nm)
  (lambda (c)
    (product (x86 (string=? (extract c target) "x86_64"))
             (sn (cv-state-names (extract c state))))))
;; `xs` but the empty ones.
(define cv-stated (->* (cv-strs) cv-strs)
  (lambda (xs)
    (cond ((null? xs) nil)
          ((string=? (car xs) "") (cv-stated (cdr xs)))
          (else (the cv-strs (cons (car xs) (cv-stated (cdr xs))))))))
;; A convention's clauses, as a declaration says them, in fixpt's order.
(define cv-print (->* (convention) cv-strs)
  (lambda (c)
    (let* ((rg (extract c registers)) (cl (extract c closures)) (nm (cv-naming c))
           (sn (extract nm sn)) (fu (extract c fuel)) (ba (extract c barrier)))
      (cv-stated
       (list (cv-par "target" (list (extract c target)))
            (cv-pr-registers nm rg (cv-heap-held? c))
            (cv-pr-values (extract c values))
            (cv-par "closures"
                    (list (cv-kv "kind" (extract cl kind))
                          (cv-kv "code-field" (extract cl code-field))
                          (cv-kv "first-free-field" (extract cl first-free-field))
                          (if (extract cl code-always-runs)
                              (cv-par "code-always-runs" nil)
                              (cv-par "native-when-code-at-least"
                                      (list (cv-name-at sn
                                                        (extract cl native-when-code-at-least)))))))
            (cv-par "code"
                    (list (cv-par "runs-at"
                                  (list "reference" "plus" (cv-reg nm (extract rg code-distance))))
                          (cv-kv "field-k-before-code"
                                 (extract (extract c code) field-k-before-code))))
            (cv-pr-frames nm (extract c frames) (extract rg frame) (extract rg link))
            (cv-par "state" (cv-pr-names sn))
            (cv-pr-routines c nm)
            (cv-par "fuel" (list (if (>= (extract fu register) cv-in-state)
                                     (cv-reg nm (extract fu register))
                                     (cv-par "register" (list (cv-reg nm (extract fu register)))))
                                 (cv-kv "subtract" (extract fu subtract)) "(on entry back-edge)"
                                 "(borrow poll)"))
            ;; Only if it was stated (`TODO.md` §350).
            (let ((h (extract c heap)))
              (if (extract h stated)
                  (cv-par "heap" (list (cv-pr-held nm "next" (extract h next))
                                       (cv-pr-held nm "limit" (extract h limit))))
                  ""))
            (cv-pr-barrier nm (extract (extract c values) tags) ba))))))

;;; ------------------------------------------------------------ reading back

;; A clause's role, from its text: up to its first space or `)`.
(define cv-role-of (->* (string) string)
  (lambda (t) (substring t 1 (cv-atom-end t 1))))
;; The clause of `ts` whose role is `role`; "" if none is.
(define cv-clause (->* (cv-strs string) string)
  (lambda (ts role)
    (cond ((null? ts) "")
          ((string=? (cv-role-of (car ts)) role) (car ts))
          (else (cv-clause (cdr ts) role)))))
;; Why `ts`, declared, is not `back`, printed: "" if it is.
(define cv-differs (->* (cv-strs cv-strs) string)
  (lambda (ts back)
    (if (null? back)
        ""
        (let* ((b (car back)) (role (cv-role-of b)) (t (cv-clause ts role)))
          (cond ((string=? t "") (string-append "no `" role "` clause"))
                ((string=? t b) (cv-differs ts (cdr back)))
                (else (string-append "the `" role "` clause is not one a convention holds: "
                                     t)))))))
;; A clause of `ts` none of `back` has the role of: "" if none.
(define cv-extra (->* (cv-strs cv-strs) string)
  (lambda (ts back)
    (cond ((null? ts) "")
          ((string=? (cv-clause back (cv-role-of (car ts))) "")
           (string-append "a `" (cv-role-of (car ts))
                          "` clause, which a convention has no room for"))
          (else (cv-extra (cdr ts) back)))))
(define cv-parse-all (->* (cv-strs) cv-sxs)
  (lambda (ts)
    (if (null? ts)
        nil
        (the cv-sxs (cons (extract (cv-read-at (car ts) 0) x) (cv-parse-all (cdr ts)))))))
;; A declaration's clauses, read: the convention, or why not.
(define cv-read-clauses (->* (cv-strs) cv-read)
  (lambda (ts)
    (let* ((c (cv-of (cv-parse-all ts))) (back (cv-print c))
           (why (let ((d (cv-differs ts back))) (if (string=? d "") (cv-extra ts back) d))))
      (if (string=? why "") (sum ok c) (sum refused why)))))
;; fixpt's own native convention, read.
(define cv-native (->* () cv-read)
  (lambda () (cv-read-clauses (the cv-strs (native-convention)))))
;; Each `ts`, read.
(define cv-read-each (->* ((listof cv-strs acyclic)) (listof cv-read acyclic))
  (lambda (ts)
    (if (null? ts)
        nil
        (the (listof cv-read acyclic) (cons (cv-read-clauses (car ts)) (cv-read-each (cdr ts)))))))

;;; ------------------------------------------------------------ the core and the variants

;; The roles FX-26 fixes for every implementation (`docs/fx26.md`, "A convention's core";
;; kayak's request, 2026-12-18): a convention's other roles are its implementation's to choose.
(define cv-core-roles (listof string acyclic)
  (list "target" "values" "closures" "code" "frames" "fuel"))
(define cv-core-role? (->* (string) bool)
  (lambda (t) (cv-member? (cv-role-of t) cv-core-roles)))
(define cv-member? (->* (string cv-strs) bool)
  (lambda (x xs) (and (not (null? xs)) (or (string=? x (car xs)) (cv-member? x (cdr xs))))))
;; Of clauses `ts`, those of the core's roles (`core`), or of the others.
(define cv-clauses-of (->* (cv-strs bool) cv-strs)
  (lambda (ts core)
    (cond ((null? ts) nil)
          ((eq? (cv-core-role? (car ts)) core)
           (the cv-strs (cons (car ts) (cv-clauses-of (cdr ts) core))))
          (else (cv-clauses-of (cdr ts) core)))))
;; The core every convention this implementation supports shares: the clauses of the core's
;; roles of `native-convention`'s; or, where a supported one's differ, why, naming the first.
(define cv-core (->* () (sumof (ok cv-strs) (refused string)))
  (lambda ()
    (let* ((all (the (listof cv-strs acyclic) (native-conventions)))
           (core (cv-clauses-of (car all) #t))
           (why (cv-core-differs core (cdr all) 1)))
      (if (string=? why "") (sum ok core) (sum refused why)))))
(define cv-core-differs (->* (cv-strs (listof cv-strs acyclic) int) string)
  (lambda (core cs k)
    (if (null? cs)
        ""
        (let ((d (cv-core-clause-differs core (cv-clauses-of (car cs) #t))))
          (if (string=? d "")
              (cv-core-differs core (cdr cs) (+ k 1))
              (string-append "convention " (int->string k) " of `native-conventions`: " d))))))
;; The first of `core`'s clauses that `ts` has not, by its role: "" if it has each, and no other.
(define cv-core-clause-differs (->* (cv-strs cv-strs) string)
  (lambda (core ts)
    (if (null? core)
        (if (null? ts) "" (string-append "a `" (cv-role-of (car ts)) "` clause more"))
        (let* ((role (cv-role-of (car core))) (t (cv-clause ts role)))
          (cond ((string=? t "") (string-append "no `" role "` clause"))
                ((string=? t (car core))
                 (cv-core-clause-differs (cdr core) (cv-without ts role)))
                (else (string-append "its `" role "` clause differs: " t)))))))
;; Clauses `ts` but the one of role `role`.
(define cv-without (->* (cv-strs string) cv-strs)
  (lambda (ts role)
    (cond ((null? ts) nil)
          ((string=? (cv-role-of (car ts)) role) (cdr ts))
          (else (the cv-strs (cons (car ts) (cv-without (cdr ts) role)))))))
;; FX-26's core for the target `native-convention` says, as fixpt's tables make it
;; (`convention-standard.fx`, generated): what an implementation's `cv-core` must be, clause for
;; clause, for code made to one implementation's formats to be made to every one's. None, for a
;; target FX-26 has no core for.
(define cv-standard-core (->* () cv-strs)
  (lambda ()
    (cv-standard-for (car (the cv-strs (native-convention)))
                     (with convention-standard cv-standard-cores))))
(define cv-standard-for (->* (string (listof cv-strs acyclic)) cv-strs)
  (lambda (target cores)
    (cond ((null? cores) nil)
          ((string=? target (car (car cores))) (car cores))
          (else (cv-standard-for target (cdr cores))))))
;; Each convention this implementation supports, `native-convention`'s first, as the clauses of
;; the roles its implementation chooses.
(define cv-variants (->* () (listof cv-strs acyclic))
  (lambda () (cv-variants-of (the (listof cv-strs acyclic) (native-conventions)))))
(define cv-variants-of (->* ((listof cv-strs acyclic)) (listof cv-strs acyclic))
  (lambda (cs)
    (if (null? cs)
        nil
        (the (listof cv-strs acyclic)
             (cons (cv-clauses-of (car cs) #f) (cv-variants-of (cdr cs)))))))
;; Every native convention this implementation supports, read, the one
;; `cv-native` reads first (`native-conventions`, `TODO.md` §347).
(define cv-supported (->* () (listof cv-read acyclic))
  (lambda () (cv-read-each (the (listof cv-strs acyclic) (native-conventions)))))))
