;;; An FX-26 evaluator, in FX-26 (PLAN.md §11, step 9b): its values.
;;;
;;; FX-26's meaning, written in FX-26: the trees `parser.fx` makes, run
;;; directly; the reference the compilers are checked against, beside the
;;; lowering to Scheme. Written again (2026-10-08, the user's) once FX-26
;;; had unions, `quote` and `case` on symbols, as a metacircular evaluator
;;; is written: a value is the program's value as itself, where
;;; FX-26 has one of its shape to tell apart at run time (an integer, an
;;; `f64` or `f32`, a character, a boolean, a string, a symbol, `nil`, a
;;; pair, an array, a procedure, a reference), and an `other` where it has
;;; none (unit, a symbol's shape; a product or sum, whose labels are the
;;; program's; an i-cell, a bloblet, a prompt tag, a continuation, a mark
;;; key, an escape). A procedure is one of the list of its
;;; arguments: a closure, a primitive, a `vlambda`'s and a `cwcc` escape
;;; alike. Primitives are found by name in a table (`eval-prims.fx`); the
;;; evaluator proper is `eval-core.fx`.
;;;
;;; What a program can change is kept in the evaluator's region @v. Its
;;; control is FX-26's, one level up, in @x: a prompt tag the program makes
;;; is a prompt tag of the evaluator's, and so are its continuations and
;;; mark keys.
;;;
;;; Not yet: bloblets' frozen flags.
;;; A file of one expression (`load-input`, `TODO.md` §68): what makes the
;;; module, which the conductor (`conductor.fx`) applies to the checker's
;;; types module.

;; Its types, and the signatures of what it is given (`eval-types.fx`).
(let* ((eval-types (load-module "fx26:eval-types.fx"))
       (check-types-types (load-module "fx26:check-types-types.fx")))
  ;; What it is given: the checker's types module (`check-types.fx`).
  (lambda ((check-types (select check-types-types check-types-sig)))
    (module
(hide (include eval-types))
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-types))

;; Unit: one value, made once.
(define the-unit val (o-unit))

(define eval-tag (prompt-tag eresult eresult (maxeff runs spin) @x)
  (make-continuation-prompt-tag))

(define efail (->* (string) void)
  (lambda (message)
    ;; A task of a monitored process: the failure its watcher's, the task
    ;; left by an abort to the scheduler's prompt (`TASK_FAILED`).
    (typecase ((proj %sched string unit val) 38 message #u)
      (sum o
        (tagcase o
          (o-tag (g) (abort-current-continuation g the-unit))
          (else y (abort-current-continuation eval-tag (ev-err message)))))
      (else (abort-current-continuation eval-tag (ev-err message))))))

;; Fails: `what` is expected.
(define efail-expected (->* (string) void)
  (lambda (what) (efail (string-append what " is expected"))))

;; `v`, a bytevector; or fails.
(define as-bytes (->* (val) (bytevectorof @v))
  (lambda (v)
    (tagcase (as-other v "a bytevector") (o-bytes (b) b) (else y (efail-expected "a bytevector")))))

;; `v`, a bytes view (`TODO.md` §310): a whole bytevector or a slice.
(define as-bytesv (->* (val) (bytesof @v))
  (lambda (v)
    (tagcase (as-other v "a bytevector")
      (o-bytes (b) b)
      (o-bytesv (s) s)
      (else y (efail-expected "a bytevector")))))

;; `v`, a string view: a slice, or a whole string, a `string` (`const`'s,
;; which no view at `@v` is) copied to the evaluator's region, unseen,
;; since it is frozen.
(define as-strv (->* (val) (strof @v))
  (lambda (v)
    (if (string? v)
        (the (stringof @v) (string-copy v 0 (string-length v)))
        (tagcase (as-other v "a string")
          (o-mstr (m) m)
          (o-strv (s) s)
          (else y (efail-expected "a string"))))))

;; `v`, an `other`; or fails, `what` being expected.
(define as-other (->* (val string) other)
  (lambda (v what) (typecase v (sum o o) (else (efail-expected what)))))

(define as-int (->* (val) int)
  (lambda (v) (if (int? v) v (efail-expected "an int"))))

(define as-bool (->* (val) bool)
  (lambda (v) (if (bool? v) v (efail-expected "a bool"))))

;; `v`, a string: one made at a region copied, to be read as a `string`.
(define as-str (->* (val) string)
  (lambda (v)
    (if (string? v)
        v
        (tagcase (as-other v "a string")
          (o-mstr (m) (list->string (string->list m)))
          (o-strv (s) (str->string s))
          (else y (efail-expected "a string"))))))

;; `v`, a string made at a region, to be written; or fails.
(define as-mstr (->* (val) (stringof @v))
  (lambda (v)
    (tagcase (as-other v "a string") (o-mstr (m) m) (else y (efail-expected "a string")))))

(define as-char (->* (val) char)
  (lambda (v) (if (char? v) v (efail-expected "a char"))))

(define as-f64 (->* (val) f64)
  (lambda (v) (if (f64? v) v (efail-expected "an f64"))))

(define as-sym (->* (val) symbol)
  (lambda (v) (if (symbol? v) v (efail-expected "a symbol"))))

(define as-keyword (->* (val) keyword)
  (lambda (v) (if (keyword? v) v (efail-expected "a keyword"))))
(define as-utf8 (->* (val) utf8)
  (lambda (v) (if (utf8? v) v (efail-expected "a utf8"))))

;; `v`, a pair; or fails, as the machines say a `car` or `cdr` of a
;; non-pair does (`DONE.md` §85).
(define as-pair (->* (val) (pairof val val @v))
  (lambda (v) (if (pair? v) v (efail "car or cdr of a non-pair"))))

(define as-array (->* (val) (arrayof val @v))
  (lambda (v) (if (array? v) v (efail-expected "an array"))))

(define as-f32 (->* (val) f32)
  (lambda (v) (if (f32? v) v (efail-expected "an f32"))))

(define as-ref (->* (val) vcell)
  (lambda (v) (if (ref? v) v (efail-expected "a reference"))))

(define as-tag (->* (val) vtag)
  (lambda (v)
    (tagcase (as-other v "a prompt tag") (o-tag (t) t) (else y (efail-expected "a prompt tag")))))

(define as-key (->* (val) (mark-key val @x))
  (lambda (v)
    (tagcase (as-other v "a mark key") (o-key (k) k) (else y (efail-expected "a mark key")))))

(define as-cont (->* (val) vcont)
  (lambda (v)
    (let ((what "a composable continuation"))
      (tagcase (as-other v what) (o-cont (k) k) (else y (efail-expected what))))))

;; A product's fields, by label.
(define as-fields (->* (val string) vfields)
  (lambda (v what)
    (tagcase (as-other v what) (o-product (fs) fs) (else y (efail-expected what)))))

;; The arguments of a call, as the list value a `vlambda` is given.
(define vals->val (->* (vals) val)
  (lambda (xs) (if (null? xs) nil (cons (car xs) (vals->val (cdr xs))))))

(define list->val (->* ((listof val @x)) val)
  (lambda (xs) (if (null? xs) nil (cons (car xs) (list->val (cdr xs))))))

;; A list value's elements, as the arguments `apply` gives: a list of its
;; own, which nothing else can write (F11), as the machines copy it. With
;; no `eq?` to find a cycle by, a cyclic list is not ended: the machines'
;; is an error (`programs/native/apply-cyclic.fx`, which this never runs).
(define val->vals (->* (val) vals)
  (lambda (v) (if (pair? v) (cons (car v) (val->vals (cdr v))) nil)))

;; Argument `i` of `xs`.
(define ev-arg (->* (vals int) val)
  (lambda (xs i)
    (cond ((null? xs) (efail "too few arguments"))
          ((= i 0) (car xs))
          (else (ev-arg (cdr xs) (- i 1))))))

;; `f` applied to `xs`: a procedure called; a continuation resumed.
(define apply-val (->* (val vals) val)
  (lambda (f xs)
    (typecase f
      (procedure p (p xs))
      (sum o
        (tagcase o
          (o-cont (k) (k (ev-arg xs 0)))
          (o-once (k spent)
            (if (get spent)
                (efail "a one-shot continuation resumed twice")
                (begin (set spent #t) (k (ev-arg xs 0)))))
          (o-esc (k) (k (ev-arg xs 0)))
          (else y (efail "not a subroutine"))))
      (else (efail "not a subroutine")))))

(define apply1 (->* (val val) val)
  (lambda (f x) (apply-val f (the vals (cons x nil)))))

;; Whether `o` and `p` are the same bloblet, a blobref's owner.
(define ev-same-blob? (->* (val val) bool)
  (lambda (o p)
    (typecase o
      (sum x
        (typecase p
          (sum y
            (tagcase x
              (o-blob (fs bs fz) (tagcase y (o-blob (gs cs gz) (eq? fs gs)) (else z #f)))
              (else z #f)))
          (else #f)))
      (else #f))))
;; `eq?` of two `other`s: unit is unit, and a mutable one is itself; any
;; other (a product, a sum, the control) #f, which `eq?` allows of
;; immutable data.
(define ev-other-eq? (->* (other other) bool)
  (lambda (a b)
    (tagcase a
      (o-unit () (tagcase b (o-unit () #t) (else y #f)))
      (o-icell (c) (tagcase b (o-icell (d) (eq? c d)) (else y #f)))
      (o-blob (fs bs fz) (tagcase b (o-blob (gs cs gz) (eq? fs gs)) (else y #f)))
      ;; Owner and offset, as the machines' one word.
      (o-bref (o i) (tagcase b (o-bref (p j) (and (= i j) (ev-same-blob? o p))) (else y #f)))
      (o-bytes (x) (tagcase b (o-bytes (y) (eq? x y)) (else y #f)))
      (o-vec (x) (tagcase b (o-vec (y) (eq? x y)) (else y #f)))
      (o-eqt (x d n o s) (tagcase b (o-eqt (y e m q t) (eq? x y)) (else y #f)))
      (o-walk (x n p) (tagcase b (o-walk (y m q) (eq? p q)) (else y #f)))
      (o-mstr (x) (tagcase b (o-mstr (y) (eq? x y)) (else y #f)))
      (o-bytesv (x) (tagcase b (o-bytesv (y) (eq? x y)) (else y #f)))
      (o-strv (x) (tagcase b (o-strv (y) (eq? x y)) (else y #f)))
      (o-host (x) (tagcase b (o-host (y) (eq? x y)) (else y #f)))
      (else y #f))))

;; `eq?` of two values, as the machines have it: the same mutable object;
;; atoms the same word; not a procedure, an `f64` or an `f32`.
(define ev-eq? (->* (val val) bool)
  (lambda (a b)
    (typecase a
      (procedure f #f) (f64 x #f) (f32 x #f)
      (sum o (typecase b (sum p (ev-other-eq? o p)) (else #f)))
      (else (eq? a b)))))

;; Mappings (`make-mapping`): each an association list here, its keys told
;; apart as its keys' description says (`TODO.md` §317; how it is written,
;; `fixpt_runtime::eqtable`): equal keys one entry. Its entries are in the
;; order the machines' walks give them: a new key's last; a delete moving
;; the last entry to the place emptied, or, in an ordered mapping, keeping
;; the others' order. Its count of changes is bumped where theirs is,
;; though not as often (they bump it for moves of their own), and a walk
;; looks only at whether it changed.
(hide (define-type entries (listof (pairof val val @v) @v)))
(define ev-make-eqt (->* (val bool) val) (lambda (d o) (ev-make-stored-eqt d o (the val #f))))
;; One whose fifth field is `s` (`eval-types.fx`).
(define ev-make-stored-eqt (->* (val bool val) val)
  (lambda (d o s)
    (the val (o-eqt (the (ref entries @v) (new nil)) d (the (ref int @v) (new 0)) o s))))
;; The store a mapping is a snapshot of: its directory and version, a pair;
;; else `#f`.
(define ev-eqt-store (->* (val) val)
  (lambda (t) (tagcase (as-other t "a mapping") (o-eqt (es d n o s) s) (else y (the val #f)))))
(define ev-eqt-entries (->* (val) (ref entries @v))
  (lambda (t)
    (tagcase (as-other t "a mapping")
      (o-eqt (es d n o s) es)
      (else y (efail-expected "a mapping")))))
(define ev-eqt-keys (->* (val) val)
  (lambda (t)
    (tagcase (as-other t "a mapping")
      (o-eqt (es d n o s) d)
      (else y (efail-expected "a mapping")))))
(define ev-eqt-version (->* (val) (ref int @v))
  (lambda (t)
    (tagcase (as-other t "a mapping")
      (o-eqt (es d n o s) n)
      (else y (efail-expected "a mapping")))))
(define ev-eqt-ordered? (->* (val) bool)
  (lambda (t)
    (tagcase (as-other t "a mapping")
      (o-eqt (es d n o s) o)
      (else y (efail-expected "a mapping")))))
(define ev-eqt-bump! (->* (val) unit)
  (lambda (t) (let ((n (ev-eqt-version t))) (set n (+ (get n) 1)))))
;; The entries from the one of key `k`, or none.
(define ev-eqt-entry (->* (val entries val) entries)
  (lambda (d es k)
    (cond ((null? es) nil)
          ((ev-key-same? d (car (car es)) k nil) es)
          (else (ev-eqt-entry d (cdr es) k)))))
(define ev-eqt-find (->* (val val) entries)
  (lambda (t k) (ev-eqt-entry (ev-eqt-keys t) (get (ev-eqt-entries t)) k)))
(define ev-eqt-ref (->* (val val val) val)
  (lambda (t k dflt) (let ((e (ev-eqt-find t k))) (if (null? e) dflt (cdr (car e))))))
(define ev-eqt-has? (->* (val val) bool)
  (lambda (t k) (not (null? (ev-eqt-find t k)))))
(define ev-eqt-snoc (->* (entries val val) entries)
  (lambda (es k v)
    (if (null? es) (cons (cons k v) nil) (cons (car es) (ev-eqt-snoc (cdr es) k v)))))
(define ev-eqt-set! (->* (val val val) val)
  (lambda (t k v)
    (let* ((es (ev-eqt-entries t)) (e (ev-eqt-find t k)))
      (begin (if (null? e)
                 (begin (set es (ev-eqt-snoc (get es) k v)) (ev-eqt-bump! t))
                 (set-cdr! (car e) v))
             the-unit))))
(define ev-eqt-without (->* (val entries val) entries)
  (lambda (d es k)
    (cond ((null? es) nil)
          ((ev-key-same? d (car (car es)) k nil) (cdr es))
          (else (cons (car es) (ev-eqt-without d (cdr es) k))))))
;; The last entry, of entries not none; and the entries but it.
(define ev-eqt-last (->* (entries) (pairof val val @v))
  (lambda (es) (if (null? (cdr es)) (car es) (ev-eqt-last (cdr es)))))
(define ev-eqt-but-last (->* (entries) entries)
  (lambda (es) (if (null? (cdr es)) nil (cons (car es) (ev-eqt-but-last (cdr es))))))
(define ev-eqt-delete! (->* (val val) val)
  (lambda (t k)
    (let ((es (ev-eqt-entries t)) (e (ev-eqt-find t k)))
      (begin
        (if (null? e)
            the-unit
            (begin
              (ev-eqt-bump! t)
              (if (ev-eqt-ordered? t)
                  (set es (ev-eqt-without (ev-eqt-keys t) (get es) k))
                  (let ((last (ev-eqt-last (get es))))
                    (begin (set-car! (car e) (car last)) (set-cdr! (car e) (cdr last))
                           (set es (ev-eqt-but-last (get es))))))
              the-unit))
        the-unit))))
(define ev-eqt-count (->* (val) int)
  (lambda (t) (ev-count-entries (get (ev-eqt-entries t)) 0)))
(define ev-count-entries (->* (entries int) int)
  (lambda (es n) (if (null? es) n (ev-count-entries (cdr es) (+ n 1)))))
;; `k`'s value as `mapping-lookup` gives it, a sum; and `t` emptied (`TODO.md` §324).
(define ev-eqt-lookup (->* (val val) val)
  (lambda (t k)
    (let ((e (ev-eqt-find t k)))
      (the val (if (null? e) (o-sum 'none the-unit) (o-sum 'some (cdr (car e))))))))
;; `mapping-update!`'s entry here its lookup's sum (each mapping an association list,
;; its key found again to set it); its value, or the default.
(define ev-eqt-entry-value (->* (val val) val)
  (lambda (e d)
    (tagcase (as-other e "a mapping's entry")
      (o-sum (t x) (if (symbol=? t 'some) x d))
      (else y d))))
(define ev-eqt-clear! (->* (val) val)
  (lambda (t) (let ((es (ev-eqt-entries t))) (begin (set es nil) (ev-eqt-bump! t) the-unit))))
;; A walk of mapping `t` (`mapping-walk`), and its steps, each failing as the
;; machines' do (`fixpt_runtime::eqtable::walk`) once `t` has changed.
(define ev-walk (->* (val) val)
  (lambda (t)
    (the val (o-walk t (get (ev-eqt-version t)) (the (ref int @v) (new -1))))))
;; The walk's mapping, place, and whether the mapping is as it was.
(define ev-walk-parts (->* (val) (pairof val (ref int @v) @v))
  (lambda (w)
    (tagcase (as-other w "a mapping walk")
      (o-walk (t n p)
        (if (= n (get (ev-eqt-version t)))
            (cons t p)
            (efail "mapping-walk: the mapping changed during the walk")))
      (else y (efail-expected "a mapping walk")))))
(define ev-walk-next! (->* (val) val)
  (lambda (w)
    (let* ((tp (ev-walk-parts w)) (p (cdr tp)) (i (+ (get p) 1)))
      (cond ((= (get p) -2) #f)
            ((< i (ev-eqt-count (car tp))) (begin (set p i) #t))
            (else (begin (set p -2) #f))))))
;; The entry the walk is at.
(define ev-walk-entry (->* (val) (pairof val val @v))
  (lambda (w)
    (let* ((tp (ev-walk-parts w)) (i (get (cdr tp))))
      (if (< i 0)
          (efail "mapping-walk: the walk is at no entry")
          (ev-eqt-nth (get (ev-eqt-entries (car tp))) i)))))
(define ev-eqt-nth (->* (entries int) (pairof val val @v))
  (lambda (es i) (if (= i 0) (car es) (ev-eqt-nth (cdr es) (- i 1)))))
(define ev-walk-key (->* (val) val) (lambda (w) (car (ev-walk-entry w))))
(define ev-walk-value (->* (val) val) (lambda (w) (cdr (ev-walk-entry w))))
;; A description, of integers and symbols in lists, as values.
(define ev-datum-val (->* (datum) val)
  (lambda (d)
    (typecase d
      (pair p (the val (cons (ev-datum-val (car p)) (ev-datum-val (cdr p)))))
      (int n n)
      (symbol s s)
      (else nil))))
;; A description's names (`(9 n d)`) in force, innermost first.
(hide (define-type key-names (listof (pairof int val @v) @v)))
(define ev-key-code (->* (val) int) (lambda (v) (typecase v (int n n) (else -1))))
(define ev-key-nth (->* (val int) val)
  (lambda (l i) (typecase l (pair p (if (= i 0) (car p) (ev-key-nth (cdr p) (- i 1)))) (else nil))))
(define ev-key-named (->* (key-names int) val)
  (lambda (ns n)
    (cond ((null? ns) (efail "a key's description names what nothing named"))
          ((= (car (car ns)) n) (cdr (car ns)))
          (else (ev-key-named (cdr ns) n)))))
;; Whether `a` and `b` are one key, as `d` describes them.
(define ev-key-same? (->* (val val val key-names) bool)
  (lambda (d a b names)
    (if (ev-eq? a b)
        #t
        (let ((c (ev-key-code d)))
          (if (>= c 0)
              (ev-key-whole? c a b)
              (let ((c (ev-key-code (ev-key-nth d 0))))
                (case c
                  ((5) (ev-key-fields? (ev-key-tail d) (ev-key-fields a) (ev-key-fields b) names))
                  ((6) (ev-key-sums? (ev-key-tail d) a b names))
                  ((7) (and (pair? a) (pair? b) (ev-key-pairs? d (as-pair a) (as-pair b) names)))
                  ((9) (let ((n (ev-key-code (ev-key-nth d 1))) (e (ev-key-nth d 2)))
                         (ev-key-same? e a b (cons (cons n e) names))))
                  ((10) (let ((e (ev-key-named names (ev-key-code (ev-key-nth d 1)))))
                          (ev-key-same? e a b names)))
                  (else #f))))))))
;; `%sched`'s operations on a socket or a listener (59-61, `TODO.md` §337,
;; 7): the machines' handle given where the evaluator's value holds one.
(define ev-sched-socket (->* (int val val) val)
  (lambda (n a b)
    (if (= n 61)
        ((proj %sched val val val) n a b)
        (tagcase (as-other a "a socket")
          (o-socket (s) ((proj %sched socket val val) n s b))
          (o-listener (l) ((proj %sched listener val val) n l b))
          (else y (efail "a socket, or a listener"))))))
;; `eqv?`: `a` and `b` one key of a table whose keys `d` describes.
(define ev-eqv? (->* (val val val) bool) (lambda (d a b) (ev-key-same? d a b nil)))
;; Two pairs, `(7 a d)`: by their `car`s, then their `cdr`s.
(define ev-key-pairs? (->* (val (pairof val val @v) (pairof val val @v) key-names) bool)
  (lambda (d p q names)
    (and (ev-key-same? (ev-key-nth d 1) (car p) (car q) names)
         (ev-key-same? (ev-key-nth d 2) (cdr p) (cdr q) names))))
(define ev-key-tail (->* (val) val) (lambda (d) (typecase d (pair p (cdr p)) (else nil))))
(hide (define-type key-fields (listof (pairof symbol val @v) @v)))
(define ev-key-fields (->* (val) key-fields)
  (lambda (v) (tagcase (as-other v "a product") (o-product (fs) fs) (else y nil))))
(define ev-key-fields? (->* (val key-fields key-fields key-names) bool)
  (lambda (ds xs ys names)
    (cond ((or (null? xs) (null? ys)) (and (null? xs) (null? ys)))
          ((ev-key-same? (ev-key-nth ds 0) (cdr (car xs)) (cdr (car ys)) names)
           (ev-key-fields? (ev-key-tail ds) (cdr xs) (cdr ys) names))
          (else #f))))
(define ev-key-sums? (->* (val val val key-names) bool)
  (lambda (arms a b names)
    (tagcase (as-other a "a sum")
      (o-sum (s x)
        (tagcase (as-other b "a sum")
          (o-sum (t y) (and (symbol=? s t) (ev-key-same? (ev-key-arm arms s) x y names)))
          (else z #f)))
      (else z #f))))
(define ev-key-arm (->* (val symbol) val)
  (lambda (arms s)
    (let ((arm (ev-key-nth arms 0)))
      (typecase (ev-key-nth arm 0)
        (symbol t (if (symbol=? s t) (ev-key-nth arm 1) (ev-key-arm (ev-key-tail arms) s)))
        (else (efail "a sum's tag that its key's description has not"))))))
;; Compared whole: 0 by identity, 1 by value (as `eqv?`: a float by its
;; bits), 2 a string's contents, 3 a `utf8`'s, 4 a bytevector's.
(define ev-key-whole? (->* (int val val) bool)
  (lambda (c a b)
    (case c
      ((1) (typecase a
             (int x (typecase b (int y (= x y)) (else #f)))
             (f64 x (typecase b (f64 y (= (u64->int (f64->bits x)) (u64->int (f64->bits y))))
                      (else #f)))
             (f32 x (typecase b (f32 y (= (u32->int (f32->bits x)) (u32->int (f32->bits y))))
                      (else #f)))
             (char x (typecase b (char y (char=? x y)) (else #f)))
             (else #f)))
      ((2) (string=? (as-str a) (as-str b)))
      ((3) (utf8=? (as-utf8 a) (as-utf8 b)))
      ((4) (bytevector=? (as-bytes a) (as-bytes b)))
      (else #f))))

;; `equal?` (`TODO.md` §321; `fixpt_runtime::equal::datum_equal`): two
;; data, cyclic or not, the same tree. Pairs and vectors part by part, each
;; two compared taken to be equal from then on, so a cycle is walked once:
;; pairs in a table by identity (`seen`), each with those taken to be equal
;; to it, vectors in a list (`done`). Atoms as a table by value compares its
;; keys (`ev-key-whole?`), strings, `utf8` and bytevectors by contents.
(hide (define-type twos (listof (pairof val val @v) @v)))
(hide (define-type pairv (pairof val val @v)))
(hide (define-type seen-pairs (mapping pairv (listof pairv @v) @v)))
(define ev-equal? (->* (val val) bool)
  (lambda (a b)
    (ev-equal-each (the twos (list (cons a b))) (the twos nil)
                   (the seen-pairs (make-mapping (identity-of pairv))))))
(define ev-equal-each (->* (twos twos seen-pairs) bool)
  (lambda (work done seen)
    (if (null? work)
        #t
        (let ((a (car (car work))) (b (cdr (car work))) (rest (cdr work)))
          (cond ((ev-eq? a b) (ev-equal-each rest done seen))
                ((and (pair? a) (pair? b))
                 (let ((p (as-pair a)) (q (as-pair b)))
                   (if (ev-pair-seen? q (mapping-ref seen p (the (listof pairv @v) nil)))
                       (ev-equal-each rest done seen)
                       (let ((more (the twos (cons (cons (car p) (car q))
                                                   (cons (cons (cdr p) (cdr q)) rest)))))
                         (begin
                           (mapping-set! seen p
                                         (cons q (mapping-ref seen p (the (listof pairv @v) nil))))
                           (ev-equal-each more done seen))))))
                ((and (ev-vec? a) (ev-vec? b))
                 (let ((x (ev-vec a)) (y (ev-vec b)))
                   (cond ((ev-assumed? a b done) (ev-equal-each rest done seen))
                         ((= (array-length x) (array-length y))
                          (ev-equal-each (ev-vec-twos x y (- (array-length x) 1) rest)
                                         (cons (cons a b) done) seen))
                         (else #f))))
                ((ev-atoms-equal? a b) (ev-equal-each rest done seen))
                (else #f))))))
(define ev-pair-seen? (->* (pairv (listof pairv @v)) bool)
  (lambda (q qs) (and (not (null? qs)) (or (eq? q (car qs)) (ev-pair-seen? q (cdr qs))))))
(define ev-assumed? (->* (val val twos) bool)
  (lambda (a b done)
    (and (not (null? done))
         (or (and (ev-eq? a (car (car done))) (ev-eq? b (cdr (car done))))
             (ev-assumed? a b (cdr done))))))
(define ev-vec? (->* (val) bool)
  (lambda (v) (typecase v (sum o (tagcase o (o-vec (xs) #t) (else y #f))) (else #f))))
(define ev-vec (->* (val) (arrayof val @v))
  (lambda (v)
    (tagcase (as-other v "a vector") (o-vec (xs) xs) (else y (efail-expected "a vector")))))
;; Vectors `x` and `y`'s elements to `i`, two by two, onto `rest`.
(define ev-vec-twos (->* ((arrayof val @v) (arrayof val @v) int twos) twos)
  (lambda (x y i rest)
    (if (< i 0)
        rest
        (ev-vec-twos x y (- i 1) (cons (cons (array-ref x i) (array-ref y i)) rest)))))
(define ev-atoms-equal? (->* (val val) bool)
  (lambda (a b)
    (cond ((ev-key-whole? 1 a b) #t)
          ((and (ev-text? a) (ev-text? b)) (string=? (as-str a) (as-str b)))
          ((and (utf8? a) (utf8? b)) (utf8=? (as-utf8 a) (as-utf8 b)))
          ((and (ev-bytes? a) (ev-bytes? b)) (bytevector=? (as-bytes a) (as-bytes b)))
          (else #f))))
(define ev-text? (->* (val) bool)
  (lambda (v)
    (or (string? v) (typecase v (sum o (tagcase o (o-mstr (m) #t) (else y #f))) (else #f)))))
(define ev-bytes? (->* (val) bool)
  (lambda (v) (typecase v (sum o (tagcase o (o-bytes (b) #t) (else y #f))) (else #f))))

;; The program's scheduler's `preempt` (`fx26:processes.fx`), one of the
;; evaluator's values, which this evaluator calls at its own polls: kept
;; here, not given to the runtime, whose machines would call it as theirs
;; (`ev-sched`). And how many applications until the next poll.
(define ev-preempt (ref val @v) (new #f))
(define ev-ticks (ref int @v) (new 0))
(define ev-preempt-set! (->* (val) unit)
  (lambda (f) (set ev-preempt f)))
;; A poll, at each application: every 4096th, the program's `preempt`
;; called, if the runtime says the scheduler would have another task run
;; (`fixpt_runtime::sched`, operation 31).
(define ev-poll (->* () unit)
  (lambda ()
    (let ((t (- (get ev-ticks) 1)))
      (if (> t 0)
          (set ev-ticks t)
          (begin
            (set ev-ticks 4096)
            (if (and (procedure? (get ev-preempt)) ((proj %sched val val bool) 31 #f #f))
                (begin (apply-val (get ev-preempt) nil) ((proj %sched val val val) 32 #f #f) #u)
                #u))))))

;; Quoted data interned (TODO §51), as the heap interns them
;; (`Heap::intern_datum`): a pair found by its interned parts, a string by
;; its characters, a float by its bits and a vector by its elements; so a
;; quote is one value each time, and equal quotes one. A table, as the
;; heap's: buckets by a hash of each datum's parts, each entry a hash and
;; its value, so that interning takes time in proportion to what is
;; interned (TODO §229).
(define-type ev-entries (listof (pairof int val @v) @v))
(define ev-interned (ref (arrayof ev-entries @v) @v)
  (new (the (arrayof ev-entries @v) (make-array 64 (the ev-entries nil)))))
(define ev-interned-count (ref int @v) (new 0))
(define ev-mix (->* (int int) int)
  (lambda (h x) (modulo (+ (* h 31) (modulo x 1073741789)) 1073741789)))
;; An atom's hash, by what it is: what interning is keyed by.
(define ev-atom-hash (->* (val) int)
  (lambda (v)
    (typecase v
      (int n (ev-mix 2 n)) (char c (ev-mix 3 (char->integer c))) (bool b (if b 5 7))
      (string s (ev-mix 11 (string-hash s))) (symbol s (ev-mix 13 (symbol-name-hash s)))
      (keyword k (ev-mix 17 (symbol-name-hash (keyword->symbol k))))
      (f64 x (ev-mix 19 (string-hash (f64->string x))))
      (else 0))))

;; Whether parts `a` and `b`, interned, are one: the same object, or a
;; float of the same bits, as the heap keeps one of each.
(define ev-same-part? (->* (val val) bool)
  (lambda (a b)
    (typecase a
      (f64 x (typecase b (f64 y (u64= (f64->bits x) (f64->bits y))) (else #f)))
      (else (ev-eq? a b)))))
;; Whether vectors `xs` and `ys`, their elements interned, are one, from `i`.
(define ev-same-elements? (->* ((arrayof val @v) (arrayof val @v) int) bool)
  (lambda (xs ys i)
    (or (< i 0)
        (and (ev-same-part? (array-ref xs i) (array-ref ys i)) (ev-same-elements? xs ys (- i 1))))))

;; Whether `a`, interned, is what `b`, its parts interned, is.
(define ev-same-datum? (->* (val val) bool)
  (lambda (a b)
    (cond ((pair? a)
           (and (pair? b) (ev-same-part? (car a) (car b)) (ev-same-part? (cdr a) (cdr b))))
          ((string? a) (and (string? b) (string=? a b)))
          ((f64? a) (ev-same-part? a b))
          (else
            (typecase a
              (sum o
                (tagcase o
                  (o-vec (xs)
                    (typecase b
                      (sum p (tagcase p
                               (o-vec (ys) (and (= (array-length xs) (array-length ys))
                                                (ev-same-elements? xs ys (- (array-length xs) 1))))
                               (else y #f)))
                      (else #f)))
                  (o-bytes (xs)
                    (typecase b
                      (sum p (tagcase p (o-bytes (ys) (bytevector=? xs ys)) (else y #f)))
                      (else #f)))
                  (else y #f)))
              (else #f))))))

;; The entry of `es` that is `c`, of hash `h`, or none.
(define ev-entry-of (->* (ev-entries val int) ev-entries)
  (lambda (es c h)
    (cond ((null? es) nil)
          ((and (= (car (car es)) h) (ev-same-datum? (cdr (car es)) c)) es)
          (else (ev-entry-of (cdr es) c h)))))
;; Entries `es` into buckets `bs`.
(define ev-rebucket! (->* (ev-entries (arrayof ev-entries @v)) unit)
  (lambda (es bs)
    (if (null? es)
        #u
        (let ((i (modulo (car (car es)) (array-length bs))))
          (begin (array-set! bs i (cons (car es) (array-ref bs i))) (ev-rebucket! (cdr es) bs))))))
;; The table's buckets from `i` down into `bs`.
(define ev-rebucket-all! (->* ((arrayof ev-entries @v) int (arrayof ev-entries @v)) unit)
  (lambda (old i bs)
    (if (< i 0) #u (begin (ev-rebucket! (array-ref old i) bs) (ev-rebucket-all! old (- i 1) bs)))))

;; `c`, of hash `h`, interned: the value equal to it, or it, interned from
;; now on; with its hash.
(define ev-intern-as (->* (val int) (pairof val int @v))
  (lambda (c h)
    (let* ((bs (get ev-interned))
           (i (modulo h (array-length bs)))
           (found (ev-entry-of (array-ref bs i) c h)))
      (if (not (null? found))
          (cons (cdr (car found)) h)
          (begin
            (array-set! bs i (cons (cons h c) (array-ref bs i)))
            (set ev-interned-count (+ (get ev-interned-count) 1))
            (if (> (get ev-interned-count) (* 2 (array-length bs)))
                (let ((more (the (arrayof ev-entries @v)
                                 (make-array (* 4 (array-length bs)) (the ev-entries nil)))))
                  (begin (ev-rebucket-all! bs (- (array-length bs) 1) more) (set ev-interned more)))
                #u)
            (cons c h))))))

;; A list's pairs from `v` on, the last first, onto `acc`; and what ends
;; it.
(define ev-spine (->* (val (listof (pairof val val @v) @v)) (listof (pairof val val @v) @v))
  (lambda (v acc) (if (pair? v) (ev-spine (cdr v) (cons v acc)) acc)))
(define ev-spine-end (->* (val) val)
  (lambda (v) (if (pair? v) (ev-spine-end (cdr v)) v)))
;; Pairs `ps`, the last first, interned over `dh`, the rest interned with
;; its hash: a loop down a list's spine, as the heap's, so that a long list
;; takes no stack.
(define ev-intern-spine
  (->* ((listof (pairof val val @v) @v) (pairof val int @v)) (pairof val int @v))
  (lambda (ps dh)
    (if (null? ps)
        dh
        (let* ((p (car ps)) (ah (ev-interned-h (car p))) (a (car ah)) (d (car dh)))
          (ev-intern-spine
            (cdr ps)
            (ev-intern-as
              (if (and (ev-same-part? a (car p)) (ev-same-part? d (cdr p))) p (cons a d))
              (ev-mix (ev-mix 23 (cdr ah)) (cdr dh))))))))
;; Vector `xs`'s elements, interned, from `i`, into `ys`; the hash of all
;; from `i` on, from `h`.
(define ev-intern-elements! (->* ((arrayof val @v) (arrayof val @v) int int) int)
  (lambda (xs ys i h)
    (if (< i 0)
        h
        (let ((yh (ev-interned-h (array-ref xs i))))
          (begin (array-set! ys i (car yh))
                 (ev-intern-elements! xs ys (- i 1) (ev-mix h (cdr yh))))))))

;; Bytevector `b`'s hash, its bytes from `i` down mixed into `h`.
(define ev-bytes-hash (->* ((bytevectorof @v) int int) int)
  (lambda (b i h)
    (if (< i 0) h (ev-bytes-hash b (- i 1) (ev-mix h (u8->int (bytevector-u8-ref b i)))))))
;; `v` interned, with its hash.
(define ev-interned-h (->* (val) (pairof val int @v))
  (lambda (v)
    (cond ((pair? v) (ev-intern-spine (ev-spine v nil) (ev-interned-h (ev-spine-end v))))
          ((or (string? v) (f64? v)) (ev-intern-as v (ev-atom-hash v)))
          (else
            (typecase v
              (sum o
                (tagcase o
                  (o-vec (xs)
                    (let* ((n (array-length xs))
                           (ys (the (arrayof val @v) (make-array n (the val #f))))
                           (h (ev-intern-elements! xs ys (- n 1) 29)))
                      (ev-intern-as
                        (if (ev-same-elements? xs ys (- n 1)) v (the val (o-vec ys))) h)))
                  (o-bytes (b) (ev-intern-as v (ev-bytes-hash b (- (bytevector-length b) 1) 31)))
                  (else y (cons v 0))))
              (else (cons v (ev-atom-hash v))))))))
(define ev-intern (->* (val) val) (lambda (v) (car (ev-interned-h v))))

;; How many fields `fs` has.
(define ev-count (->* (vfields) int)
  (lambda (fs) (if (null? fs) 0 (+ 1 (ev-count (cdr fs))))))

;; A bytevector's bytes up to `i`, space-separated as Scheme writes them,
;; before `acc`, those after.
(define show-bytes
  (->* ((bytevectorof @v) int string) string)
  (lambda (b i acc)
    (if (< i 0)
        acc
        (let ((x (int->string (bytevector-u8-ref b i))))
          (show-bytes b (- i 1) (if (string=? acc "") x (k-cat3 x " " acc)))))))

;; A vector's elements up to `i`, space-separated, before `acc`, those after.
(define show-vec (->* ((arrayof val @v) int string) string)
  (lambda (xs i acc)
    (if (< i 0)
        acc
        (let ((x (show-val (array-ref xs i))))
          (show-vec xs (- i 1) (if (string=? acc "") x (k-cat3 x " " acc)))))))

;; How Scheme writes a bloblet of `n` fields and `m` bytes.
(define show-bloblet (->* (int int) string)
  (lambda (n m) (k-cat5 "#<bloblet " (int->string n) " fields " (int->string m) " bytes>")))

(define show-other (->* (other) string)
  (lambda (o)
    (tagcase o
      (o-unit () "#u")
      (o-product (fs) (k-cat3 "#<product of " (int->string (ev-count fs)) ">"))
      (o-sum (t x) (k-cat3 "#<sum " (symbol->string t) ">"))
      (o-icell (c) "#<icell 4 fields 0 bytes>")
      (o-blob (fs bs fz) (show-bloblet (+ 1 (array-length fs)) (array-length bs)))
      (o-bref (o i) (k-cat3 "#<suffix-ref bloblet +" (int->string i) ">"))
      (o-bytes (b) (k-cat3 "#u8(" (show-bytes b (- (bytevector-length b) 1) "") ")"))
      (o-socket (s) "#<socket>")
      (o-listener (l) "#<listener>")
      (o-vec (xs) (k-cat3 "#(" (show-vec xs (- (array-length xs) 1) "") ")"))
      (o-eqt (es d n o s) "#<mapping>")
      (o-walk (t n p) "#<mapping-walk>")
      (o-mstr (m) (let ((t (list->string (string->list m)))) (if (get ev-writing) (%written t) t)))
      (o-bytesv (s)
        (let ((b (the (bytevectorof @v) (bytes->bytevector s))))
          (k-cat3 "#u8(" (show-bytes b (- (bytevector-length b) 1) "") ")")))
      (o-strv (s) (if (get ev-writing) (%written (str->string s)) (str->string s)))
      (o-tag (t) "#<prompt-tag>")
      (o-cont (k) "#<continuation>")
      (o-once (k s) "#<continuation>")
      (o-esc (k) "#<continuation>")
      (o-key (k) "#<mark-key>")
      (o-host (h) "#<session>"))))

;; `#Ltag"text"` if `p` is a tagged literal's list, `(literal:tag
;; #utf8"text")`, as the machines write one; else "".
(define show-tagged (->* ((pairof val val @v)) string)
  (lambda (p)
    (typecase (car p)
      (symbol h
        (typecase (cdr p)
          (pair q (if (null? (cdr q))
                      (typecase (car q) (utf8 u (tagged-text (symbol->string h) u)) (else ""))
                      ""))
          (else "")))
      (else ""))))
(define tagged-text (->* (string utf8) string)
  (lambda (h u)
    (let ((n (string-length h)))
      (if (and (> n 8) (string=? (substring h 0 8) "literal:") (tag-chars? h 8))
          (k-cat3 "#L" (substring h 8 n) (%written (utf8->string u)))
          ""))))
;; Whether `s`'s characters from `i` are a tag's: ASCII letters, digits and
;; `-` (the reader's `tag-chars?`).
(define tag-chars? (->* (string int) bool)
  (lambda (s i)
    (or (= i (string-length s))
        (let ((k (char->integer (string-ref s i))))
          (and (or (and (>= k 48) (<= k 57)) (and (>= k 65) (<= k 90))
                   (and (>= k 97) (<= k 122)) (= k 45))
               (tag-chars? s (+ i 1)))))))

;; Whether a value is written, as `write` writes it, or displayed: its text as
;; itself (`ev-show-whole`).
(define ev-writing (ref bool @v) (new #t))
;; A value as Scheme would write it. A list may be cyclic (built with
;; `set-cdr!`), so the walk has fuel: past it, `…`. The car of a pair gets
;; half what is left, so a cycle through cars and cdrs alike stays bounded.
(define-rec
  (show-val (->* (val) string)
    (lambda (v) (show-val-in v 10000)))
  (show-val-in (->* (val int) string)
    (lambda (v fuel)
      (typecase v
        (int n (int->string n))
        (bool b (if b "#t" "#f"))
        ;; An atom with text, as the machines write it, by their writer.
        ;; Displayed (`ev-writing` false, `ev-show-whole`): text as itself.
        (string s (if (get ev-writing) (%written s) s))
        (char c (if (get ev-writing) (%written c) (list->string (list c))))
        (symbol s (if (get ev-writing) (%written s) (symbol->string s)))
        (keyword k (if (get ev-writing) (%written k)
                       (string-append "#:" (symbol->string (keyword->symbol k)))))
        (utf8 u (if (get ev-writing) (%written u) (utf8->string u)))
        (nil z "()")
        (pair p (let ((t (if (get ev-writing) (show-tagged p) "")))
                  (cond ((not (string=? t "")) t)
                        ((<= fuel 0) "…")
                        (else (k-cat3 "(" (show-items p fuel) ")")))))
        (procedure f "#<procedure>")
        (bloblet a (show-bloblet (+ 1 (array-length a)) 0))
        (f64 x (f64->string x))
        (f32 x (f32->string x))
        (box r "#<box>")
        (sum o (show-other o))
        (else "?"))))
  ;; A list's elements, space-separated, and a dotted tail.
  (show-items (->* ((pairof val val @v) int) string)
    (lambda (p fuel)
      (let ((head (show-val-in (car p) (quotient fuel 2))) (tail (cdr p)))
        (cond ((null? tail) head)
              ((pair? tail)
               (if (<= fuel 1)
                   (string-append head " …")
                   (k-cat3 head " " (show-items tail (- fuel 1)))))
              (else (k-cat3 head " . " (show-val-in tail (- fuel 1)))))))))

;;; ------------------------------------------------------------ display, write

;; `(display e)` and `(write e)` (`TODO.md` §357), run as `(display d e)`: `v`
;; as its description `d` says, as `fixpt_runtime::show` prints it (whose
;; comment says how), by `write` if `w`, else `display`; past 10000 values,
;; `…`, counted alike.
(define ev-show-fuel (ref int @v) (new 0))
(define ev-shown (->* (val val bool) string)
  (lambda (d v w) (begin (set ev-show-fuel 10000) (ev-show-put d v w nil))))
(hide (define-type show-named (productof (1 val) (2 key-names))))
;; `d` with each `(9 n d)` and `(10 n)` looked through; and the names in force.
(define ev-show-unnamed (->* (val key-names) show-named)
  (lambda (d names)
    (case (ev-key-code (ev-key-nth d 0))
      ((9) (let ((e (ev-key-nth d 2)))
             (ev-show-unnamed e (cons (cons (ev-key-code (ev-key-nth d 1)) e) names))))
      ((10) (ev-show-unnamed (ev-key-named names (ev-key-code (ev-key-nth d 1))) names))
      (else (product (1 d) (2 names))))))
;; Of `r`, looked through, a list's next element's description and its
;; rest's, in a list of one: a pair's (7), or reader data's own (14).
(define ev-show-parts (->* (val) (listof (pairof val val @v) @v))
  (lambda (r)
    (case (ev-key-code (ev-key-nth r 0))
      ((7) (list (cons (ev-key-nth r 1) (ev-key-nth r 2))))
      ((14) (list (cons r r)))
      (else nil))))
;; Reader data, whole: written, or displayed.
(define ev-show-whole (->* (val bool) string)
  (lambda (v w)
    (if w
        (show-val v)
        (begin (set ev-writing #f) (let ((s (show-val v))) (begin (set ev-writing #t) s))))))
(define ev-show-tuple? (->* (val int) bool)
  (lambda (fs i)
    (typecase fs
      (pair p (and (typecase (ev-key-nth (car p) 0)
                     (symbol s (string=? (symbol->string s) (int->string i)))
                     (else #f))
                   (ev-show-tuple? (cdr p) (+ i 1))))
      (else #t))))
(define ev-show-field (->* (key-fields symbol) val)
  (lambda (xs l)
    (cond ((null? xs) nil) ((symbol=? (car (car xs)) l) (cdr (car xs)))
          (else (ev-show-field (cdr xs) l)))))
(define ev-show-arm (->* (val symbol) val)
  (lambda (arms t)
    (typecase arms
      (pair p (if (typecase (ev-key-nth (car p) 0) (symbol s (symbol=? s t)) (else #f))
                  (ev-key-nth (car p) 1)
                  (ev-show-arm (cdr p) t)))
      (else nil))))
(define-rec
  (ev-show-put (->* (val val bool key-names) string)
    (lambda (d v w names)
      (if (<= (get ev-show-fuel) 0)
          "…"
          (begin (set ev-show-fuel (- (get ev-show-fuel) 1))
                 (let ((u (ev-show-unnamed d names)))
                   (ev-show-at (extract u 1) v w (extract u 2)))))))
  ;; `ev-show-put`, of a description looked through, with no fuel taken.
  (ev-show-at (->* (val val bool key-names) string)
    (lambda (d v w names)
      (cond ((>= (ev-key-code d) 0) (ev-show-whole v w))
            ((= (ev-key-code (ev-key-nth d 0)) 2)
             (k-cat3 "#<" (typecase (ev-key-nth d 1) (symbol s (symbol->string s)) (else "?")) ">"))
            ;; A rep named (`rep-named`, §359): `#<name …>`.
            ((= (ev-key-code (ev-key-nth d 0)) 15)
             (k-cat3 (string-append "#<" (typecase (ev-key-nth d 1) (string s s) (else "?")))
                     (string-append " " (ev-show-put (ev-key-nth d 2) v w names)) ">"))
            ((null? v) "()")
            (else
             (case (ev-key-code (ev-key-nth d 0))
               ((5) (let ((fs (ev-key-tail d)))
                      (k-cat3 (if (ev-show-tuple? fs 1) "(tuple" "(product")
                              (ev-show-fields fs (ev-key-fields v) (ev-show-tuple? fs 1) w names)
                              ")")))
               ((6) (ev-show-sum (ev-key-tail d) v w names))
               ;; A pair (7); reader data (14): a pair as a list, a vector by
               ;; its elements, an atom whole.
               ((7 14)
                (typecase v
                  (pair p (let* ((ps (car (ev-show-parts d)))
                                 (head (ev-show-put (car ps) (car p) w names))
                                 (tail (ev-show-rest (cdr ps) (cdr p) w names)))
                            (k-cat3 "(" head (string-append tail ")"))))
                  (sum o (tagcase o
                           (o-vec (xs) (k-cat3 "#(" (ev-show-elems d xs 0 w names "") ")"))
                           (else y (ev-show-whole v w))))
                  (else (ev-show-whole v w))))
               ((11) (k-cat3 "#<ref "
                             (ev-show-put (ev-key-nth d 1) (typecase v (box r (get r)) (else nil)) w
                                          names)
                             ">"))
               ((12) (k-cat3 "#("
                             (typecase v (bloblet a (ev-show-elems (ev-key-nth d 1) a 0 w names ""))
                               (else ""))
                             ")"))
               (else "#<?>"))))))
  (ev-show-fueled (->* (val val bool key-names) string)
    (lambda (d v w names)
      (if (<= (get ev-show-fuel) 0)
          "…"
          (begin (set ev-show-fuel (- (get ev-show-fuel) 1)) (ev-show-at d v w names)))))
  ;; A product's fields `fs`, its values `xs` by label.
  (ev-show-fields (->* (val key-fields bool bool key-names) string)
    (lambda (fs xs tuple w names)
      (typecase fs
        (pair p
          (let* ((l (typecase (ev-key-nth (car p) 0) (symbol s s) (else '?)))
                 (one (ev-show-put (ev-key-nth (car p) 1) (ev-show-field xs l) w names))
                 (part (if tuple
                           (string-append " " one)
                           (k-cat5 " (#:" (symbol->string l) " " one ")"))))
            (string-append part (ev-show-fields (cdr p) xs tuple w names))))
        (else ""))))
  (ev-show-sum (->* (val val bool key-names) string)
    (lambda (arms v w names)
      (tagcase (as-other v "a sum")
        (o-sum (t x)
          (let* ((arm (ev-show-arm arms t))
                 (one (if (null? arm) "#<?>" (ev-show-put arm x w names))))
            (k-cat5 "(sum #:" (symbol->string t) " " one ")")))
        (else y "#<?>"))))
  ;; A list's tail `v`, `rest` its description: each element, or `. tail`.
  (ev-show-rest (->* (val val bool key-names) string)
    (lambda (rest v w names)
      (cond ((null? v) "")
            ((<= (get ev-show-fuel) 0) " …")
            (else
             (let* ((u (ev-show-unnamed rest names)) (r (extract u 1)) (ns (extract u 2)))
               (typecase v
                 (pair p
                   (if (null? (ev-show-parts r))
                       (string-append " . " (ev-show-fueled r v w ns))
                       (let* ((ps (car (ev-show-parts r)))
                              (one (ev-show-put (car ps) (car p) w ns)))
                         (k-cat3 " " one (ev-show-rest (cdr ps) (cdr p) w names)))))
                 (else (string-append " . " (ev-show-fueled r v w ns)))))))))
  ;; An array's elements from `i`, after `acc`.
  (ev-show-elems (->* (val (arrayof val @v) int bool key-names string) string)
    (lambda (e a i w names acc)
      (if (>= i (array-length a))
          acc
          (let ((one (ev-show-put e (array-ref a i) w names)))
            (ev-show-elems e a (+ i 1) w names (k-cat3 acc (if (= i 0) "" " ") one)))))))
)))
