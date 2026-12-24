;;; The evaluator's types (`eval-values.fx`, `eval-prims.fx`, `eval-bloblets.fx`,
;;; `eval-core.fx`):
;;; a module file of no state, which each of them loads (`TODO.md` §68). Its
;;; values and their effects, and the signatures of the evaluator's own
;;; modules as the others use them.

;; The checker's types it uses.
(hide (define check-types-types (load-module "fx26:check-types-types.fx")))
(define-type k-ids (select check-types-types k-ids))
(hide (define check-env-types (load-module "fx26:check-env-types.fx")))
(import check-env-types (type k-pick k-picks))
(define-type k-names (select check-types-types k-names))

;; What changing the program's store on @v may do; what a delimited part
;; of the program may do, besides control on @x; and what evaluating may,
;; perhaps without end: what it is given is a module of procedures over
;; `val`, which a procedure may be given itself in, so a call of one is
;; not known to end (`TODO.md` §68).
(define-effect stores (maxeff (read @globals) spin (read @v) (write @v) (alloc @v)))

;; And the world the program's I/O touches (`TODO.md` §84): every kind,
;; since the program it runs may do any.
(define-effect io-any
  (maxeff (io stdin) (io stdout) (io stderr) (io fs-read) (io fs-write) (io clock) (io args)
          (io exit) (io terminal) (io native) (io sys)
          (io process) (io env-read) (io socket)))

;; And the scheduler's state, for the processes and `par` a program makes
;; (`fx26:processes.fx`, which the program loads and this runs).
(define-effect scheduling (maxeff (read @sched) (write @sched) (alloc @sched)))


;; And reading and parsing the code `stage` is given, which this runs
;; itself (`eval-core.fx`'s `ev-stage`), at the front end's regions, and
;; the lists the reader hands back.
(hide (define parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p))))
(import parser-types (effect parses))
(hide (define eager-reader-types ((proj (load-module "fx26:eager-reader-types.fx") @s @e @m @c))))
(import eager-reader-types (effect reading))

;; And checking it, by a front end of its own (`conductor.fx`'s
;; `eval-stage!`): the checker's state, its escapes (which it catches, not
;; shown so: a `prompt` masks no region a free variable names), and what
;; making that front end's modules allocates.
(define-effect checking
  (maxeff (read @t) (write @t) (alloc @t) (read @s) (write @s) (alloc @s) (alloc @e) (alloc @m)
          (alloc @p) (read @k) (write @k) (alloc @k) (alloc @z) (alloc @y) (goto @z) (goto @y)))

(define-effect runs
  (maxeff stores (read @x) (write @x) (alloc @x) io-any scheduling parses reading checking
          (read @c) (alloc @c) gensym flush))

(define-effect evals (maxeff runs (goto @x) (comefrom @x) spin))

;; What that front end gives the evaluator: the code checked, as what it
;; runs and what the checker found of it (as `run-checked-more` is given
;; them), and how many trees its parser has numbered; or why not, placed.
(hide (define check-resolve-types (load-module "fx26:check-resolve-types.fx")))
(define-type ev-ran
  (productof (1 (listof (select check-resolve-types k-run) acyclic))
             (2 (select check-env-types k-facts))
             (3 (select check-env-types k-with-list))
             (4 (select check-env-types k-reshape-list))
             (5 int)))
(define-type ev-staged-out
  (sumof (ran ev-ran)
         (failed (productof (kind (sumof (unread unit) (malformed unit) (refused unit)
                                         (stale unit)))
                            (message string) (start int) (end int)))))
;; The files staged code loads: where each load is, its file's base, why
;; not read, its path, its text and its key (`stage.rs`'s `staged_loads`).
(define-type ev-loads
  (listof (productof (1 int) (2 int) (3 string) (4 string) (5 string) (6 string)) acyclic))
;; Its entry, given the standard environment: the code wrapped, `whole`,
;; the code `len` characters at `k` of it, read at `at`; the type it is
;; checked as, as a rep; the files it loads, moved to `at`; and how many
;; trees were numbered before, which its numbers go on from.
(define-type ev-stage-full
  (subr evals ((listof (select parser-types syn) acyclic) string int int int (bytevectorof @t)
               ev-loads int)
        ev-staged-out))
;; And as the evaluator calls it, the standard environment given.
(define-type ev-stage-entry
  (subr evals (string int int int (bytevectorof @t) ev-loads) ev-staged-out))
;; A session's front end on the evaluator (`conductor.fx`'s `session-take`,
;; `session-walk!`): what the steps it kept since last asked run, and what
;; its checker found of them, taken; and how many trees were numbered
;; elsewhere, which its numbers go on from.
(define-type ev-session-take (subr evals () ev-ran))
(define-type ev-session-walk (subr evals (int) unit))
;; And as the evaluator asks for a session's, by its number
;; (`ev-session-ran`): those, or why not.
(define-type ev-session-entry (subr evals (int) ev-staged-out))

;; A value: as itself, or an `other`, the one sum among them.
(define-type val
  (oneof int f64 f32 char bool string symbol keyword utf8 nil
         (pairof val val @v) (arrayof val @v)
         (subr (maxeff evals spin) ((listof val @v)) val)
         (ref val @v)
         other))

;; A value of no shape of its own: unit (a symbol's shape at run time, so
;; told apart here), a product with its labels (as `extract` names one) or a
;; sum with its tag, an i-cell (whether full, and its value), a bloblet (its
;; fields, and its suffix's bytes), and the evaluator's own control.
(define-datatype other
  (o-unit)
  (o-product (listof (pairof symbol val @v) @v))
  (o-sum symbol val)
  ;; The machines' own, which the scheduler's tasks can wait for.
  (o-icell (icell val @v))
  ;; Its one element whether the bloblet is frozen, whole (`bloblet-freeze`).
  (o-blob (arrayof val @v) (arrayof int @v) (arrayof bool @v))
  ;; A blobref (`TODO.md` §77): its owner, a bloblet, and a byte of its
  ;; suffix.
  (o-bref val int)
  ;; A bytevector (`TODO.md` §84), as the machines have one.
  (o-bytes (bytevectorof @v))
  ;; A socket and a listener (`TODO.md` §337, 7), the machines' handles.
  (o-socket socket)
  (o-listener listener)
  ;; A vector, as a reader makes one in a datum (`datum-list->vector`): its
  ;; elements, in order.
  (o-vec (arrayof val @v))
  ;; A mapping (`make-mapping`): its entries, each a key and its value, in
  ;; the order a walk gives them; its keys' description, which says how they
  ;; are told apart (`TODO.md` §317, `fixpt_runtime::eqtable`); its count of
  ;; changes to which entries it has where, and whether it is ordered; and,
  ;; a store's snapshot, the store's directory and the version read, a pair
  ;; (`ed-store-open`), else `#f`.
  (o-eqt (ref (listof (pairof val val @v) @v) @v) val (ref int @v) bool val)
  ;; A walk of a mapping (`mapping-walk`): the mapping, its count of changes
  ;; when the walk began, and the walk's place, -1 before the first entry,
  ;; -2 after the last.
  (o-walk val int (ref int @v))
  ;; A string made at a region (`(stringof r)`), which may be written; a
  ;; `string` once frozen, as the machines have one object for both.
  (o-mstr (stringof @v))
  ;; A slice of bytes and of a string (`TODO.md` §310), the machines'.
  (o-bytesv (bytesof @v))
  (o-strv (strof @v))
  (o-tag (prompt-tag val val (maxeff runs spin) @x))
  (o-cont (composable val val (maxeff runs spin) @x))
  ;; One taken one-shot, the machine's own (`TODO.md` §98), and whether
  ;; it was resumed: the second resume fails here, as the evaluator fails,
  ;; never reaching the machine's.
  (o-once (oneshot val val (maxeff runs spin) @x) (ref bool @v))
  ;; A `cwcc` escape.
  (o-esc (subr (goto @x) (val) void))
  (o-key (mark-key val @x))
  ;; One of the runtime's, never looked in: a session, or a pending
  ;; definition (`eval-core.fx`, "sessions").
  (o-host (arrayof val @v)))

(define-type vals (listof val @v))

(define-type vproc (subr (maxeff evals spin) (vals) val))

;; A product's fields, by label.
(define-type vfields (listof (pairof symbol val @v) @v))

;; Variables: each name and the cell that holds its value.
(define-type vcell (ref val @v))

(define-type env (listof (pairof symbol vcell @v) @v))

(define-type vtag (prompt-tag val val (maxeff runs spin) @x))

(define-type vcont (composable val val (maxeff runs spin) @x))

(define-datatype eresult (ev-ok val) (ev-err string))

;; The positions a module reshaped from `a` to `b` keeps, in a list of one;
;; none if it is not reshaped.
(define-type ev-at (listof k-picks @v))

;; Those of the `with` from `a` to `b`, in a list of one; none if the checker
;; did not see it (a program run unchecked, `run-program`).
(define-type ev-with-at (listof (productof (1 k-names) (2 k-ids)) @v))

;; The cells of a `define-rec`'s names, and its values put in them.
(define-type vcells (listof vcell @v))

;;; ------------------------------------------------------------ signatures

;; The values module as `eval-prims.fx` and `eval-core.fx` use it.
(define-type eval-values-sig
  (moduleof
   (val apply-val (subr (maxeff evals spin) (val vals) val))
   (val apply1 (subr (maxeff evals spin) (val val) val))
   (val as-array (subr evals (val) (arrayof val @v)))
   (val as-bool (subr evals (val) bool))
   (val as-char (subr evals (val) char))
   (val as-cont (subr (maxeff evals spin) (val) vcont))
   (val as-f32 (subr evals (val) f32))
   (val as-f64 (subr evals (val) f64))
   (val as-fields (subr (maxeff evals spin) (val string) vfields))
   (val as-int (subr evals (val) int))
   (val as-key (subr (maxeff evals spin) (val) (mark-key val @x)))
   (val as-other (subr evals (val string) other))
   (val as-bytes (subr evals (val) (bytevectorof @v)))
   (val as-bytesv (subr evals (val) (bytesof @v)))
   (val as-strv (subr evals (val) (strof @v)))
   (val as-mstr (subr evals (val) (stringof @v)))
   (val as-pair (subr evals (val) (pairof val val @v)))
   (val as-ref (subr evals (val) vcell))
   (val as-str (subr evals (val) string))
   (val as-sym (subr evals (val) symbol))
   (val as-keyword (subr evals (val) keyword))
   (val as-utf8 (subr evals (val) utf8))
   (val as-tag (subr (maxeff evals spin) (val) vtag))
   (val efail (subr evals (string) void))
   (val efail-expected (subr evals (string) void))
   (val ev-arg (subr (maxeff evals spin) (vals int) val))
   (val ev-eq? (subr pure (val val) bool))
   (val ev-make-eqt (subr (maxeff (alloc @v) spin) (val bool) val))
   (val ev-make-stored-eqt (subr (maxeff (alloc @v) spin) (val bool val) val))
   (val ev-eqt-store (subr (maxeff evals spin) (val) val))
   (val ev-walk (subr (maxeff evals spin) (val) val))
   (val ev-walk-next! (subr (maxeff evals spin) (val) val))
   (val ev-walk-key (subr (maxeff evals spin) (val) val))
   (val ev-walk-value (subr (maxeff evals spin) (val) val))
   (val ev-datum-val (subr (maxeff (alloc @v) spin) (datum) val))
   (val ev-eqt-ref (subr (maxeff evals spin) (val val val) val))
   (val ev-eqt-has? (subr (maxeff evals spin) (val val) bool))
   (val ev-eqt-set! (subr (maxeff evals spin) (val val val) val))
   (val ev-eqt-delete! (subr (maxeff evals spin) (val val) val))
   (val ev-eqt-count (subr (maxeff evals spin) (val) int))
   (val ev-eqt-lookup (subr (maxeff evals spin) (val val) val))
   (val ev-eqt-clear! (subr (maxeff evals spin) (val) val))
   (val ev-eqt-entry-value (subr (maxeff evals spin) (val val) val))
   (val ev-equal? (subr (maxeff evals spin) (val val) bool))
   (val ev-eqv? (subr (maxeff evals spin) (val val val) bool))
   (val ev-sched-socket (subr (maxeff evals spin) (int val val) val))
   (val ev-poll (subr (maxeff evals spin) () unit))
   (val ev-preempt-set! (subr (maxeff (write @v) (read @globals) spin) (val) unit))
   (val ev-intern (subr (maxeff stores spin) (val) val))
   (val eval-tag (prompt-tag eresult eresult (maxeff runs spin) @x))
   (val list->val (subr (maxeff (read @globals) (read @x) (alloc @v) spin) ((listof val @x)) val))
   (val show-val (subr (maxeff (read @globals) (read @v) (alloc @v) spin) (val) string))
   (val ev-shown (subr (maxeff evals spin) (val val bool) string))
   (val the-unit val)
   (val val->vals (subr (maxeff (read @globals) (read @v) (alloc @v) spin) (val) vals))
   (val vals->val (subr (maxeff (read @globals) (read @v) (alloc @v) spin) (vals) val))))
;; The bloblets' module as `eval-core.fx` uses it (`eval-bloblets.fx`).
(define-type eval-bloblets-sig
  (moduleof
   (val ev-bloblet (subr (maxeff evals spin) (symbol int vals) val))
   (val ev-bref (subr (maxeff evals spin) (val int) val))
   (val ev-blobref (subr (maxeff evals spin) (symbol int vals) val))
   (val ev-flat-tag (subr (maxeff evals spin) (val int) val))
   (val ev-label-is? (subr (maxeff (read @globals) spin) (val symbol int) bool))
   (val ev-views!
        (subr (maxeff stores spin) ((subr (maxeff stores spin) (symbol vproc) unit)) unit))
   (val ev-declares!
        (subr (maxeff stores spin) ((subr (maxeff stores spin) (symbol vproc) unit) val) unit))))
;; Data as bytes, as `eval-bloblets.fx` uses it (`eval-data.fx`).
(define-type eval-data-sig
  (moduleof
   (val ev-data!
        (subr (maxeff stores spin) ((subr (maxeff stores spin) (symbol vproc) unit)) unit))
   ;; A mapping's file (`TODO.md` §337, 5): its bytes, an `o-bytes`, or why
   ;; none; a file's bytes as a mapping, or `bad`.
   (val ed-mapping->bytes (subr (maxeff evals spin) (val val) val))
   (val ed-mapping-of (subr (maxeff evals spin) (val (bytevectorof @v)) val))
   ;; A mapping's store (the user's, 2026-12-07): opened, a layer added,
   ;; merged, each's sum.
   (val ed-store-open (subr (maxeff evals spin) (val string) val))
   (val ed-store-add (subr (maxeff evals spin) (val string val val) val))
   (val ed-store-merge (subr (maxeff evals spin) (val string) val))
   ;; A layer committed against a snapshot; a file's bytes published.
   (val ed-store-commit (subr (maxeff evals spin) (val val val val) val))
   (val ed-store-publish (subr (maxeff evals spin) (string (bytesof @v) int bool) val))
   ;; An I/O operation's sum as the evaluator's value, a failure's.
   (val ev-io-sum (subr (maxeff evals spin) (symbol) val))
   (val ev-io-error (subr (maxeff evals spin) (io-error) val))))
;; The primitives' module as `eval-core.fx` uses it.
(define-type eval-prims-sig
  (moduleof
   (val prim! (subr (maxeff stores spin) (symbol vproc) unit))
   (val standard (subr (maxeff evals spin) (symbol) val))))
