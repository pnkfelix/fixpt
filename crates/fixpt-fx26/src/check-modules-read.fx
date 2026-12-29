;;; The checker, in FX-26: first-class modules' descriptions, read
;;; (`docs/research/first-class-modules.md`, stage M2): `moduleof` and
;;; `select`, and a `module`'s items, in one recursive group with the
;;; expression walk (`check-resolve.fx`'s), as a module is an expression
;;; and its items hold them. Before `check-modules.fx`.

;; Its types, those it uses of the files before it, and the signatures of
;; what it is given.
;; Its types (`check-modules-types.fx`, its file's after it), loaded before the
;; module so that they are not among its values; the module names what it
;; uses of them.
(let* ((check-modules-types (load-module "fx26:check-modules-types.fx"))
       (check-types-types (load-module "fx26:check-types-types.fx"))
       (check-synth-types (load-module "fx26:check-synth-types.fx"))
       (parser-types ((proj (load-module "fx26:parser-types.fx") @s @e @m @c @p)))
       (check-resolve-types (load-module "fx26:check-resolve-types.fx"))
       (check-read-types (load-module "fx26:check-read-types.fx"))
       (check-env-types (load-module "fx26:check-env-types.fx"))
       (check-syntax-types (load-module "fx26:check-syntax-types.fx"))
       (check-read-descs-types (load-module "fx26:check-read-descs-types.fx"))
       (check-subst-types (load-module "fx26:check-subst-types.fx"))
       (reader-types (load-module "fx26:reader-types.fx"))
       (eager-reader-types ((proj (load-module "fx26:eager-reader-types.fx") @s @e @m @c))))
  ;; What it is given: the modules of the files before it that it uses.
  (lambda ((check-types (select check-types-types check-types-sig))
           (check-resolve (select check-resolve-types check-resolve-sig))
           (check-syntax (select check-syntax-types check-syntax-sig))
           (check-read (select check-read-types check-read-sig))
           (check-env (select check-env-types check-env-sig))
           (check-read-descs (select check-read-descs-types check-read-descs-sig))
           (check-subst (select check-subst-types check-subst-sig))
           (parser (select reader-types parser-sig)))
    (module
(hide (include check-modules-types) (include check-types-types) (include check-synth-types)
      (include parser-types) (include check-resolve-types) (include check-read-types)
      (include check-env-types) (include eager-reader-types))
;; The types it uses of the files before it.
;; What it uses of the modules it is given: all of each, hidden.
(hide (include check-types) (include check-resolve) (include check-syntax) (include check-read)
      (include check-env) (include check-read-descs) (include check-subst) (include parser))

;; A module item as `x-module` has it.
(define k-item-of (->* (int names int k-ids kxs) k-item)
  (lambda (k ns v ts xs) (product (1 k) (2 (k-copy-names ns)) (3 v) (4 ts) (5 xs))))
;; An abstract type made: its variable, and its parameters.
(define-type k-abstract (productof (1 int) (2 k-binders)))
(define-type k-abstracts (listof k-abstract acyclic))
;; How many datatypes the group item `it` starts has, `(§datatype n rep)`; 0 if it starts none.
(define k-group-size (->* (mod-item) int)
  (lambda (it)
    (let ((ts (extract it 3)))
      (if (or (not (= (extract it 1) 0)) (null? ts)
              (not (string=? (k-list-head (car ts)) "§datatype")))
          0
          (tagcase (k-nth (k-items (car ts) "a datatype") 1)
            (atom (d a b x) (if (datum-int? d) d 0))
            (else y 0))))))
(define k-push-binders (->* (k-binders) unit)
  (lambda (bs)
    (if (null? bs)
        #u
        (let ((v (extract (car bs) 1)))
          (begin (k-push-desc (k-dvar-name v) (ds-var v (extract (car bs) 2)))
                 (k-push-binders (cdr bs)))))))
;; Put the binders of every `poly` at the top of `t` in scope for reading: a
;; definition's signature's, in what it is defined as, at a program's top
;; level (`check-program-defs.fx`) and in a module.
(define k-bind-signature (->* (int) unit)
  (lambda (t)
    (tagcase (k-get t)
      (ty-poly (bs body) (begin (k-push-binders bs) (k-bind-signature body)))
      (else y #u))))
;; The names a module's items give type abbreviations: each `define-type`
;; of a name, but of a `dlambda` or an effect.
(define k-module-type-names (->* (mod-items) k-names)
  (lambda (items)
    (if (null? items)
        nil
        (let* ((it (car items)) (ts (extract it 3)) (rest (k-module-type-names (cdr items))))
          (if (and (= (extract it 1) 1) (null? (cdr ts))
                   (not (string=? (k-list-head (car ts)) "dlambda")))
              (the k-names (cons (car (extract it 2)) rest))
              rest)))))
;; Whether the file read at `base` is built in (`fx26:…`): while one is
;; checked, the standard names only it may name are seen
;; (`k-built-in-only?`).
(define k-built-in-at? (->* (loaded-files int) bool)
  (lambda (fs base)
    (cond ((null? fs) #f)
          ((= (extract (car fs) 2) base)
           (let ((p (extract (car fs) 4)))
             (and (>= (string-length p) 5) (string=? (substring p 0 5) "fx26:"))))
          (else (k-built-in-at? (cdr fs) base)))))
(define k-in-loaded (->* (k-thunk-unit int int int) unit)
  (lambda (f base a b)
    (let* ((n (if (k-built-in-at? (get loaded) base) 1 0))
           (in (set k-in-built-in (+ (get k-in-built-in) n)))
           (r (let* ((k-at-now (k-now))
                     (k-caught (prompt k-tag (begin (f) (k-done (k-te 0 nil))) (lambda (r) r))))
                (k-now-back k-at-now k-caught)))
           (out (set k-in-built-in (- (get k-in-built-in) n))))
      (tagcase r
        (k-err (m ea eb ok rd)
          (if (and (>= ea base) (< ea (+ base load-base)))
              (k-fail-placed-found m ea ok rd)
              (k-fail-found m ea eb ok rd)))
        (else y #u)))))
;; Error `m` at `at`, in a file read, said in each file on the way out to
;; the program (`loaded-placed`), there.
(define k-fail-placed (->* (string int) void)
  (lambda (m at)
    (let ((p (loaded-placed (get loaded) m at)))
      (k-fail (extract p 1) (extract p 2) (extract p 2)))))
;; The same, of an error caught, found in `ok` of reading `or`.
(define k-fail-placed-found (->* (string int int int) void)
  (lambda (m at ok rd)
    (let ((p (loaded-placed (get loaded) m at)))
      (k-fail-found (extract p 1) (extract p 2) (extract p 2) ok rd))))
;; What a module's first item says of where it was read: from its file, at
;; a base (> 3); not, and why (-1); or not from a file (0 to 3).
(define k-items-kind (->* (mod-items) int)
  (lambda (items) (if (null? items) 0 (extract (car items) 1))))
;; Whether representation `s` is `(§identity-via-rep T)`, and `T`: a
;; generative type said `#:identity-via-rep` (`TODO.md` §324, the parser's
;; `via-rep-wrapped`).
(define k-via-rep? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (lst (xs d a b xpn)
        (and (not (null? xs)) (not (null? (cdr xs))) (null? (cdr (cdr xs)))
             (syn-symbol? (car xs)) (symbol=? (syn-head (car xs)) '§identity-via-rep)))
      (else y #f))))
(define k-via-rep-inner (->* (syn) syn)
  (lambda (s) (tagcase s (lst (xs d a b xpn) (car (cdr xs))) (else y s))))
;; Of representation `s`, `(§show "text" T)` (a generative type said `#:show
;; "text"`, `TODO.md` §359, the parser's `via-rep-wrapped`): the text, in a list,
;; else none; and `T`.
(define k-show-wrapped (->* (syn) (listof string acyclic))
  (lambda (s)
    (tagcase s
      (lst (xs d a b xpn)
        (if (and (= (k-length xs) 3) (syn-symbol? (car xs)) (symbol=? (syn-head (car xs)) '§show))
            (tagcase (car (cdr xs))
              (atom (t c e x) (typecase t (string u (list u)) (else nil)))
              (else y nil))
            nil))
      (else y nil))))
(define k-show-inner (->* (syn) syn)
  (lambda (s) (tagcase s (lst (xs d a b xpn) (car (cdr (cdr xs)))) (else y s))))
;; Whether `n` is a name `#:identity-via-rep` gives, `%keys-t`.
(define k-keys-name? (->* (symbol) bool)
  (lambda (n)
    (let ((s (§symbol->string n)))
      (and (> (string-length s) 6) (string=? (substring s 0 6) "%keys-")))))
;; The names a module's item defines as descriptions (`types`), or as values:
;; a generative type's name is one, its two conversions (the names after
;; it, `generative-conversions`) values; as the Rust checker's
;; `defined_twice` counts them.
(define k-item-names (->* (mod-item bool) k-names)
  (lambda (it types)
    (let ((k (extract it 1)))
      (case k ((0)
               (let ((ns (extract it 2)))
                 (if types (the k-names (list (car ns))) (the k-names (cdr ns)))))
              ((1) (if types (extract it 2) (the k-names nil)))
              (else (if types (the k-names nil) (extract it 2)))))))
;; The first name of `items`, in order, that one before it defines too, as a
;; description (`seen`) or as a value (`vseen`): a module defining a name
;; twice has no type (`moduleof` refuses it), and which definition a use got
;; would depend on the path that ran it. A value may have a type's name.
(define k-defined-twice (->* (mod-items k-names k-names) k-names)
  (lambda (items seen vseen)
    (letrec ((first (subr (maxeff (read @globals) spin (read @t)) (k-names k-names) k-names)
               (lambda (ns seen)
                 (cond ((null? ns) nil)
                       ((k-has-name? seen (car ns)) (the k-names (list (car ns))))
                       (else (first (cdr ns) seen))))))
      (if (null? items)
          nil
          (let* ((ts (k-item-names (car items) #t)) (vs (k-item-names (car items) #f))
                 (twice (first ts seen)) (vtwice (first vs vseen)))
            (cond ((not (null? twice)) twice)
                  ((not (null? vtwice)) vtwice)
                  (else (k-defined-twice (cdr items) (k-names-onto ts seen)
                                         (k-names-onto vs vseen)))))))))
;; How many of `xs` there are.
;; A `blobref-variant!`'s operands resolved, `xs`, from `args`: its label, a
;; quoted name, kept as a constant whose type holds the name and whose value
;; is -1 (`check-read-helpers.fx`'s `k-variant-label`).
(define k-label-const (->* (symbol exp-list kxs) kxs)
  (lambda (op args xs)
    (if (and (symbol=? op 'blobref-variant!) (= (k-length xs) 2))
        (tagcase (car (cdr args))
          (e-sym (v a b abk abkr) (list (car xs) (x-const (k-ty-new (ty-base v)) -1 a b abk abkr)))
          (else y xs))
        xs)))
(define k-syns-count (->* (k-syns) int)
  (lambda (xs) (if (null? xs) 0 (+ 1 (k-syns-count (cdr xs))))))
;; The newest `n` of scope `s` onto `onto`: a module's file's parameters,
;; bound by the `plambda` around it, which it sees.
(define k-scope-newest (->* (int k-scope k-scope) k-scope)
  (lambda (n s onto)
    (if (or (<= n 0) (null? s)) onto (cons (car s) (k-scope-newest (- n 1) (cdr s) onto)))))
;; Whether names `ns` are an included module's item's, `§include-k` or
;; `§hinclude-k` (`include-items`).
(define k-included-item? (->* (k-names) bool)
  (lambda (ns)
    (and (not (null? ns))
         (let ((n (§symbol->string (car ns))))
           (or (and (> (string-length n) 9) (string=? (substring n 0 9) "§include-"))
               (and (> (string-length n) 10) (string=? (substring n 0 10) "§hinclude-")))))))
;; In a module with `include`s (its first item `§include`; a file's, after
;; the item that says the file), a mark in the description scope,
;; `§include-scope`, so that a type name nothing else defines is the modules
;; included's (`k-type-unknown`, `TODO.md` §69); gone with the module's scope.
;; And what the `include`s give, as the expander found (`#:relied`, all of
;; them), in scope outside its own types (declared ahead, after) and inside
;; what is outside it (`k-include-frame!`, ended by `k-include-frame-end!`).
;; Whether it has `include`s.
(define k-include-mark (->* (mod-items) bool)
  (lambda (items)
    (if (and (not (null? items)) (symbol=? (car (extract (car items) 2)) '§include))
        (begin (k-push-desc '§include-scope (ds-var -1 0))
               (k-include-frame! (k-includes-record (extract (car items) 4)))
               #t)
        #f)))
;; What the modules included give, as the expander found, together, from
;; the `§include` item's expressions `xs` (the modules included, each with
;; its `include` form, `include-items`); none if one of them has no record
;; (`parse.rs`'s `includes_relied`).
(define k-includes-record (->* (exp-list) k-record)
  (lambda (xs)
    (tagcase (car xs)
      (e-module (items a b abk abkr) (k-records-joined items nil nil))
      (else y k-no-record))))
(define k-records-joined (->* (mod-items k-names k-names) k-record)
  (lambda (items vs ds)
    (if (null? items)
        (product (1 2) (2 vs) (3 ds))
        (let ((r (if (null? (extract (car items) 3))
                     k-no-record
                     (k-record-written (car (extract (car items) 3))))))
          (if (= (extract r 1) 2)
              (k-records-joined (cdr items) (append vs (extract r 2)) (append ds (extract r 3)))
              k-no-record)))))
;; The record written into `include` form `f`, `(include m #:relied S)`
;; (`written-relied` read it, so it is well formed).
(define k-record-written (->* (syn) k-record)
  (lambda (f)
    (let ((items (k-items f "an `include`")))
      (if (< (k-length items) 4)
          k-no-record
          ;; `#f`, the only atom `written-relied` takes there: not known.
          (let ((s (k-nth items 3)))
            (if (tagcase s (atom (d a b x) #t) (else y #f))
                (product (1 1) (2 nil) (3 nil))
                (let ((parts (k-items s "a record")))
                  (product (1 2) (2 (k-syn-names (k-nth parts 0)))
                           (3 (k-syn-names (k-nth parts 1)))))))))))
(define k-syn-names (->* (syn) k-names)
  (lambda (s)
    (tagcase s
      (lst (xs d a b x) (k-syms-of xs))
      (else y nil))))
(define k-syms-of (->* (k-syns) k-names)
  (lambda (xs) (if (null? xs) nil (cons (syn-head (car xs)) (k-syms-of (cdr xs))))))
;; Whether type `s` is `(modnames member …)`.
(define k-modnames? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (lst (xs d a b x)
        (and (not (null? xs)) (syn-symbol? (car xs)) (symbol=? (syn-head (car xs)) 'modnames)))
      (else y #f))))
;; `(modnames member …)`, `s`: its members read, then a slot for its type,
;; noted with them and where the value sealed is, `a`..`b`
;; (`k-note-sealed!`), as `Parser::parse_the_form` makes it.
(define k-sealed-slot (->* (syn int int) int)
  (lambda (s a b)
    (let ((ms (cdr (k-items s "`(modnames member …)`"))))
      (begin (k-members-read ms)
             (let ((slot (k-slot))) (begin (k-note-sealed! slot ms a b) slot))))))
(define k-modnames-usage string
  (string-append "a `modnames` member is `x`, `(val x)`, `(abs t)`, `(desc u)`, `(eff e)` "
                 "or `(modnames m member …)`"))
(define k-members-read (->* (k-syns) unit)
  (lambda (ms)
    (if (null? ms)
        #u
        (let ((m (car ms)))
          (begin
            (if (syn-symbol? m)
                #u
                (let ((parts (tagcase m (lst (xs d a b x) xs) (else y (the k-syns nil)))))
                  (if (or (< (k-length parts) 2) (not (syn-symbol? (car parts)))
                          (not (syn-symbol? (k-nth parts 1))))
                      (k-sfail k-modnames-usage m)
                      (let ((w (syn-name (car parts))))
                        (cond ((string=? w "modnames") (k-members-read (cdr (cdr parts))))
                              ((and (= (k-length parts) 2)
                                    (or (string=? w "val") (string=? w "abs") (string=? w "desc")
                                        (string=? w "eff")))
                               #u)
                              (else (k-sfail k-modnames-usage m)))))))
            (k-members-read (cdr ms)))))))
;; A parser's record as the checker keeps it.
(define k-record-of (->* (relied) k-record)
  (lambda (r)
    (tagcase r
      (rl-names (vs ds) (product (1 2) (2 vs) (3 ds)))
      (rl-unknown () (product (1 1) (2 nil) (3 nil)))
      (else y k-no-record))))
;; Module expression `x`, of type `t`, held to what the expander relied on
;; of it, if it wrote it (an included module, an `extend`'s first): as
;; `Checker::shape_kept`.
(define k-kept (->* (kx int) unit)
  (lambda (x t)
    (let ((h (k-held-at (k-start x) (k-end x) (k-kth x) (k-reading x))))
      (if (null? h)
          #u
          (k-shape-held (k-start x) (k-end x) (extract (car h) 4) t (extract (car h) 2) nil
                        (get (extract (car h) 3)))))))
;; `(with m …)`, `x`, at `a`..`b`, `m`'s type `mt`: held to what the expander
;; relied on of `m`, if it wrote it, the values its body uses `used` (as
;; `Checker::with_as`).
(define k-with-held (->* (kx symbol int k-names int int) unit)
  (lambda (x m mt used a b)
    (let ((h (k-opened-at a b (k-kth x) (k-reading x))))
      (if (null? h)
          #u
          (k-shape-held a b m mt (extract (car h) 2) used (get (extract (car h) 3)))))))
;; The module expression `x` held to `rec` where it is checked, with what
;; is read past `past`: an included module, an `extend`'s first (`shaped`).
(define k-hold-exp (->* (kx k-record (ref k-names @t)) unit)
  (lambda (x rec past)
    (if (= (extract rec 1) 0)
        #u
        (k-note-held! (product (1 (k-at-of x)) (2 rec) (3 past)
                               (4 (tagcase x (x-var (s a b abk abkr) s) (else y '||))))))))
;; Of an `extend`'s module, `items`, its first held to what the expander
;; relied on of it, written on the `with` of it, `xs` the items resolved.
(define k-extend-held (->* (mod-items k-items) unit)
  (lambda (items xs)
    (if (and (= (k-length-items items) 2) (symbol=? (car (extract (car items) 2)) '§extend-0))
        (tagcase (car (extract (car (cdr items)) 4))
          (e-with (m body a b abk abkr wrl)
            (k-hold-exp (car (extract (car xs) 5)) (k-record-of wrl) (k-frame-past -1)))
          (else y #u))
        #u)))
(define k-opened-binder? (->* (symbol) bool)
  (lambda (m)
    (let ((n (§symbol->string m)))
      (and (> (string-length n) 8) (string=? (substring n 0 8) "§opened:")))))
(define k-length-items (->* (mod-items) int)
  (lambda (xs) (if (null? xs) 0 (+ 1 (k-length-items (cdr xs))))))
;; A quote's constant `x`'s type: the standard `(listof datum acyclic)` if
;; `x` is a proper list, else the standard `datum`, whatever the program
;; binds those names to (`Checker::parse_datum_form`).
(define k-quote-type (->* (syn int int) int)
  (lambda (x a b)
    (let* ((datum (atom 'datum a b 0))
           (ty (tagcase x
                 (lst (items d c e xpn) (lst (list (atom 'listof a b 0) datum (atom 'acyclic a b 0))
                                             nil a b 0))
                 ;; `#utf8"…"`, a `utf8`; `#u8(…)` or `#u8"…"`, a `bytevector`.
                 (atom (d c e xpn) (cond ((utf8? d) (atom 'utf8 a b 0))
                                         ((bytevector? d) (atom 'bytevector a b 0))
                                         (else datum)))
                 (else y datum)))
           (saved (get k-dscope))
           (t (begin (set k-dscope (get k-std-dscope)) (k-parse-type ty))))
      (begin (set k-dscope saved) t))))
;; Reading expressions (`check-resolve.fx`'s walk) and modules' items, one
;; recursive group: a module is an expression, and its items hold them.
(define-rec
  (k-resolve-all (->* ((listof exp acyclic)) kxs)
    (lambda (es)
      (if (null? es)
          nil
          (let* ((x (k-resolve-exp (car es))) (rest (k-resolve-all (cdr es))))
            (cons x rest)))))
  ;; A definition's expressions `es`, of signature `t`: its `poly`s' binders
  ;; in scope in them, as at a program's top level (`k-rec-lambdas`).
  (k-resolve-signed (->* (int (listof exp acyclic)) kxs)
    (lambda (t es)
      (let* ((saved (get k-dscope)) (signed (k-bind-signature t)) (xs (k-resolve-all es)))
        (begin (set k-dscope saved) xs))))
  (k-resolve-exp (->* (exp) kx)
    (lambda (e)
      (tagcase e
        (e-var (s a b abk abkr) (x-var s a b abk abkr))
        (e-int (n a b abk abkr) (x-const k-int n a b abk abkr))
        (e-bool (v a b abk abkr) (x-const k-bool (if v 1 0) a b abk abkr))
        (e-str (v a b abk abkr) (x-const k-string 0 a b abk abkr))
        (e-char (v a b abk abkr) (x-const k-char 0 a b abk abkr))
        (e-float (v a b abk abkr) (x-const k-f64 0 a b abk abkr))
        (e-sym (v a b abk abkr) (x-const k-symbol 0 a b abk abkr))
        (e-quote (v a b abk abkr) (x-const (k-quote-type v a b) 0 a b abk abkr))
        (e-unit (a b abk abkr) (x-const k-unit 0 a b abk abkr))
        (e-lambda (ps body a b abk abkr)
          (let* ((params (k-resolve-params ps)) (x (k-resolve-exp body)))
            (x-lambda params x a b abk abkr)))
        (e-app (f args a b abk abkr)
          (let* ((fx (k-resolve-exp f)) (xs (k-resolve-all args))) (x-app fx xs a b abk abkr)))
        (e-plambda (binders body a b abk abkr)
          (let* ((saved (get k-dscope))
                 (lives (get k-lifetimes))
                 (bs (k-parse-binders-bounded binders))
                 ;; A procedure's regions and places outlive whatever its
                 ;; body binds.
                 (ordered (k-order-binders bs lives))
                 (x (k-resolve-exp body)))
            (begin (set k-dscope saved) (set k-lifetimes lives) (x-plambda bs x a b abk abkr))))
        (e-rlambda (r l a b abk abkr)
          (let* ((rx (k-resolve-exp r)) (lx (k-resolve-exp l))) (x-rlambda rx lx a b abk abkr)))
        (e-letregion (k name into body a b abk abkr)
          (let* ((saved (get k-dscope))
                 ;; `letrena` and `letreap` make a place (which is also a
                 ;; region), `letregion` a region only.
                 (kind (if (or (= k 0) (= k 3)) 0 3))
                 (place (if (= k 3) (k-resolve-place into a b) (r-heap)))
                 (v (k-new-dvar-of name kind))
                 (lives (get k-lifetimes))
                 ;; A `letfreeze`'s data leaves in the place it freezes into,
                 ;; so it may be allocated only in that place or one outliving
                 ;; it: those are all it won't outlive.
                 (ordered (begin
                            ;; Fresh, so it aliases nothing (Lucassen's `PRIVATE`).
                            (k-set-distinct v)
                            (k-set-outer v (if (= k 3) (k-place-lives place) lives))
                            (set k-lifetimes (cons v lives))))
                 (pushed (k-push-desc name (ds-var v kind)))
                 (x (k-resolve-exp body)))
            (begin (set k-dscope saved) (set k-lifetimes lives)
                   (x-letregion k v (k-freeze-into place) x a b abk abkr))))
        (e-proj (body ds a b abk abkr)
          (let* ((x (k-resolve-exp body)) (descs (k-resolve-descs ds)))
                (x-proj x descs a b abk abkr)))
        (e-if (p c d a b abk abkr)
          (let* ((px (k-resolve-exp p)) (cx (k-resolve-exp c)) (dx (k-resolve-exp d)))
            (x-if px cx dx a b abk abkr)))
        (e-letrec (bs body a b abk abkr)
          (let* ((rbs (k-resolve-letrec bs)) (x (k-resolve-exp body)))
                (x-letrec rbs x a b abk abkr)))
        (e-let (bs body a b abk abkr)
          (let* ((rbs (k-resolve-let bs)) (x (k-resolve-exp body))) (x-let rbs x a b abk abkr)))
        (e-begin (es a b abk abkr) (x-begin (k-resolve-all es) a b abk abkr))
        (e-prompt (t body h a b abk abkr)
          (let* ((tx (k-resolve-exp t)) (bx (k-resolve-exp body)) (hx (k-resolve-exp h)))
            (x-prompt tx bx hx a b abk abkr)))
        ;; `(the (modnames …) e)`: its type a slot, sealed where it is checked.
        (e-the (ty body a b abk abkr)
          (let* ((t (if (k-modnames? ty) (k-sealed-slot ty (exp-start body) (exp-end body))
                        (k-parse-type ty)))
                 (x (k-resolve-exp body)))
            (x-the t x a b abk abkr)))
        (e-convention (c body a b abk abkr)
          (let* ((cv (k-parse-conv c)) (x (k-resolve-exp body))) (x-convention cv x a b abk abkr)))
        ;; `_`, the parsers' own: the type its call tells it (`k-inst-told`), -1 here.
        (e-materialize (k ty a b abk abkr)
          (let ((told? (and (syn-symbol? ty) (symbol=? (syn-head ty) '_))))
            (x-materialize k (if told? -1 (k-parse-type ty)) a b abk abkr)))
        (e-bloblet (op i args got a b abk abkr)
          (x-bloblet op i (k-label-const op args (k-resolve-all args)) a b abk abkr))
        (e-product (fs a b abk abkr) (x-product (k-resolve-fields fs nil a b) a b abk abkr))
        (e-extract (body l got a b abk abkr) (x-extract (k-resolve-exp body) l a b abk abkr))
        (e-sum (l body a b abk abkr) (x-sum l (k-resolve-exp body) a b abk abkr))
        (e-tagcase (s arms els got a b abk abkr)
          ;; The `else` arm, if any, is resolved as a `let` binding is.
          (let* ((sx (k-resolve-exp s))
                 (rarms (k-resolve-arms arms nil))
                 (rels (k-resolve-let els)))
            (x-tagcase sx rarms rels a b abk abkr)))
        (e-module (items a b abk abkr) (k-resolve-module-items items a b abk abkr))
        ;; `(with §include …)`, made after a module's items are read: no mark
        ;; of its own; held to what its module's `include`s were relied on
        ;; for (`with_includes`).
        (e-with (m body a b abk abkr wrl)
          (if (symbol=? m '§include)
              (let ((x (k-resolve-exp body)) (ir (k-include-record)))
                (begin
                  (if (= (extract (extract ir 2) 1) 2)
                      (k-note-opened! (product (1 (product (1 a) (2 b) (3 abk) (4 abkr)))
                                               (2 (extract ir 2)) (3 (k-frame-past -1)) (4 m)))
                      #u)
                  (x-with m x a b abk abkr)))
              (k-resolve-with m body a b abk abkr (k-record-of wrl)))))))
  ;; `(with m …)`: its body read with `m`'s type names shadowing
  ;; (`k-with-mark`), by its record (`rec`), where the expander wrote it,
  ;; and held to it where it is checked, with what is read past it; an
  ;; `extend`'s, its first module's (`k-extend-held`). An expression's,
  ;; `§opened:start.end`, what `#%opened` names in it (`k-opened-stack`).
  (k-resolve-with (->* (symbol exp int int int int k-record) kx)
    (lambda (m body a b abk abkr rec)
      (let* ((saved (get k-dscope)) (f (k-with-mark m rec)) (past (k-frame-past f))
             (opened (get k-opened-stack))
             (x (begin (if (k-opened-binder? m) (set k-opened-stack (cons m opened)) #u)
                       (k-resolve-exp body))))
        (begin (set k-dscope saved) (k-with-unmark m f) (set k-opened-stack opened)
               (if (or (= (extract rec 1) 0) (symbol=? m '§extend-0))
                   #u
                   (k-note-opened! (product (1 (product (1 a) (2 b) (3 abk) (4 abkr))) (2 rec)
                                            (3 past) (4 m))))
               (x-with m x a b abk abkr)))))
  (k-resolve-letrec (->* (exp-letrec-bs) k-letrec-bs)
    (lambda (bs)
      (if (null? bs)
          nil
          (let* ((star (set k-arrow-star (k-written-arrow-star? (extract (car bs) 2))))
                 (t (k-parse-type (extract (car bs) 2)))
                 (x (k-resolve-exp (extract (car bs) 3)))
                 (rest (k-resolve-letrec (cdr bs))))
            (cons (product (1 (extract (car bs) 1)) (2 t) (3 x)) rest)))))
  (k-resolve-let (->* (exp-let-bs) k-let-bs)
    (lambda (bs)
      (if (null? bs)
          nil
          (let* ((x (k-resolve-exp (extract (car bs) 2))) (rest (k-resolve-let (cdr bs))))
            (cons (product (1 (extract (car bs) 1)) (2 x)) rest)))))
  (k-resolve-fields (->* (exp-let-bs k-names int int) k-let-bs)
    (lambda (fs seen a b)
      (if (null? fs)
          nil
          (let ((l (extract (car fs) 1)))
            (if (k-has-name? seen l)
                (k-fail (string-append (k-quote (§symbol->string l)) " appears twice") a b)
                (let* ((x (k-resolve-exp (extract (car fs) 2)))
                       (rest (k-resolve-fields (cdr fs) (cons l seen) a b)))
                  (cons (product (1 l) (2 x)) rest)))))))
  (k-resolve-arms (->* (exp-arms k-names) k-arms)
    (lambda (arms seen)
      (if (null? arms)
          nil
          (let* ((arm (car arms)) (tag (extract arm 1)))
            (if (k-has-name? seen tag)
                (k-fail (string-append (k-quote (§symbol->string tag)) " has two arms")
                        (exp-start (extract arm 4)) (exp-end (extract arm 4)))
                (let* ((x (k-resolve-exp (extract arm 4)))
                       (rest (k-resolve-arms (cdr arms) (cons tag seen)))
                       (names (k-copy-names (extract arm 3))))
                  (cons (product (1 tag) (2 (extract arm 2)) (3 names) (4 x)) rest)))))))
  (k-resolve-rec-items (->* (syns-a exp-list) k-rec-read)
    (lambda (ts xs)
      (if (null? ts)
          (product (1 (the k-ids nil)) (2 (the kxs nil)))
          (let* ((star (set k-arrow-star (k-written-arrow-star? (car ts))))
                 (t (k-parse-type (car ts)))
                 (x (car (k-resolve-signed t (the exp-list (cons (car xs) nil)))))
                 (rest (k-resolve-rec-items (cdr ts) (cdr xs))))
            (product (1 (the k-ids (cons t (extract rest 1))))
                     (2 (the kxs (cons x (extract rest 2)))))))))
  ;; A module's `define-generative`: an abstract type, a type variable in scope
  ;; from here, its representation read in that scope; or, with parameters
  ;; (its head after its representation in `ts`), a type constructor: its
  ;; parameters read, then it, a variable of an arrow kind, and its
  ;; representation a `dlambda` of them (`check-kinds.fx`).
  ;; Said `#:identity-via-rep` (the parser's `via-rep-wrapped`): read without
  ;; it, its variable noted as comparing as its representation (`k-keyed`),
  ;; checked when its module's type is made (`k-with-keys`).
  ;; Said `#:show "text"` (`TODO.md` §359): its variable shows it, of no
  ;; parameters only, as the Rust parser's.
  (k-resolve-abstract (->* (k-names syns-a exp-list) k-item)
    (lambda (ns ts xs)
      (let ((show (k-show-wrapped (car ts))))
        (cond ((null? show) (k-resolve-abstract-via ns ts xs))
              ((not (null? (cdr ts))) (k-sfail k-show-type-only (car ts)))
              (else (let* ((ts (cons (k-show-inner (car ts)) (cdr ts)))
                           (it (k-resolve-abstract-via ns ts xs)))
                      (begin (k-set-show (extract it 3) (car show)) it)))))))
  (k-resolve-abstract-via (->* (k-names syns-a exp-list) k-item)
    (lambda (ns ts xs)
      (if (k-via-rep? (car ts))
          (let ((it (k-resolve-abstract1 ns (cons (k-via-rep-inner (car ts)) (cdr ts)) xs)))
            (begin (set k-keyed (cons (cons (extract it 3) (car (extract it 4))) (get k-keyed)))
                   it))
          (k-resolve-abstract1 ns ts xs))))
  (k-resolve-abstract1 (->* (k-names syns-a exp-list) k-item)
    (lambda (ns ts xs) (k-resolve-made ns (car ts) xs (k-abstract-made ns ts))))
  ;; The abstract type of names `ns`, put in scope: its variable, and its parameters.
  (k-abstract-made (->* (k-names syns-a) k-abstract)
    (lambda (ns ts)
      (if (null? (cdr ts))
          (let* ((v (k-new-dvar-of (car ns) 2)) (pushed (k-push-desc (car ns) (ds-var v 2))))
            (product (1 v) (2 (the k-binders nil))))
          (let* ((ps (cdr (k-items (car (cdr ts)) "a module's definition")))
                 (saved (get k-dscope))
                 (bs (k-binders-each ps))
                 (restored (set k-dscope saved))
                 (kind (k-arrow (k-binder-kinds bs) 2))
                 (v (k-new-dvar-of (car ns) kind))
                 (noted (set k-abstract-funs (cons v (get k-abstract-funs))))
                 (pushed (k-push-desc (car ns) (ds-var v kind))))
            (product (1 v) (2 bs))))))
  ;; Its item, its representation, `rep0`, read with its parameters in scope.
  (k-resolve-made (->* (k-names syn exp-list k-abstract) k-item)
    (lambda (ns rep0 xs made)
      (let* ((v (extract made 1)) (bs (extract made 2))
             (inner (get k-dscope))
             (bound (k-push-binders bs))
             (rep (k-parse-type rep0))
             (back (set k-dscope inner))
             (whole (if (null? bs) rep (k-ty-new (ty-lam bs (dt rep))))))
        (k-item-of 0 ns v (the k-ids (cons whole nil)) (k-resolve-all xs)))))
  ;; The first `n` of `items`, a group of datatypes, each an abstract type, its representation in
  ;; `(§datatype n rep)`: all in scope before any representation is read.
  (k-group-made (->* (mod-items int) k-abstracts)
    (lambda (items n)
      (if (= n 0)
          nil
          (let ((made (k-abstract-made (extract (car items) 2) (extract (car items) 3))))
            (begin (set k-abs-datatypes (cons (extract made 1) (get k-abs-datatypes)))
                   (cons made (k-group-made (cdr items) (- n 1))))))))
  ;; Those of `items` made `mades`, read; and the rest of `items`.
  (k-resolve-group (->* (mod-items k-abstracts) k-items)
    (lambda (items mades)
      (if (null? mades)
          (k-resolve-items items)
          (let* ((it (car items)) (parts (k-items (car (extract it 3)) "a datatype"))
                 (x (k-resolve-made (extract it 2) (k-nth parts 2) (extract it 4) (car mades)))
                 (rest (k-resolve-group (cdr items) (cdr mades))))
            (cons x rest)))))
  ;; One item: an abstract type a type variable in scope from here (with
  ;; its representation read in that scope), and a transparent one an alias.
  (k-resolve-item (->* (mod-item) k-item)
    (lambda (it)
      (let ((k (extract it 1)) (ns (extract it 2)) (ts (extract it 3)) (xs (extract it 4)))
        (cond ((or (< k 0) (> k 3)) (k-item-of k ns -1 nil nil))
              ((= k 0) (k-resolve-abstract ns ts xs))
              ;; `%keys-t`, what `#:identity-via-rep` gives, defined only by it
              ;; (as the Rust parser's `parse_module_items`).
              ((and (= k 1) (k-keys-name? (car ns)))
               (k-sfail "a name `#:identity-via-rep` gives, `%keys-…`, is defined only by it"
                        (car ts)))
              ;; `(define-effect e E)`: its types the effect and a mark.
              ((and (= k 1) (not (null? (cdr ts))))
               (let ((e (k-parse-effect (car ts))))
                 (begin (k-push-desc (car ns) (ds-eff e))
                        (k-item-of k ns -1 (the k-ids (cons (k-effect-desc e) nil)) nil))))
              ((and (= k 1) (string=? (k-list-head (car ts)) "dlambda"))
               (let ((f (k-parse-fun (car ts) -1)))
                 (begin (k-push-desc (car ns) (ds-fun f))
                        (k-item-of k ns -1 (the k-ids (cons f nil)) nil))))
              ;; As a program's: declared ahead, or a knot of its own.
              ((= k 1)
               (let ((t (k-define-type (car ns) (car ts) (syn-start (car ts)) (syn-end (car ts)))))
                 (k-item-of k ns -1 (the k-ids (cons t nil)) nil)))
              ;; A `define*`'s types its type and a mark: its variable -2.
              ((and (= k 2) (not (null? ts)) (not (null? (cdr ts))))
               (let* ((both (if (k-written-arrow-star? (car ts))
                                (k-sfail (string-append "`define*` and `->*` each find what a "
                                                        "procedure does: write one")
                                         (car ts))
                                #u))
                      (t (k-parse-types (the syns-a (cons (car ts) nil))))
                      (x (k-resolve-signed (car t) xs)))
                 (k-item-of k ns -2 t x)))
;; An included module's: its types its `include` form, held to
              ;; what the expander relied on of it (`include-items`).
              ((and (= k 2) (k-included-item? ns))
               (let ((x (k-resolve-all xs)))
                 (begin
                   (if (null? ts)
                       #u
                       (k-hold-exp (car x) (k-record-written (car ts))
                                   (k-frame-past (extract (k-include-record) 1))))
                   (k-item-of k ns -1 nil x))))
              ((= k 2)
               (let* ((star (if (null? ts) #u (set k-arrow-star (k-written-arrow-star? (car ts)))))
                      (t (if (null? ts) (the k-ids nil) (k-parse-types ts)))
                      (x (if (null? t) (k-resolve-all xs) (k-resolve-signed (car t) xs))))
                 (k-item-of k ns -1 t x)))
              (else
               (let ((r (k-resolve-rec-items ts xs)))
                 (k-item-of k ns -1 (extract r 1) (extract r 2))))))))
  (k-resolve-items (->* (mod-items) k-items)
    (lambda (items)
      (cond ((null? items) nil)
            ((> (k-group-size (car items)) 0)
             (k-resolve-group items (k-group-made items (k-group-size (car items)))))
            (else (let* ((x (k-resolve-item (car items))) (rest (k-resolve-items (cdr items))))
                    (cons x rest))))))
  ;; A module's items, its type abbreviations declared ahead, as a program's
  ;; are (`k-ahead`): each defined once, by name, in scope before any is
  ;; read, so that they may name each other, and themselves, in any order;
  ;; each checked grounded once all are.
  (k-resolve-items-ahead (->* (mod-items) k-items)
    (lambda (items)
      (let* ((outer-names (get k-ahead-names)) (outer-filled (get k-ahead-filled))
             (names (k-module-type-names items))
             (cleared (begin (set k-ahead-names nil) (set k-ahead-filled nil)))
             (declared (k-ahead-declare names names))
             (got (the (ref k-items @t) (new nil)))
             ;; What is wrong in the items, kept until the state outside is back.
             (r (let* ((k-at-now (k-now))
                       (k-caught (prompt k-tag
                                   (begin (set got (k-resolve-items items)) (k-done (k-te 0 nil)))
                                   (lambda (r) r))))
                  (k-now-back k-at-now k-caught)))
             (filled (get k-ahead-filled)))
        (begin (set k-ahead-names outer-names)
               (set k-ahead-filled outer-filled)
               (tagcase r
                 (k-err (m a b ok rd) (k-fail-found m a b ok rd))
                 (else y (begin (k-ground-filled (k-filled-reversed filled nil))
                                (k-note-closed-filled filled))))
               (get got)))))
  ;; `(module item …)`: each item read in the scope of the descriptions
  ;; before it; read from a file, of the standard ones only, and its
  ;; parameters (`(module-parameters …)`), the `plambda` around it binds.
  (k-resolve-module-items (->* (mod-items int int int int) kx)
    (lambda (items a b abk abkr)
      (let ((k (k-items-kind items)) (saved (get k-dscope)))
        (cond
          ;; Said in each file on the way out, if loaded in a file read.
          ((< k 0)
           (if (>= a load-base)
               (k-fail-placed (§symbol->string (car (extract (car items) 2))) a)
               (k-fail (§symbol->string (car (extract (car items) 2))) a b)))
          ;; From a file, said at its start, as the file is the module.
          ((not (null? (k-defined-twice items nil nil)))
           (let ((m (string-append (k-quote (§symbol->string (car (k-defined-twice items nil nil))))
                                   " is defined twice in this module")))
             (if (> k 3) (k-fail-placed m k) (k-fail m a b))))
          ((> k 3)
           (let ((got (the (ref k-items @t) (new nil)))
                 (ps (k-syns-count (extract (car items) 3))))
             (begin (set k-dscope (k-scope-newest ps saved (get k-std-dscope)))
                    (k-in-loaded (lambda ()
                                   (let ((inc (k-include-mark (cdr items))))
                                     (begin (set got (k-resolve-items-ahead items))
                                            (if inc (k-include-frame-end!) #u))))
                                 k a b)
                    (set k-dscope saved)
                    (x-module (get got) a b abk abkr))))
          (else
           (let* ((inc (k-include-mark items)) (xs (k-resolve-items-ahead items)))
             (begin (if inc (k-include-frame-end!) #u)
                    (k-extend-held items xs)
                    (set k-dscope saved) (x-module xs a b abk abkr))))))))))))
