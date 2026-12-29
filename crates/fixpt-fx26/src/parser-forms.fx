;;; The forms of processes and `par` (`docs/fx26.md`, "Processes"), as the Rust parser's
;;; `parse_process_form` expands them, into syntax the parser then parses (`parser-exps.fx`): each a
;;; call of a procedure of the scheduler's, `fx26:processes.fx`, through `lib`, the hidden global of
;;; its load.
;;; - `(spawn (box M r) body …)`: `((with lib spawn-process) (plambda ((r
;;;   place)) (lambda ((box (inbox M r)) (r (place r))) body … #u)))`;
;;; - `(send a v)`, `(receive box)`, `(self box)`, `(icell-get c)`,
;;;   `(icell-put! c v)`: `((with lib name) …)`;
;;; - `(par ((x1 e1) … (xn en)) body …)`: `par2` of the first branch and
;;;   the `par` of the rest, as thunks, the parts bound by `let`;
;;; - `(pselect (W x body …) …)`: `sync` of its arms' events, and the arm
;;;   of the one ready (`select-form`).
(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define parser-module ((proj (load-module "fx26:parser.fx") rs re rm rc rp)))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type syn))
(import parser-module syn-symbol? syn-symbol syn-name syn-head syn-start syn-end len nth drop
        rl-none rl-unknown rl-names e-var e-with e-app e-let e-tagcase e-begin e-sum e-if
        e-letrec e-the e-product e-bloblet e-lambda e-module t-define t-define-rec t-define-type
        t-define-effect t-define-convention t-define-generative t-define-datatypes
        (type syns-a exp names relied exp-list let-list arm-list top top-list letrec-list)
        (effect parses))

;; How a form here fails: the caller's `pfail-at`, as this file's instance
;; of `parser.fx` is not the caller's, and its prompt tag no prompt's.
(define-type fails (subr parses (string int int) void))
;; Names `ns` bound or defined at `a`…`b`, each one that may be: no `#%` name (`#%fx`,
;; `#%toplevel`, their qualified names: the language's; as `parse.rs`'s `bindable`; §218).
(define bindable! (->* (fails names int int) unit)
  (lambda (fail ns a b)
    (cond ((null? ns) #u)
          ((let ((n (§symbol->string (car ns))))
             (and (>= (string-length n) 2) (string=? (substring n 0 2) "#%")))
           (fail (string-append "`" (§symbol->string (car ns))
                                "` may not be bound or defined: a `#%` name is the language's")
                 a b))
          (else (bindable! fail (cdr ns) a b)))))
;; The names a `let`'s, `letrec`'s, `tagcase`'s, module's and `lambda`'s lists bind.
(define let-names (->* (let-list) names)
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 1) (let-names (cdr xs))))))
(define rec-names (->* (letrec-list) names)
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 1) (rec-names (cdr xs))))))
(define arm-names (->* (arm-list) names)
  (lambda (xs) (if (null? xs) nil (append (extract (car xs) 3) (arm-names (cdr xs))))))
(define item-names
  (->* ((listof (productof (1 int) (2 names) (3 syns-a) (4 exp-list)) acyclic)) names)
  (lambda (xs) (if (null? xs) nil (append (extract (car xs) 2) (item-names (cdr xs))))))
(define param-names (->* ((listof (productof (1 symbol) (2 syns-a)) acyclic)) names)
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 1) (param-names (cdr xs))))))
;; `x`, parsed from `a`…`b`, each name it binds one that may be (`bindable!`).
(define exp-bindable! (->* (fails exp int int) exp)
  (lambda (fail x a b)
    (begin
      (bindable! fail
                 (tagcase x
                   (e-lambda (ps body la lb k kr) (param-names ps))
                   (e-let (bs body la lb k kr) (let-names bs))
                   (e-letrec (bs body la lb k kr) (rec-names bs))
                   (e-tagcase (s arms els g la lb k kr) (append (arm-names arms) (let-names els)))
                   (e-module (is la lb k kr) (item-names is))
                   (else y nil))
                 a b)
      x)))
;; A definition's name `s`, or its head's (`(define-type (t …) …)`).
(define head-name (->* (syn) names)
  (lambda (s)
    (tagcase s
      (atom (d da db x) (if (symbol? d) (the names (list d)) nil))
      (lst (xs d la lb x) (if (null? xs) nil (head-name (car xs))))
      (else y nil))))
(define datatype-names (->* (syns-a) names)
  (lambda (ms) (if (null? ms) nil (append (head-name (car ms)) (datatype-names (cdr ms))))))
;; `ts`, the top-level forms parsed from `s`, each name they define one that may be.
(define tops-bindable! (->* (fails syn top-list) top-list)
  (lambda (fail s ts)
    (if (null? ts) ts
        (begin
          (bindable! fail (tagcase (car ts)
                       (t-define (n ty x la lb) (the names (list n)))
                       (t-define-rec (bs la lb) (rec-names bs))
                       (t-define-type (n ty la lb) (head-name n))
                       (t-define-effect (n e la lb) (head-name n))
                       (t-define-convention (n f la lb) (head-name n))
                       (t-define-generative (h r cs la lb) (head-name h))
                       (t-define-datatypes (ms la lb) (datatype-names ms)) (else y nil))
                     (syn-start s) (syn-end s))
          (tops-bindable! fail s (cdr ts)) ts))))
;; `(placing-in p e)` (`docs/fx26.md`, "Sums and products in a place"), its parts parsed, at
;; `a`…`b`, as `parse.rs`'s `parse_placing_in_form`: `(let ((§placing-in p)) e')`, `e'` being `e`
;; with each sum, product or `cons` it builds made in the place (`placed`; a pair only where its
;; type is the place's, `k-placed-pair`): each that is its value, through `if`, `let`, `letrec`,
;; `begin`, `tagcase` and `the`; and each that is a field of one so made, unless the field's type is
;; the heap's (`placed-field`). A value it does not build is refused, there, through `fail`.
(define placing-none string
  (string-append "`placing-in` makes in its place the sums, products and pairs it builds, and this "
                 "value is not built here: build it here, or pass the place to what builds it"))
(define placing-in-exp (->* (fails exp exp int int) exp)
  (lambda (fail p e a b)
    (letrec ((one (subr (maxeff (read @globals) spin parses) (exp bool) exp)
               (lambda (x tail)
                 (let ((kept (lambda ((c int) (d int)) (if tail (fail placing-none c d) x))))
                   (tagcase x
                     (e-sum (t v c d k kr) (made (e-sum t (one v #f) c d k kr) tail c d))
                     (e-product (fs c d k kr) (made (e-product (fields fs) c d k kr) tail c d))
                     (e-if (s y n c d k kr) (e-if s (one y tail) (one n tail) c d k kr))
                     (e-let (bs body c d k kr) (e-let bs (one body tail) c d k kr))
                     (e-letrec (bs body c d k kr) (e-letrec bs (one body tail) c d k kr))
                     (e-begin (xs c d k kr) (e-begin (last xs tail) c d k kr))
                     (e-tagcase (s arms els ds c d k kr)
                       (e-tagcase s (arms-in arms tail) (fields-in els tail) ds c d k kr))
                     (e-the (ty body c d k kr) (e-the ty (one body tail) c d k kr))
                     ;; Made in a place already, by a `placing-in` inside.
                     (e-bloblet (op i xs ds c d k kr)
                       (if (or (symbol=? op 'placed) (symbol=? op 'placed-field)) x (kept c d)))
                     (e-var (n c d k kr) (kept c d)) (e-int (n c d k kr) (kept c d))
                     (e-bool (n c d k kr) (kept c d)) (e-str (n c d k kr) (kept c d))
                     (e-char (n c d k kr) (kept c d)) (e-float (n c d k kr) (kept c d))
                     (e-sym (n c d k kr) (kept c d)) (e-quote (n c d k kr) (kept c d))
                     (e-unit (c d k kr) (kept c d)) (e-lambda (ps body c d k kr) (kept c d))
                     ;; A pair, its head and tail fields of it (`k-placed-pair`).
                     (e-app (f xs c d k kr)
                       (if (cons-call? f xs)
                           (made (e-app f (list (one (car xs) #f) (one (car (cdr xs)) #f)) c d k kr)
                                 tail c d)
                           (kept c d)))
                     (e-plambda (bs body c d k kr) (kept c d))
                     (e-proj (body ds c d k kr) (kept c d))
                     (e-prompt (t body h c d k kr) (kept c d))
                     (e-letregion (m r into body c d k kr) (kept c d))
                     (e-rlambda (r l c d k kr) (kept c d)) (e-materialize (n t c d k kr) (kept c d))
                     (e-convention (cv body c d k kr) (kept c d))
                     (e-extract (body l ds c d k kr) (kept c d))
                     (e-module (items c d k kr) (kept c d))
                     (e-with (m body c d k kr rl) (kept c d))))))
             (cons-call? (subr pure (exp exp-list) bool)
               (lambda (f xs)
                 (and (tagcase f (e-var (n c d k kr) (symbol=? n 'cons)) (else y #f))
                      (not (null? xs)) (not (null? (cdr xs))) (null? (cdr (cdr xs))))))
             (made (subr pure (exp bool int int) exp)
               (lambda (x tail c d)
                 (e-bloblet (if tail 'placed 'placed-field) -1
                            (list (e-var '§placing-in c d 0 0) x) nil c d 0 0)))
             (fields (subr (maxeff (read @globals) spin parses) (let-list) let-list)
               (lambda (fs) (fields-in fs #f)))
             (fields-in (subr (maxeff (read @globals) spin parses) (let-list bool) let-list)
               (lambda (fs tail)
                 (if (null? fs)
                     fs
                     (cons (product (1 (extract (car fs) 1)) (2 (one (extract (car fs) 2) tail)))
                           (fields-in (cdr fs) tail)))))
             (arms-in (subr (maxeff (read @globals) spin parses) (arm-list bool) arm-list)
               (lambda (arms tail)
                 (if (null? arms)
                     arms
                     (let ((m (car arms)))
                       (cons (product (1 (extract m 1)) (2 (extract m 2)) (3 (extract m 3))
                                      (4 (one (extract m 4) tail)))
                             (arms-in (cdr arms) tail))))))
             (last (subr (maxeff (read @globals) spin parses) (exp-list bool) exp-list)
               (lambda (xs tail)
                 (cond ((null? xs) xs)
                       ((null? (cdr xs)) (list (one (car xs) tail)))
                       (else (cons (car xs) (last (cdr xs) tail)))))))
      (e-let (list (product (1 '§placing-in) (2 p))) (one e #t) a b 0 0))))
;; Whether any of `xs` has a load in a type, as `type-loaded` finds them.
(define type-loads? (->* (syns-a) bool)
  (lambda (xs)
    (and (not (null? xs))
         (or (tagcase (car xs)
               (lst (items d a b xpn)
                 (let ((h (if (and (not (null? items)) (syn-symbol? (car items)))
                              (syn-symbol (car items))
                              '|()|)))
                   (cond ((or (symbol=? h 'quote) (symbol=? h 'quasiquote)) #f)
                         ((or (symbol=? h 'load-moduleof) (symbol=? h 'load-input-moduleof)) #t)
                         (else (type-loads? items)))))
               (else y #f))
             (type-loads? (cdr xs))))))
;; `(place-of @c)`, of `items` at `a`..`b` (`docs/fx26.md`, "A region constant's place"), as
;; `parse.rs`'s `parse_place_of`: `((proj §place-of @c))`, refused through `fail` but of a
;; region constant.
(define place-of-form (->* (fails syns-a int int) syn)
  (lambda (fail items a b)
    (begin
      (arity fail items 2 "`(place-of @name)`" a b)
      (let ((r (nth items 1)))
        (if (at-name? r)
            (let ((proj (list (mk-symbol "proj" a b) (mk-symbol "§place-of" a b) r)))
              (mk-list (list (mk-list proj a b)) a b))
            (fail-at-syn fail (string-append "`place-of` takes a region constant, `@name`; a place "
                                             "variable is its place's value already")
                         r))))))
;; A `placing-in`'s place `p`: `(place-of @c)` if it is a constant `@c`, short for it.
(define placing-place (->* (syn) syn)
  (lambda (p)
    (let ((a (syn-start p)) (b (syn-end p)))
      (if (at-name? p) (mk-list (list (mk-symbol "place-of" a b) p) a b) p))))
;; Whether `s` is a name `@…`, a region constant's.
(define at-name? (->* (syn) bool)
  (lambda (s)
    (and (syn-symbol? s)
         (let ((n (syn-name s))) (and (> (string-length n) 0) (char=? (string-ref n 0) #\@))))))
;; A `define-generative`'s conversions' names, from its parts after its type, `rest`, `#:seal mk
;; #:unseal get` (`docs/research/generative-types.md` §7), which it must name. What is wrong said
;; through `fail`, at `s`, the form, or at the part; as the Rust checker's `generative_parts`, its
;; messages too.
(define generative-conversions (->* (fails syns-a symbol syn) names)
  (lambda (fail rest n s)
    (let ((given (gen-named fail rest '§none '§none #f #f s)) (t (§symbol->string n)))
      (if (null? given)
          (begin (fail-at-syn fail (string-append "a generative type names its conversions, "
                                                  "`#:seal` and `#:unseal`: as they were, "
                                                  "`(define-generative " t " … #:seal up-" t
                                                  " #:unseal down-" t ")`")
                              s)
                 given)
          given))))
(define gen-usage
  (string-append "`(define-generative name type #:seal name #:unseal name)`, or "
                 "`(define-generative (name (param kind) …) type …)`, "
                 "`#:identity-via-rep` or `#:show \"text\"` after"))
(define gen-both? (->* (symbol symbol) bool)
  (lambda (seal unseal) (not (or (symbol=? seal '§none) (symbol=? unseal '§none)))))
(define keyword-named? (->* (syn symbol) bool)
  (lambda (s k)
    (tagcase s (atom (d a b x) (and (keyword? d) (symbol=? (keyword->symbol d) k))) (else y #f))))
;; The names `rest`'s pairs give, `seal` and `unseal` so far (`§none` if not): both, or none;
;; after them `#:identity-via-rep` once, if at all (`via`), and `#:show "text"` (`shown`).
(define gen-named (->* (fails syns-a symbol symbol bool bool syn) names)
  (lambda (fail rest seal unseal via shown s)
    (cond ((null? rest)
           (cond ((and (symbol=? seal '§none) (symbol=? unseal '§none)) (the names nil))
                 ((or (symbol=? seal '§none) (symbol=? unseal '§none))
                  (fail-at-syn fail (string-append "a generative type's conversions are named "
                                                   "both, `#:seal` and `#:unseal`: one alone, "
                                                   "not yet")
                               s))
                 (else (the names (list seal unseal)))))
          ((and (keyword-named? (car rest) 'identity-via-rep) (not via) (gen-both? seal unseal))
           (gen-named fail (cdr rest) seal unseal #t shown s))
          ((and (keyword-named? (car rest) 'show) (not shown) (not (null? (cdr rest)))
                (syn-string? (car (cdr rest))) (gen-both? seal unseal))
           (gen-named fail (cdr (cdr rest)) seal unseal via #t s))
          ((or (null? (cdr rest)) (not (syn-symbol? (car (cdr rest)))))
           (fail-at-syn fail gen-usage (car rest)))
          ((and (keyword-named? (car rest) 'seal) (symbol=? seal '§none))
           (gen-named fail (cdr (cdr rest)) (syn-symbol (car (cdr rest))) unseal via shown s))
          ((and (keyword-named? (car rest) 'unseal) (symbol=? unseal '§none))
           (gen-named fail (cdr (cdr rest)) seal (syn-symbol (car (cdr rest))) via shown s))
          (else (fail-at-syn fail gen-usage (car rest))))))
;; A generative type's representation `rep`, `(§identity-via-rep rep)` if its parts after
;; it, `rest`, say `#:identity-via-rep` (`TODO.md` §324), that in `(§show "text" …)` if
;; they say `#:show "text"` (§359): so the checker, which reads the representation, finds
;; them said (`k-via-rep?`, `k-show-wrapped`), as the Rust parser's `generative_parts_via`.
(define via-rep-wrapped (->* (syns-a syn) syn)
  (lambda (rest rep)
    (let* ((a (syn-start rep)) (b (syn-end rep)) (t (gen-show-text rest))
           (r (if (gen-via-rep? rest)
                  (mk-list (list (mk-symbol "§identity-via-rep" a b) rep) a b)
                  rep)))
      (if (null? t) r (mk-list (list (mk-symbol "§show" a b) (car t) r) a b)))))
(define gen-show-text (->* (syns-a) syns-a)
  (lambda (rest)
    (cond ((or (null? rest) (null? (cdr rest))) nil)
          ((keyword-named? (car rest) 'show) (the syns-a (list (car (cdr rest)))))
          (else (gen-show-text (cdr rest))))))
(define gen-via-rep? (->* (syns-a) bool)
  (lambda (rest)
    (and (not (null? rest))
         (or (keyword-named? (car rest) 'identity-via-rep) (gen-via-rep? (cdr rest))))))
;; `items` as long as `n`, or at least `n`; else `shape` said, through `fail`.
(define arity (->* (fails syns-a int string int int) unit)
  (lambda (fail items n shape a b) (if (= (len items) n) #u (fail shape a b))))
(define at-least (->* (fails syns-a int string int int) unit)
  (lambda (fail items n shape a b) (if (< (len items) n) (fail shape a b) #u)))
;; `message`, said of `s`, through `fail`.
(define fail-at-syn (->* (fails string syn) void)
  (lambda (fail message s) (fail message (syn-start s) (syn-end s))))
(import parser-module mk-symbol mk-list mk-int form-of? syn-string?)

;; The first atom of constant `x`, in the order written, that `bad?` refuses: `why`, there.
(define refuse-atoms (->* (fails syn (subr pure (datum) bool) string) unit)
  (lambda (fail x bad? why)
    (letrec ((each (subr (maxeff (read @globals) spin parses) (syns-a) unit)
               (lambda (xs) (if (null? xs) #u (begin (one (car xs)) (each (cdr xs))))))
             (one (subr (maxeff (read @globals) spin parses) (syn) unit)
               (lambda (y)
                 (tagcase y
                   (atom (d a b xpn) (if (bad? d) (fail-at-syn fail why y) #u))
                   (lst (items d a b xpn) (each items))
                   (dotted (items tail d a b xpn) (begin (each items) (one tail)))
                   (vec (items d a b xpn) (each items))))))
      (one x))))
;; `(§datum x)`, which the quote rewrites make of a list or vector (`quoted-in`): `x`, one constant
;; (TODO §229), its type the checker's (`k-resolve-exp`). It may hold no bytevector, and then no
;; integer past a fixnum or ratio, each refused at the first. As `Checker::parse_datum_form`.
(define datum-form (->* (fails syns-a int int) syn)
  (lambda (fail items a b)
    (let ((x (begin (arity fail items 2 "`(§datum list-or-vector)`" a b) (nth items 1))))
    (begin
      (tagcase x
        (atom (d c e xpn) (fail-at-syn fail "`(§datum list-or-vector)`" x))
        (lst (xs d c e xpn) (if (null? xs) (fail-at-syn fail "`(§datum list-or-vector)`" x) #u))
        (else y #u))
      (refuse-atoms fail x
                    (lambda (d)
                      (and (not (datum-int? d))
                           (or (int? d) (and (datum-rational? d) (not (f64? d))))))
                    (string-append "an integer past a fixnum, or a ratio, cannot be quoted"
                                   " in a list or vector yet"))
      x))))

;; Evidence (`docs/research/eval.md`, "Evidence"): item `i` of `items`,
;; `(given g …)`, each a variable, as `(product (1 g) …)`, what a staging
;; form's operator is given; with no item `i`, `(product)`.
(define given-usage string "evidence is given as `(given variable …)`")
(define reify-usage string "`(reify-… description (given g …))`, the last if any")
;; The forms whose operand is a type's description, made where it is checked (`TODO.md` §317, §337):
;; how many types each names, how many items it has, and its shape.
(define desc-form-types (->* (symbol) int)
  (lambda (h) (case (§symbol->string h) (("data->bytes" "bytes->data") 1) (else 2))))
(define desc-form-arity (->* (symbol) int)
  (lambda (h)
    (case (§symbol->string h)
      (("data->bytes" "bytes->data") 3)
      (("mmap-mapping-file" "mmap-mapping-store" "mapping-store-merge!") 4)
      (("mapping-store-add!" "mapping-store-commit!") 6) (else 5))))
(define desc-form-usage (->* (symbol) string)
  (lambda (h)
    (case (§symbol->string h)
      (("data->bytes") "`(data->bytes type value)`")
      (("bytes->data") "`(bytes->data type bytes)`")
      (("mmap-mapping-file") "`(mmap-mapping-file key-type value-type path)`")
      (("mmap-mapping-store") "`(mmap-mapping-store key-type value-type directory)`")
      (("mapping-store-add!")
       "`(mapping-store-add! key-type value-type directory changes removed)`")
      (("mapping-store-merge!") "`(mapping-store-merge! key-type value-type directory)`")
      (("mapping-store-commit!")
       "`(mapping-store-commit! key-type value-type snapshot changes removed)`")
      (else "`(mapping->file key-type value-type mapping path)`"))))
(define given-form (->* (fails syns-a int int int) syn)
  (lambda (fail items i a b)
    (let ((product (mk-symbol "product" a b)))
      (if (<= (len items) i)
          (mk-list (list product) a b)
          (let ((g (nth items i)))
            (tagcase g
              (lst (gs d c e xpn)
                (if (and (not (null? gs)) (form-of? g 'given))
                    (mk-list (cons product (given-fields fail (cdr gs) 1)) c e)
                    (fail-at-syn fail given-usage g)))
              (else y (fail-at-syn fail given-usage g))))))))
;; Each of `gs`, a variable, as the field `(k g)`, from `k`.
(define given-fields (->* (fails syns-a int) syns-a)
  (lambda (fail gs k)
    (cond ((null? gs) nil)
          ((syn-symbol? (car gs))
           (let ((a (syn-start (car gs))) (b (syn-end (car gs))))
             (cons (mk-list (list (mk-int k a b) (car gs)) a b)
                   (given-fields fail (cdr gs) (+ k 1)))))
          (else (fail-at-syn fail given-usage (car gs))))))

;; The scheduler's module file, which each form loads.
(define processes string "fx26:processes.fx")
;; The file built in that gives standard name `n`'s value, if one does
;; (`check.rs`'s `MODULE_BINDINGS`, `TODO.md` §341, 3); else "".
(define module-file (->* (syn) string)
  (lambda (n)
    (if (syn-symbol? n)
        (case (syn-symbol n)
          ((send receive self icell-get icell-put!) processes)
          ((mapping-update! session-commit!) "fx26:prelude.fx")
          (else ""))
        "")))
;; Whether `items` are `(with #%fx n)` of such a name.
(define module-with? (->* (syns-a) bool)
  (lambda (items)
    (and (= (len items) 3) (syn-symbol? (nth items 1)) (string=? (syn-name (nth items 1)) "#%fx")
         (not (string=? (module-file (nth items 2)) "")))))
;; `(with #%fx n)` of such a name: the file's member, `(with lib n)`, `load`
;; the file's hidden global.
(define module-member (->* (syn exp int int) syn)
  (lambda (n load a b)
    (let ((lib (tagcase load (e-var (x c d k kr) x) (else y '§none))))
      (mk-list (the syns-a (list (mk-symbol "with" a b) (atom lib a b 0) n)) a b))))
;; Form `items`, as a call through the scheduler's load,
;; `load` (its hidden global), at `a`..`b`.
(define process-form (->* (fails syns-a exp int int) syn)
  (lambda (fail items load a b)
    (let* ((lib (tagcase load (e-var (n c d cdk cdkr) n) (else y '§none)))
           (call (lambda ((name string) (args syns-a))
                  (mk-list (cons (mk-list (the syns-a (list (mk-symbol "with" a b) (atom lib a b 0)
                                                            (mk-symbol name a b)))
                                          a b)
                                 args)
                           a b)))
           ;; `(name x …)`, of `n` items, said as `shape`.
           (fixed (lambda ((n int) (shape string) (name string))
                    (begin (arity fail items n shape a b) (call name (cdr items))))))
      (case (syn-head (car items))
        ((spawn) (call "spawn-process" (the syns-a (list (spawn-body fail items a b)))))
        ((spawn-monitored) (spawn-monitored-form fail items call a b))
        ((pselect) (select-form fail items lib a b))
        ((race) (race-form fail items lib a b))
        ((attempt) (attempt-form fail items call a b))
        ((attempt-within) (attempt-within-form fail items call a b))
        (else (par-form fail items lib a b))))))

;; How `process-form` makes a call of the scheduler's procedure, by name.
(define-type calls (subr (maxeff parses spin) (string syns-a) syn))
;; `(spawn-monitored w f (box M r) body …)`: `((with lib spawn-monitored) w
;; f (plambda …))`, the body as `spawn`'s (`spawn-body`).
(define spawn-monitored-form (->* (fails syns-a calls int int) syn)
  (lambda (fail items call a b)
    (let ((usage "`(spawn-monitored watcher on-failure (mailbox message-type place) body …)`"))
      (begin
        (at-least fail items 5 usage a b)
        (call "spawn-monitored"
              (the syns-a (list (nth items 1) (nth items 2)
                                (spawn-body fail (cons (car items) (drop items 3)) a b))))))))
;; `(x y)`, at `a`..`b`.
(define pair-syn (->* (syn syn int int) syn)
  (lambda (x y a b) (mk-list (the syns-a (list x y)) a b)))
;; A list's items, or none.
(define items-of (->* (syn) syns-a)
  (lambda (s) (tagcase s (lst (xs d c e xpn) xs) (else y nil))))

;; `(spawn (box M r) body …)`'s body: `(plambda ((r place)) (lambda ((box
;; (inbox M r)) (r (place r))) body … #u))`.
(define spawn-body (->* (fails syns-a int int) syn)
  (lambda (fail items a b)
    (let ((usage "`(spawn (mailbox message-type place) body …)`"))
      (begin
        (at-least fail items 3 usage a b)
        (let ((h (items-of (nth items 1))))
          (if (and (= (len h) 3) (syn-symbol? (car h)) (syn-symbol? (nth h 2)))
              (let* ((r (nth h 2))
                     (place (mk-symbol "place" a b))
                     (inbox-t (mk-list (the syns-a (list (mk-symbol "inbox" a b) (nth h 1) r)) a b))
                     (place-t (mk-list (the syns-a (list place r)) a b))
                     (params (mk-list (the syns-a (list (pair-syn (car h) inbox-t a b)
                                                        (pair-syn r place-t a b)))
                                      a b))
                     (body (snoc (drop items 2) (atom #u a b 0)))
                     (lam (mk-list (cons (mk-symbol "lambda" a b) (cons params body)) a b))
                     (binder (mk-list (the syns-a (list (pair-syn r place a b))) a b)))
                (mk-list (the syns-a (list (mk-symbol "plambda" a b) binder lam)) a b))
              (fail usage a b)))))))
(define snoc (->* (syns-a syn) syns-a)
  (lambda (xs x) (if (null? xs) (the syns-a (list x)) (cons (car xs) (snoc (cdr xs) x)))))

;; `(par ((x1 e1) … (xn en)) body …)`: `(let ((§par tree)) (let ((x1 (extract §par 1)) (§par
;; (extract §par 2))) … (let ((xn-1 (extract §par 1)) (xn (extract §par 2))) body …)))`, `tree` the
;; branches as nested `par2`s (`par-tree`). What is made for a binding (its thunk, its `extract`s)
;; is at the binding; the rest at the form (the Rust parser's `par_expansion`).
(define par-form (->* (fails syns-a symbol int int) syn)
  (lambda (fail items lib a b)
    (let ((usage "`(par ((name expression) …) body …)`"))
      (begin
        (at-least fail items 3 usage a b)
        (let ((bs (tagcase (nth items 1) (lst (xs d c e xpn) xs) (else y (fail usage a b)))))
          (begin
            (par-check fail bs)
            (if (< (len bs) 2) (fail par-two a b) #u)
            (let* ((p (mk-symbol "§par" a b))
                   (first (mk-list (the syns-a (list (pair-syn p (par-tree bs lib a b) a b))) a b))
                   (lets (par-lets bs p (drop items 2) a b)))
              (mk-list (the syns-a (list (mk-symbol "let" a b) first lets)) a b))))))))
;; What `par` is short of, said.
(define par-two string "`par` runs two branches or more: `(par ((name expression) …) body …)`")
;; Each binding `(name expression)`.
(define par-check (->* (fails syns-a) unit)
  (lambda (fail bs)
    (if (null? bs)
        #u
        (let ((x (items-of (car bs))))
          (if (and (= (len x) 2) (syn-symbol? (car x)))
              (par-check fail (cdr bs))
              (fail-at-syn fail "a `par` binding is `(name expression)`" (car bs)))))))
;; A binding's name, and its expression.
(define par-name (->* (syn) syn) (lambda (bnd) (car (items-of bnd))))
(define par-exp (->* (syn) syn) (lambda (bnd) (nth (items-of bnd) 1)))
;; The branches of `bs` as `((with lib par2) (lambda () e1) rest)`, `rest`
;; the thunk of the last's expression, or of the rest's tree.
(define par-tree (->* (syns-a symbol int int) syn)
  (lambda (bs lib a b)
    (let* ((bnd (car bs)) (sa (syn-start bnd)) (sb (syn-end bnd)))
      (if (null? (cdr bs))
          (thunk-syn (par-exp bnd) sa sb)
          (let* ((op (mk-list (the syns-a (list (mk-symbol "with" a b) (atom lib a b 0)
                                                (mk-symbol "par2" a b)))
                              a b))
                 (rest (if (null? (cdr (cdr bs)))
                           (par-tree (cdr bs) lib a b)
                           (thunk-syn (par-tree (cdr bs) lib a b) a b))))
            (mk-list (the syns-a (list op (thunk-syn (par-exp bnd) sa sb) rest)) a b))))))
;; `(lambda () x)`, at `a`..`b`.
(define thunk-syn (->* (syn int int) syn)
  (lambda (x a b) (mk-list (the syns-a (list (mk-symbol "lambda" a b) (mk-list nil a b) x)) a b)))
;; `(extract p k)`, at `a`..`b`.
(define extract-syn (->* (syn int int int) syn)
  (lambda (p k a b)
    (mk-list (the syns-a (list (mk-symbol "extract" a b) p (mk-int k a b))) a b)))
;; The `let`s binding each branch's value from `p`, the innermost the last
;; two's, around `body`.
(define par-lets (->* (syns-a syn syns-a int int) syn)
  (lambda (bs p body a b)
    (let* ((bnd (car bs)) (sa (syn-start bnd)) (sb (syn-end bnd))
           (mine (pair-syn (par-name bnd) (extract-syn p 1 sa sb) a b))
           (last? (null? (cdr (cdr bs))))
           (next (if last?
                     (pair-syn (par-name (car (cdr bs))) (extract-syn p 2 sa sb) a b)
                     (pair-syn p (extract-syn p 2 sa sb) a b)))
           (binds (mk-list (the syns-a (list mine next)) a b))
           (inside (if last? body (the syns-a (list (par-lets (cdr bs) p body a b))))))
      (mk-list (cons (mk-symbol "let" a b) (cons binds inside)) a b))))
;;; -------------------------------------------------------------- race

;; `(race e1 … en)`: `((with lib race2) (lambda () e1) (lambda () ((with
;; lib race2) (lambda () e2) … (lambda () en))))`: a branch's thunk at its
;; expression, the rest at the form (the Rust parser's `race_expansion`).
(define race-form (->* (fails syns-a symbol int int) syn)
  (lambda (fail items lib a b)
    (begin
      (at-least fail items 3 "`(race expression expression …)`" a b)
      (race-tree (cdr items) lib a b))))
;; The branches `es` as nested `race2`s.
(define race-tree (->* (syns-a symbol int int) syn)
  (lambda (es lib a b)
    (let* ((e (car es)) (sa (syn-start e)) (sb (syn-end e)))
      (if (null? (cdr es))
          (thunk-syn e sa sb)
          (let* ((op (mk-list (the syns-a (list (mk-symbol "with" a b) (atom lib a b 0)
                                                (mk-symbol "race2" a b)))
                              a b))
                 (inner (race-tree (cdr es) lib a b))
                 (rest (if (null? (cdr (cdr es))) inner (thunk-syn inner a b))))
            (mk-list (the syns-a (list op (thunk-syn e sa sb) rest)) a b))))))
;;; ----------------------------------------------------------- attempt

;; `(attempt e h)`: `((with lib attempt1) (lambda () e) h)`, the thunk at
;; its expression (the Rust parser's; Heist's, `FIXPT-CHANGES.md` F1).
(define attempt-form (->* (fails syns-a calls int int) syn)
  (lambda (fail items call a b)
    (begin
      (arity fail items 3 "`(attempt expression on-failure)`" a b)
      (let ((e (nth items 1)))
        (call "attempt1"
              (the syns-a (list (thunk-syn e (syn-start e) (syn-end e)) (nth items 2))))))))
;; `(attempt-within ms e h t)`: `((with lib attempt-within1) ms (lambda () e)
;; h t)`, as the Rust parser's (`TODO.md` §211, 1).
(define attempt-within-form (->* (fails syns-a calls int int) syn)
  (lambda (fail items call a b)
    (begin
      (arity fail items 5 "`(attempt-within milliseconds expression on-failure on-timeout)`" a b)
      (let ((e (nth items 2)))
        (call "attempt-within1"
              (the syns-a (list (nth items 1) (thunk-syn e (syn-start e) (syn-end e))
                                (nth items 3) (nth items 4))))))))
;;; ----------------------------------------------------------- pselect

;; `(pselect (W0 x0 body0 …) … (Wn xn bodyn …))`, each `W` `(icell-get c)`, `(receive box)`,
;; `(sleep-until t)` or `(read-byte)` (whose `c` is `#u`, at `W`, and which is called with none):
;; `(let ((%sel-0 c0) … (%sel-n cn)) (let ((§sel (sync (or-event E0 (or-event E1 … En))))) (if (=
;; §sel 0) (let ((x0 (icell-get %sel-0))) body0 …) … (let ((xn …)) bodyn …))))`, each `E`
;; `(cell-event %sel-i)`, `(mailbox-event %sel-i)`, `(clock-event %sel-i)` or `(stdin-event
;; %sel-i)`, through `lib`. An arm's event, test and `let` at the arm, its `W` at the `W`; the rest
;; at the form (the Rust parser's `select_expansion`).
(define select-form (->* (fails syns-a symbol int int) syn)
  (lambda (fail items lib a b)
    (let ((arms (cdr items)))
      (begin
        (if (null? arms) (fail select-usage a b) #u)
        (select-check fail arms)
        (let* ((sel (mk-symbol "§sel" a b))
               (sync (mk-list (the syns-a (list (lib-op lib "sync" a b)
                                                (select-events arms 0 lib a b)))
                              a b))
               (bind (mk-list (the syns-a (list (pair-syn sel sync a b))) a b))
               (inner (mk-list (the syns-a (list (mk-symbol "let" a b) bind
                                                 (select-arms arms 0 sel lib a b)))
                               a b)))
          (mk-list (the syns-a (list (mk-symbol "let" a b) (mk-list (select-binds arms 0 a b) a b)
                                     inner))
                   a b))))))
;; What `pselect` is short of, said.
(define select-usage string
  (string-append "`(pselect ((icell-get i-cell) name body …) ((receive mailbox) name body …) "
                 "((sleep-until time) name body …) ((read-byte) name body …) "
                 "((process-output process) name body …) "
                 "((process-exit process) name body …) ((process-news) name body …) "
                 "((socket-read socket) name body …) ((accept listener) name body …) …)`"))
(define select-arm-usage string
  (string-append "a `pselect` arm is `((icell-get i-cell) name body …)`, "
                 "`((receive mailbox) name body …)`, `((sleep-until time) name body …)`, "
                 "`((read-byte) name body …)`, `((process-output process) name body …)`, "
                 "`((process-exit process) name body …)`, `((process-news) name body …)`, "
                 "`((socket-read socket) name body …)` or `((accept listener) name body …)`"))
;; The event of a `pselect` arm whose wait is named `w`, or "" if none.
(define wait-event (->* (symbol) string)
  (lambda (w)
    (cond ((symbol=? w 'icell-get) "cell-event")
          ((symbol=? w 'receive) "mailbox-event")
          ((symbol=? w 'sleep-until) "clock-event")
          ((symbol=? w 'read-byte) "stdin-event")
          ((symbol=? w 'process-output) "process-output-event")
          ((symbol=? w 'process-exit) "process-exit-event")
          ((symbol=? w 'process-news) "process-news-event")
          ((symbol=? w 'socket-read) "socket-read-event")
          ((symbol=? w 'accept) "accept-event")
          (else ""))))
;; How many items a `pselect` arm's wait named `w` has: `(read-byte)` and
;; `(process-news)` one.
(define wait-length (->* (symbol) int)
  (lambda (w) (if (or (symbol=? w 'read-byte) (symbol=? w 'process-news)) 1 2)))
;; Each arm `(W x body …)`, `W` `(icell-get c)`, `(receive box)`,
;; `(sleep-until t)` or `(read-byte)`.
(define select-check (->* (fails syns-a) unit)
  (lambda (fail arms)
    (if (null? arms)
        #u
        (let* ((x (items-of (car arms)))
               (w (if (null? x) nil (items-of (car x)))))
          (if (and (>= (len x) 3) (syn-symbol? (nth x 1)) (not (null? w))
                   (= (len w) (wait-length (syn-head (car w))))
                   (not (string=? (wait-event (syn-head (car w))) "")))
              (select-check fail (cdr arms))
              (fail-at-syn fail select-arm-usage (car arms)))))))
;; An arm's `W`, and its `W`'s items.
(define arm-wait (->* (syn) syn) (lambda (arm) (car (items-of arm))))
(define arm-wait-items (->* (syn) syns-a) (lambda (arm) (items-of (arm-wait arm))))
;; An arm's `c`: its `W`'s operand, or, `(read-byte)` having none, `#u` at
;; its `W`.
(define arm-operand (->* (syn) syn)
  (lambda (arm)
    (let ((w (arm-wait-items arm)))
      (if (null? (cdr w))
          (atom #u (syn-start (arm-wait arm)) (syn-end (arm-wait arm)) 0)
          (nth w 1)))))
;; `§sel-i`, at `a`..`b`.
(define sel-name (->* (int int int) syn)
  (lambda (i a b) (mk-symbol (string-append "§sel-" (int->string i)) a b)))
;; `(with lib name)`, at `a`..`b`.
(define lib-op (->* (symbol string int int) syn)
  (lambda (lib name a b)
    (mk-list (the syns-a (list (mk-symbol "with" a b) (atom lib a b 0) (mk-symbol name a b))) a b)))
;; `((%sel-i c) …)`'s items, from arm `i` of `arms`.
(define select-binds (->* (syns-a int int int) syns-a)
  (lambda (arms i a b)
    (if (null? arms)
        nil
        (cons (pair-syn (sel-name i a b) (arm-operand (car arms)) a b)
              (select-binds (cdr arms) (+ i 1) a b)))))
;; The events of `arms`, from arm `i`, joined by `or-event`s.
(define select-events (->* (syns-a int symbol int int) syn)
  (lambda (arms i lib a b)
    (let* ((arm (car arms)) (sa (syn-start arm)) (sb (syn-end arm))
           (op (wait-event (syn-head (car (arm-wait-items arm)))))
           (e (mk-list (the syns-a (list (lib-op lib op sa sb) (sel-name i a b))) sa sb)))
      (if (null? (cdr arms))
          e
          (mk-list (the syns-a (list (lib-op lib "or-event" a b) e
                                     (select-events (cdr arms) (+ i 1) lib a b)))
                   a b)))))
;; The arms of `arms`, from arm `i`, each chosen when `sel` is its number.
(define select-arms (->* (syns-a int syn symbol int int) syn)
  (lambda (arms i sel lib a b)
    (let* ((arm (car arms)) (sa (syn-start arm)) (sb (syn-end arm)) (x (items-of arm))
           (w (arm-wait arm)) (h (car (items-of w)))
           ;; `receive`, `icell-get`: the scheduler's, standard procedures
           ;; now, not forms (`TODO.md` §341, 3).
           (op (if (string=? (module-file h) "") h (lib-op lib (syn-name h) sa sb)))
           (get (mk-list (if (null? (cdr (items-of w)))
                             (the syns-a (list op))
                             (the syns-a (list op (sel-name i a b))))
                         (syn-start w) (syn-end w)))
           (bind (mk-list (the syns-a (list (pair-syn (nth x 1) get sa sb))) sa sb))
           (this (mk-list (cons (mk-symbol "let" sa sb) (cons bind (drop x 2))) sa sb)))
      (if (null? (cdr arms))
          this
          (let ((test (mk-list (the syns-a (list (mk-symbol "=" sa sb) sel (mk-int i sa sb)))
                               sa sb)))
            (mk-list (the syns-a (list (mk-symbol "if" a b) test this
                                       (select-arms (cdr arms) (+ i 1) sel lib a b)))
                     a b))))))

;;; ------------------------------------------------------------ module files
;; Whether `k` is a kind: a name of one, or `(=> …)`.
(define kind-form? (->* (syn) bool)
  (lambda (k)
    (tagcase k
      (lst (xs d a b xpn) (and (not (null? xs)) (symbol=? (syn-head (car xs)) '=>)))
      (else y (case (syn-head k)
                ((region place effect type data sendable flat size conv) #t)
                (else #f))))))
;; Whether binder `b` of a `module-parameters` binds a description, `(name
;; kind)` or `(r region p)`; else it is `(m T)` or `(m T qualified)`, a
;; module parameter (`binder_is_kind`).
(define binder-kind? (->* (syn) bool)
  (lambda (b)
    (tagcase b
      (lst (xs d a b2 xpn)
        (cond ((= (len xs) 2) (kind-form? (nth xs 1)))
              ((= (len xs) 3) (or (kind-form? (nth xs 1))
                                  (not (or (binder-mark? (nth xs 2)) (qualified? (nth xs 2))))))
              (else #t)))
      (else y #t))))
;; Whether `q` is a module parameter's mark (the user's, 2026-11-26):
;; `#:qualified`, not included, its names reached by `with`, `m::name` or
;; `import`, as a parameter with no mark is; or `#:unqualified`, included,
;; its names the file's own, hidden (`binder_mark`).
(define binder-mark? (->* (syn) bool)
  (lambda (q) (or (keyword-named? q 'qualified) (keyword-named? q 'unqualified))))
;; Whether `q` is `qualified`, the mark's spelling before keywords: a module
;; parameter still, whose `lambda` refuses it (`binder-params`).
(define qualified? (->* (syn) bool)
  (lambda (q) (tagcase q (atom (d a b xpn) (symbol=? (syn-head q) 'qualified)) (else y #f))))
;; The binders of form `f`, if it is `(module-parameters (binder …))`.
(define module-binders (->* (syn) syns-a)
  (lambda (f)
    (if (form-of? f 'module-parameters)
        (tagcase f
          (lst (xs d a b xpn)
            (if (= (len xs) 2) (tagcase (nth xs 1) (lst (bs e c z xpn) bs) (else y nil)) nil))
          (else y nil))
        nil)))
(define any-module-binder? (->* (syns-a) bool)
  (lambda (bs)
    (and (not (null? bs)) (or (not (binder-kind? (car bs))) (any-module-binder? (cdr bs))))))
;; Whether `forms` are a file of module parameters (`takes_modules`).
(define takes-modules? (->* (syns-a) bool)
  (lambda (forms) (and (not (null? forms)) (any-module-binder? (module-binders (car forms))))))
(define kind-binders (->* (syns-a) syns-a)
  (lambda (bs)
    (cond ((null? bs) nil)
          ((binder-kind? (car bs)) (cons (car bs) (kind-binders (cdr bs))))
          (else (kind-binders (cdr bs))))))
(define module-binders-only (->* (syns-a) syns-a)
  (lambda (bs)
    (cond ((null? bs) nil)
          ((binder-kind? (car bs)) (module-binders-only (cdr bs)))
          (else (cons (car bs) (module-binders-only (cdr bs)))))))
;; `(include m)` of each module parameter `(m T #:unqualified)`, and, for
;; now, each `(m T)` of no mark (`warn_unmarked`).
(define binder-includes (->* (syns-a int int) syns-a)
  (lambda (bs a b)
    (if (null? bs)
        nil
        (tagcase (car bs)
          (lst (xs d c e xpn)
            (let ((m (car xs)))
              (if (or (= (len xs) 2) (keyword-named? (nth xs 2) 'unqualified))
                  (cons (mk-list (list (mk-symbol "include" a b) m) (syn-start m) (syn-end m))
                        (binder-includes (cdr bs) a b))
                  (binder-includes (cdr bs) a b))))
          (else y (binder-includes (cdr bs) a b))))))
;; Each module parameter as a `lambda`'s, `(m T)`.
(define binder-params (->* (syns-a) syns-a)
  (lambda (bs)
    (if (null? bs)
        nil
        (cons (tagcase (car bs)
                (lst (xs d c e xpn)
                  (if (and (= (len xs) 3) (binder-mark? (nth xs 2)))
                      (mk-list (list (car xs) (nth xs 1)) c e)
                      (car bs)))
                (else y (car bs)))
              (binder-params (cdr bs))))))
;; A file of module parameters' one expression (`modules_made`):
;; `(plambda (kinds) (lambda (modules) (module (hide (include m) …) item …)))`,
;; no `plambda` with no kinds.
(define modules-made (->* (syns-a) syn)
  (lambda (forms)
    (let* ((first (car forms)) (a (syn-start first)) (b (syn-end first))
           (bs (module-binders first)) (kinds (kind-binders bs)) (ms (module-binders-only bs))
           (hide (mk-list (cons (mk-symbol "hide" a b) (binder-includes ms a b)) a b))
           (module (mk-list (cons (mk-symbol "module" a b) (cons hide (cdr forms))) a b))
           (lambda-form
            (mk-list (list (mk-symbol "lambda" a b) (mk-list (binder-params ms) a b) module) a b)))
      (if (null? kinds)
          lambda-form
          (mk-list (list (mk-symbol "plambda" a b) (mk-list kinds a b) lambda-form) a b)))))
;; Whether module item `f` is a form an item may be, by its head; else a
;; list is an expression, run for what it does as the module is made, and
;; an atom is refused as it was (`is_item_form`).
(define item-form? (->* (syn) bool)
  (lambda (f)
    (tagcase f
      (lst (xs d a b xpn)
        (or (null? xs)
            (case (syn-head (car xs))
              ((define-generative define-type define-effect define define* include define-rec hide
                define-datatype define-datatypes §datatypes import)
               #t)
              (else #f))))
      (else y #t))))
;; Of a module's item `f`: 1 if a top-level module's macro's, `(§module-syntax name made)`,
;; which its shape reads (`macros.rs`'s `module_syntax_written`); 2 if a `define-syntax`, which
;; only such a module has, there; else 0.
(define syntax-item (->* (syn) int)
  (lambda (f)
    (tagcase f
      (lst (xs d a b xpn)
        (if (null? xs)
            0
            (case (syn-head (car xs))
              ((§module-syntax) 1)
              ((define-syntax define-syntax-rec) 2)
              (else 0))))
      (else y 0))))
;; How many expressions among the items of the module being read have been
;; made hidden definitions.
(define run-count (ref int rs) (new 0))
;; Expression `f`, a module's item: `(hide (define %run-N f))`, run in
;; order as the module is made (Heist's, 2026-10-28).
(define run-item (->* (syn) syn)
  (lambda (f)
    (let ((n (get run-count)) (a (syn-start f)) (b (syn-end f)))
      (begin
        (set run-count (+ n 1))
        (mk-list (list (mk-symbol "hide" a b)
                       (mk-list (list (mk-symbol "define" a b)
                                      (mk-symbol (string-append "§run-" (int->string n)) a b) f)
                                a b))
                 a b)))))
;; A `load-input` file's forms, loaded at `a`..`b`: its one expression,
;; as the module item `(define input expression)`; refused if not one. A
;; file of module parameters' one is the function of them it makes.
(define input-items (->* (fails syns-a int int) syns-a)
  (lambda (fail forms0 a b)
    (cond
     ((not (null? (old-qualified forms0)))
      (let ((q (car (old-qualified forms0)))) (fail old-qualified-said (syn-start q) (syn-end q))))
     (else
    (if (or (takes-modules? forms0) (and (not (null? forms0)) (null? (cdr forms0))))
        (let* ((forms (if (takes-modules? forms0) (the syns-a (list (modules-made forms0))) forms0))
               (one (car forms))
               (item (the syns-a (list (mk-symbol "define" a b) (mk-symbol "input" a b) one))))
          (the syns-a (cons (mk-list item (syn-start one) (syn-end one)) nil)))
        (fail "a `load-input` file is one expression" a b))))))
;; A `module-parameters` binder's mark as before keywords, the symbol
;; `qualified`, in a list of one; none if there is none (`old_qualified`).
(define old-qualified (->* (syns-a) syns-a)
  (lambda (forms)
    (letrec ((go (subr (maxeff (read @globals) spin) (syns-a) syns-a)
                   (lambda (bs)
                     (if (null? bs)
                         nil
                         (tagcase (car bs)
                           (lst (xs d c e xpn)
                             (if (and (= (len xs) 3) (qualified? (nth xs 2)))
                                 (the syns-a (list (nth xs 2)))
                                 (go (cdr bs))))
                           (else y (go (cdr bs))))))))
      (if (null? forms) nil (go (module-binders (car forms)))))))
(define old-qualified-said string
  (string-append "a module parameter's mark is a keyword now: `#:qualified`, its names reached "
                 "by `m::name`, `with` or `import`; or `#:unqualified`, its names the file's "
                 "own, as a parameter with no mark's are for now"))

;; Whether `s` mentions the name `n` anywhere, quoted or not.
(define syn-mentions? (->* (symbol syn) bool)
  (lambda (n s)
    (tagcase s
      (atom (d a b xpn) (and (symbol? d) (symbol=? d n)))
      (lst (items d a b xpn) (syns-mention? n items))
      (dotted (items t d a b xpn) (or (syns-mention? n items) (syn-mentions? n t)))
      (vec (items d a b xpn) (syns-mention? n items)))))
(define syns-mention? (->* (symbol syns-a) bool)
  (lambda (n ss) (and (not (null? ss)) (or (syn-mentions? n (car ss)) (syns-mention? n (cdr ss))))))
;; A name for an expansion's own variable that `forms` never mention:
;; `base`, else `base1`, `base2` and so on. Its scope is within the form,
;; and nothing refers to a name it does not write, so it captures nothing
;; and nothing captures it.
(define fresh-name (->* (string syns-a) symbol)
  (lambda (base forms) (fresh-from base forms 0)))
(define fresh-from (->* (string syns-a int) symbol)
  (lambda (base forms i)
    (let ((n (§string->symbol (if (= i 0) base (string-append base (int->string i))))))
      (if (syns-mention? n forms) (fresh-from base forms (+ i 1)) n))))
;; `#:relied S` at the start of `rest`, as the expander writes it into a
;; form that opens a module (`macros-shapes.fx`): the module's names,
;; `((value …) (description …))`, or `#f` where they are not known; and
;; what follows it (`parse.rs`'s `written_shape`).
(define written-relied (->* (fails syns-a) (tupleof relied syns-a))
  (lambda (fail rest)
    (if (or (< (len rest) 2) (not (relied-word? (car rest))))
        (tuple (rl-none) rest)
        (let ((s (nth rest 1)))
          (cond ((tagcase s (atom (d a b x) (and (bool? d) (not d))) (else y #f))
                 (tuple (rl-unknown) (drop rest 2)))
                (else
                 (let ((parts (relied-parts s)))
                   (if (null? parts)
                       (fail-at-syn fail relied-usage s)
                       (tuple (car parts) (drop rest 2))))))))))
(define relied-usage string
  (string-append "a module's shape: `((value …) (description …))`, "
                 "the names it gives that the program asked of it"))
;; The module a `with` opens, `s`: a variable (`#%opened`, the innermost `with` of an
;; expression's module); or a path to a module (`path-written`) or an expression, the binder of
;; the `let` of it around the `with`, `§with:(with m x)` or `§opened:start.end`, the expression's
;; place (`parse_with_form`).
(define with-module (->* (fails syn) symbol)
  (lambda (fail s)
    (let ((p (path-written s)))
      (cond ((not (string=? p "")) (§string->symbol (string-append "§with:" p)))
            ((and (syn-symbol? s) (symbol=? (syn-head s) '|#%opened|) (null? (get opened-stack)))
             (begin (fail-at-syn fail (string-append "`#%opened`, the module a `with` of an "
                                                     "expression around opens: none is around")
                                 s)
                    '||))
            ((syn-symbol? s) (opened-named (syn-head s)))
            (else (§string->symbol (string-append "§opened:" (int->string (syn-start s)) "."
                                                 (int->string (syn-end s)))))))))
;; The names the `with`s of expressions being parsed bind their modules to, innermost first.
(define opened-stack (ref names rs) (new nil))
;; Name `n`, or, if it is `#%opened`, the innermost of `opened-stack`.
(define opened-named (->* (symbol) symbol)
  (lambda (n)
    (if (and (symbol=? n '|#%opened|) (not (null? (get opened-stack))))
        (car (get opened-stack))
        n)))
;; Whether `m`, a `with`'s module's name, is an expression's.
(define opened-binder? (->* (symbol) bool)
  (lambda (m)
    (let ((n (§symbol->string m)))
      (and (> (string-length n) 8) (string=? (substring n 0 8) "§opened:")))))
;; A path to a module, `(with m x)`, `m` a variable or a path, `x` a value
;; of it, as written, the expander's records in it left out (`#:relied`);
;; "" if `s` is no path (`parse.rs`'s `module_named`).
(define path-written (->* (syn) string)
  (lambda (s)
    (tagcase s
      (lst (xs d a b xpn)
        (let ((items (if (and (= (len xs) 5) (relied-word? (nth xs 2)))
                         (cons (car xs) (cons (nth xs 1) (drop xs 4)))
                         xs)))
          (if (and (= (len items) 3) (syn-symbol? (nth items 2))
                   (or (string=? (syn-name (car items)) "with")
                       (string=? (syn-name (car items)) "#%fx::with")))
              (let* ((m (nth items 1)) (n (syn-name m))
                     (base (cond ((or (string=? n "#%fx") (string=? n "#%toplevel")) "")
                                 ((syn-symbol? m) (§symbol->string (opened-named (syn-symbol m))))
                                 (else (path-written m)))))
                (if (string=? base "")
                    ""
                    (string-append (string-append "(with " base)
                                   (string-append " " (string-append (syn-name (nth items 2))
                                                                     ")")))))
              "")))
      (else y ""))))
(define relied-word? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (atom (d a b x) (and (keyword? d) (symbol=? (keyword->symbol d) 'relied)))
      (else y #f))))
;; `((value …) (description …))`, `s`, read: in a list of one, none if it
;; is not.
(define relied-parts (->* (syn) (listof relied acyclic))
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (if (= (len items) 2)
            (let ((vs (symbols-in (car items))) (ds (symbols-in (nth items 1))))
              (if (or (null? vs) (null? ds)) nil (list (rl-names (car vs) (car ds)))))
            nil))
      (else y nil))))
;; The names list `s` is, in a list of one; none if it is not one of names.
(define symbols-in (->* (syn) (listof names acyclic))
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (symbols-of items nil))
      (atom (d a b x) (if (null? d) (list (the names nil)) nil))
      (else y nil))))
(define symbols-of (->* (syns-a names) (listof names acyclic))
  (lambda (xs out)
    (cond ((null? xs) (list (reverse out)))
          ((syn-symbol? (car xs)) (symbols-of (cdr xs) (cons (syn-symbol (car xs)) out)))
          (else nil))))

;; The shapes `typecase` tests (`check.rs`'s `SHAPES`, those with a
;; standard predicate), and the predicate of each; `||` if not one.
(define typecase-predicate (->* (symbol) symbol)
  (lambda (s)
    (case s
      ((int) 'int?) ((char) 'char?) ((bool) 'bool?) ((nil) 'null?) ((pair) 'pair?)
      ((string) 'string?) ((symbol) 'symbol?) ((procedure) 'procedure?) ((bloblet) 'array?)
      ((f64) 'f64?) ((f32) 'f32?) ((box) 'ref?) ((sum) 'sum?) ((product) 'product?)
      ((vector) 'vector?) ((bytevector) 'bytevector?) ((keyword) 'keyword?) ((utf8) 'utf8?)
      ((unit) 'unit?)
      (else '||))))
(define typecase-usage string "`(typecase expression (shape name body) … (else name body))`")
(define typecase-needs-else string "a `typecase` needs at least an `else` clause")
(define typecase-else string
  "a `typecase` must end with an `else` clause, `(else body)` or `(else name body)`")
(define typecase-shapes string
  (string-append "a shape `typecase` tests is one of "
                 "int, char, bool, nil, pair, string, symbol, procedure, bloblet, "
                 "f64, f32, box, sum, product, vector, bytevector, keyword, utf8"))
