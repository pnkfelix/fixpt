;;; `define-datatype` and `define-datatypes` (`TODO.md` §374), expanded as the Rust reader expands
;;; them (`datatypes.rs`), as syntax, into the forms they stand for. A structural datatype is a sum
;;; of products, each variant's members labelled from 1, `(define-type name (sumof (tag (productof
;;; (1 T) …)) …))`. Generative ones, `#:generative`, are new types made together, `(§datatypes (head
;;; rep word…) …)`, a form no program writes, whose words name what may see inside the type: `#:seal
;;; n` and `#:unseal n`, its conversions, and `#:makes n …`, its constructors. Either way a
;;; constructor per variant follows, `(define tag (subr pure (T …) name) (lambda (§x1 …) (sum tag
;;; (product (1 §x1) …))))`. Where the form is: a program's, a module's, or a module file's, each
;;; parsing what it is made into. After `parser.fx`.
(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define parser-module ((proj (load-module "fx26:parser.fx") rs re rm rc rp)))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type syn))
(import parser-module syn-symbol? syn-symbol syn-name syn-start syn-end len drop form-of? mk-symbol
        mk-list mk-form mk-pure-subr mk-poly dt-labelled mk-int one-syn identity-at hidden-marks
        (type syns-a names exp-list mod-item mod-items) (effect parses))

;; How a form here fails: the caller's `pfail-at`, as `parser-forms.fx`'s.
(define-type fails (subr parses (string int int) void))
(define fail-at (->* (fails string syn) void)
  (lambda (fail message s) (fail message (syn-start s) (syn-end s))))

(define usage string "`(define-datatype name (tag type …) …)`")
(define group-usage string "`(define-datatypes #:generative (name (tag type …) …) …)`")

(define datatype? (->* (syn) bool)
  (lambda (s) (or (form-of? s 'define-datatype) (form-of? s 'define-datatypes))))
;; A proper list's items; none of anything else.
(define listed (->* (syn) syns-a)
  (lambda (s) (tagcase s (lst (items d a b x) items) (else y nil))))
(define word? (->* (syn) bool)
  (lambda (s) (tagcase s (atom (d a b x) (keyword? d)) (else y #f))))
(define word-is? (->* (syn symbol) bool)
  (lambda (s k)
    (tagcase s (atom (d a b x) (and (keyword? d) (symbol=? (keyword->symbol d) k))) (else y #f))))
(define word-at (->* (symbol int int) syn)
  (lambda (k a b) (atom (symbol->keyword k) a b 0)))
(define one (->* (syn) syns-a) (lambda (s) (cons s nil)))
(define has-name? (->* ((listof symbol acyclic) symbol) bool)
  (lambda (ns n) (and (not (null? ns)) (or (symbol=? n (car ns)) (has-name? (cdr ns) n)))))

;; A datatype as written: its head; its conversions' names, `#:seal`'s and `#:unseal`'s, a list of
;; none or one each; its variants; and where it is.
(define-type written
  (productof (1 syn) (2 syns-a) (3 syns-a) (4 syns-a) (5 int) (6 int)))
(define-type writtens (listof written acyclic))
;; Its name: its head, or its head's first, in a list of one; none if it has none.
(define name-of (->* (syn) syns-a)
  (lambda (head)
    (let ((hs (listed head)))
      (cond ((syn-symbol? head) (one head))
            ((and (not (null? hs)) (syn-symbol? (car hs))) (one (car hs)))
            (else nil)))))
(define written-name (->* (written) syn) (lambda (m) (car (name-of (extract m 1)))))

;; The datatype of head `head`, its words and variants `rest`, at `s`; `generative?` as its form
;; says, `how` the form's usage.
(define read-written (->* (fails syn syn syns-a bool string) written)
  (lambda (fail s head rest generative? how)
    (letrec
        ((go (subr (maxeff parses spin) (syns-a syns-a syns-a) written)
           (lambda (rest seal unseal)
             (if (or (null? rest) (not (word? (car rest))))
                 (cond ((or (null? (name-of head)) (null? rest)) (fail-at fail how s))
                       (else (product (1 head) (2 seal) (3 unseal) (4 rest)
                                      (5 (syn-start s)) (6 (syn-end s)))))
                 (let* ((w (car rest)) (seal? (word-is? w 'seal)) (more (cdr rest)))
                   (cond ((not (or seal? (word-is? w 'unseal))) (fail-at fail how w))
                         ((not generative?)
                          (fail-at fail (string-append "`#:seal` and `#:unseal` name a generative "
                                                       "datatype's conversions: say "
                                                       "`#:generative` before them")
                                   w))
                         ((or (null? more) (not (syn-symbol? (car more)))
                              (not (null? (if seal? seal unseal))))
                          (fail-at fail how w))
                         (seal? (go (cdr more) (one (car more)) unseal))
                         (else (go (cdr more) seal (one (car more))))))))))
      (go rest nil nil))))
;; Each member of a group, `(head variant …)`.
(define read-members (->* (fails syns-a bool) writtens)
  (lambda (fail ms generative?)
    (if (null? ms)
        nil
        (let ((parts (listed (car ms))))
          (if (null? parts)
              (fail-at fail group-usage (car ms))
              (let* ((m (read-written fail (car ms) (car parts) (cdr parts) generative?
                                      group-usage))
                     (rest (read-members fail (cdr ms) generative?)))
                (cons m rest)))))))

;; Datatype `m`'s parameters, as binders, a generative one's variance left out.
(define params-of (->* (fails syns-a bool) syns-a)
  (lambda (fail ps generative?)
    (if (null? ps)
        nil
        (let* ((p (car ps)) (parts (listed p)) (n (len parts))
               (b (cond ((or (= n 0) (not (syn-symbol? (car parts)))) (the syns-a nil))
                        ((= n 2) (one p))
                        ((and generative? (= n 3))
                         (one (mk-list (list (car parts) (car (cdr parts)))
                                       (syn-start p) (syn-end p))))
                        (else (the syns-a nil)))))
          (if (null? b)
              (fail-at fail (if generative?
                                (string-append "a parameter is `(name kind)`, `(name kind +)` or "
                                               "`(name kind -)`")
                                "a parameter is `(name kind)`")
                       p)
              (cons (car b) (params-of fail (cdr ps) generative?)))))))
(define names-of (->* (syns-a) syns-a)
  (lambda (bs) (if (null? bs) nil (cons (car (listed (car bs))) (names-of (cdr bs))))))
(define family? (->* (written) bool) (lambda (m) (not (syn-symbol? (extract m 1)))))
;; Datatype `m`'s type as it is used, `name` or `(name param …)`, of binders `bs`.
(define used-of (->* (written syns-a) syn)
  (lambda (m bs)
    (if (family? m)
        (mk-list (cons (written-name m) (names-of bs)) (extract m 5) (extract m 6))
        (written-name m))))
;; Type `ty` under `m`'s binders `bs`, if it has parameters.
(define poly-of (->* (written syns-a syn) syn)
  (lambda (m bs ty) (if (family? m) (mk-poly bs ty (extract m 5) (extract m 6)) ty)))

;; The type forms, as `parse.rs`'s `TYPE_FORMS`: no variant's tag (`TODO.md` §190), as
;; `(define-datatype var (oneof symbol pat))` would be one variant `oneof`, not the type.
(define type-forms (listof symbol acyclic)
  (list 'arrayof 'narrayof 'bloblet 'composable 'dletrec 'icell 'listof 'mark-key 'moduleof 'mu
        'nat 'nlist 'oneshot 'pairof 'place 'poly 'productof 'prompt-tag 'proves 'ref 'select 'subr
        'sumof 'tupleof 'bool 'oneof 'union 'anyof 'allof '-> '->* 'restrict 'modnames))
;; A variant's tag: a name, or a keyword, `#:circle`, which is its name (the same label, and the
;; constructor `circle`).
(define tag-of (->* (syn) syn)
  (lambda (t)
    (tagcase t
      (atom (d a b xpn) (if (keyword? d) (atom (keyword->symbol d) a b 0) t))
      (else x t))))
;; Whether a variant's `members` say more than types: `=>`, or a first of binders, `((b type)
;; …)`. Kept for constructors that refine their type (`TODO.md` §83).
(define states-its-type? (->* (syns-a) bool)
  (lambda (members)
    (letrec ((arrow? (->* (syns-a) bool)
               (lambda (ms)
                 (and (not (null? ms))
                      (or (and (syn-symbol? (car ms)) (string=? (syn-name (car ms)) "=>"))
                          (arrow? (cdr ms)))))))
      (or (arrow? members)
          (and (not (null? members))
               (let ((l (listed (car members))))
                 (and (not (null? l)) (pair? (listed (car l))))))))))
;; #t, once variant `v` of datatype `name` is one that may be.
(define variant-fine (->* (fails syn syn bool) bool)
  (lambda (fail v name generative?)
    (let ((parts (listed v)))
      (if (or (null? parts) (not (syn-symbol? (tag-of (car parts)))))
          (fail-at fail "a variant is `(tag type …)` or `(#:tag type …)`" v)
          (let* ((tag (tag-of (car parts))) (t (syn-name tag)))
            (cond ((has-name? type-forms (syn-symbol tag))
                   (fail-at fail
                            (string-append "`" t "` is a type form: this would be a variant named `"
                                           t "`, not the type; to name a type, write `(define-type "
                                           (syn-name name) " (" t " …))`")
                            v))
                  ((and generative? (states-its-type? (cdr parts)))
                   (fail-at fail
                            (string-append "a variant that states its own result type, `(tag type …"
                                           " => (name type …))`, or binds types of its own, is not "
                                           "in the language yet")
                            v))
                  (else #t)))))))
(define variants-fine (->* (fails syns-a syn bool) bool)
  (lambda (fail vs name generative?)
    (or (null? vs)
        (and (variant-fine fail (car vs) name generative?)
             (variants-fine fail (cdr vs) name generative?)))))

;; Each variant's arm of the sum, `(tag (productof (1 T) …))`.
(define arms (->* (syns-a int int) syns-a)
  (lambda (vs a b)
    (if (null? vs)
        nil
        (let* ((parts (listed (car vs)))
               (prod (mk-form "productof" (dt-labelled (cdr parts) 1 a b) a b))
               (arm (mk-list (list (tag-of (car parts)) prod) a b)))
          (cons arm (arms (cdr vs) a b))))))
(define tags (->* (syns-a) syns-a)
  (lambda (vs)
    (if (null? vs) nil (cons (tag-of (car (listed (car vs)))) (tags (cdr vs))))))
;; A constructor's parameters, `§x1 …`, from `i`.
(define vars (->* (syns-a int int int) syns-a)
  (lambda (ms i a b)
    (if (null? ms)
        nil
        (let ((x (mk-symbol (string-append "§x" (int->string i)) a b)))
          (cons x (vars (cdr ms) (+ i 1) a b))))))
;; Each constructor: of type `(subr pure (member …) used)`, polymorphic in the parameters if there
;; are any; its value the sum, given to `seal`, if one is, a module's, whose types are abstract.
(define constructors (->* (written syns-a syns-a syns-a) syns-a)
  (lambda (m bs vs seal)
    (if (null? vs)
        nil
        (let* ((a (extract m 5)) (b (extract m 6))
               (parts (listed (car vs)))
               (tag (tag-of (car parts)))
               (ty (poly-of m bs (mk-pure-subr (cdr parts) (used-of m bs) a b)))
               (xs (vars (cdr parts) 1 a b))
               (fields (mk-form "product" (dt-labelled xs 1 a b) a b))
               ;; At its variant: no two constructors' bodies at one place.
               (va (syn-start (car vs))) (vb (syn-end (car vs)))
               (value (mk-form "sum" (list tag fields) va vb))
               (body (if (null? seal) value (mk-list (list (car seal) value) va vb)))
               (make (mk-form "lambda" (list (mk-list xs a b) body) a b))
               (ctor (mk-form "define" (list tag ty make) a b)))
          (cons ctor (constructors m bs (cdr vs) seal))))))
(define rep-of-variants (->* (written) syn)
  (lambda (m)
    (let ((a (extract m 5)) (b (extract m 6))) (mk-form "sumof" (arms (extract m 4) a b) a b))))
;; The binders of datatype `m`, once its variants are ones that may be.
(define read-binders (->* (fails written bool) syns-a)
  (lambda (fail m generative?)
    (let* ((bs (if (family? m)
                   (params-of fail (cdr (listed (extract m 1))) generative?)
                   (the syns-a nil)))
           (fine (variants-fine fail (extract m 4) (written-name m) generative?)))
      bs)))

(define structural (->* (fails writtens) syns-a)
  (lambda (fail ms)
    (if (null? ms)
        nil
        (let* ((m (car ms)) (a (extract m 5)) (b (extract m 6)) (bs (read-binders fail m #f))
               (type (mk-form "define-type" (list (extract m 1) (rep-of-variants m)) a b)))
          (cons type (append (constructors m bs (extract m 4) nil)
                             (structural fail (cdr ms))))))))

;; Member `m`'s conversions, those it names: each the identity, as a `define-generative`'s.
(define conversions (->* (written syns-a syn) syns-a)
  (lambda (m bs rep)
    (let* ((a (extract m 5)) (b (extract m 6)) (used (used-of m bs)) (x (mk-symbol "x" a b))
           (conversion (lambda ((name syns-a) (from syn) (to syn))
                         (if (null? name)
                             name
                             (let ((ty (poly-of m bs (mk-pure-subr (one from) to a b)))
                                   (identity (mk-form "lambda" (list (mk-list (one x) a b) x) a b)))
                               (one (mk-form "define" (list (car name) ty identity) a b)))))))
      (append (conversion (extract m 2) rep used) (conversion (extract m 3) used rep)))))
;; A conversion's name: `given`; else in a module, whose constructors make by it, one of its own.
(define conversion-name (->* (syns-a string written bool) syns-a)
  (lambda (given how m module?)
    (if (or (not (null? given)) (not module?))
        given
        (one (mk-symbol (string-append "§" how ":" (syn-name (written-name m)))
                        (extract m 5) (extract m 6))))))
;; `names`, and the names `ns` after them, each defined once.
(define named-once (->* (fails (listof symbol acyclic) syns-a) (listof symbol acyclic))
  (lambda (fail names ns)
    (cond ((null? ns) names)
          ((has-name? names (syn-symbol (car ns)))
           (fail-at fail (string-append "`" (syn-name (car ns))
                                        "` is defined twice in this group") (car ns)))
          (else (named-once fail (cons (syn-symbol (car ns)) names) (cdr ns))))))
;; A group's members, `(head rep word …)` each, and what follows it.
(define-type grouped (productof (1 syns-a) (2 syns-a)))
(define group
  (->* (fails writtens bool (listof symbol acyclic) (listof symbol acyclic)) grouped)
  (lambda (fail ms module? types names)
    (if (null? ms)
        (product (1 (the syns-a nil)) (2 (the syns-a nil)))
        (let* ((m (car ms)) (a (extract m 5)) (b (extract m 6)) (name (written-name m))
               (once (if (has-name? types (syn-symbol name))
                         (fail (string-append "`" (syn-name name)
                                              "` is defined twice in this group")
                               (syn-start (extract m 1)) (syn-end (extract m 1)))
                         #u))
               (seal (conversion-name (extract m 2) "seal" m module?))
               (unseal (conversion-name (extract m 3) "unseal" m module?))
               (bs (read-binders fail m #t))
               (rep (rep-of-variants m)) (makes (tags (extract m 4)))
               (word (lambda ((k symbol) (n syns-a))
                       (if (null? n) n (cons (word-at k a b) n))))
               (member (mk-list (cons (extract m 1)
                                      (cons rep
                                            (append (word 'seal seal)
                                                    (append (word 'unseal unseal)
                                                            (cons (word-at 'makes a b) makes)))))
                                a b))
               (names (named-once fail names (append (extract m 2) (append (extract m 3) makes))))
               (after (append (if module? (the syns-a nil) (conversions m bs rep))
                              (constructors m bs (extract m 4)
                                            (if module? seal (the syns-a nil)))))
               (rest (group fail (cdr ms) module? (cons (syn-symbol name) types) names)))
          (product (1 (the syns-a (cons member (extract rest 1))))
                   (2 (the syns-a (append after (extract rest 2)))))))))

;; What a group is said to be: 1 `#:generative`, 0 `#:structural`, -1 no such word.
(define said (->* (syns-a) int)
  (lambda (xs)
    (cond ((null? xs) -1) ((word-is? (car xs) 'generative) 1) ((word-is? (car xs) 'structural) 0)
          (else -1))))
;; `(define-datatype name [#:generative] variant …)`, or `(define-datatypes [#:generative] (name
;; variant …) …)`: the forms it stands for, a module's item if `module?`.
(define expand-datatype (->* (fails syn bool) syns-a)
  (lambda (fail s module?)
    (let* ((items (cdr (listed s))) (several? (form-of? s 'define-datatypes))
           (how (if several? group-usage usage))
           (words (cond (several? items)
                        ((null? items) (fail-at fail how s))
                        (else (cdr items))))
           (kind (said words)) (generative? (= kind 1))
           (rest (if (< kind 0) words (cdr words)))
           (ms (if several?
                   (read-members fail rest generative?)
                   (the writtens (cons (read-written fail s (car items) rest generative? how)
                                       nil)))))
      (cond ((null? ms) (fail-at fail how s))
            (generative?
             (let ((g (group fail ms module? nil nil)))
               (cons (mk-form "§datatypes" (extract g 1) (syn-start s) (syn-end s))
                     (extract g 2))))
            (else (structural fail ms))))))

;;; --------------------------------------------------- the group's form, read

;; Whether `s` is a group of generative datatypes, as `group` makes it.
(define datatypes-form? (->* (syn) bool) (lambda (s) (form-of? s '§datatypes)))
(define group-members (->* (syn) syns-a) (lambda (s) (cdr (listed s))))
(define member-head (->* (syn) syn) (lambda (m) (car (listed m))))
(define member-rep (->* (syn) syn) (lambda (m) (car (cdr (listed m)))))
;; The names of the types group `s` makes; none of another form.
(define group-names (->* (syn) names)
  (lambda (s) (if (datatypes-form? s) (heads-names (group-members s)) nil)))
(define heads-names (->* (syns-a) names)
  (lambda (ms)
    (if (null? ms)
        nil
        (cons (syn-symbol (car (name-of (member-head (car ms))))) (heads-names (cdr ms))))))
;; What word `k` names of member `m`: a conversion, in a list of none or one, or, `makes`, its
;; constructors.
(define member-names (->* (syn symbol) syns-a)
  (lambda (m k)
    (letrec ((go (->* (syns-a) syns-a)
               (lambda (xs)
                 (cond ((null? xs) nil)
                       ((not (word-is? (car xs) k)) (go (cdr xs)))
                       ((symbol=? k 'makes) (cdr xs))
                       (else (one (car (cdr xs))))))))
      (go (drop (listed m) 2)))))
;; The members `ms` of the group `f`, a module's: each an abstract type, as a
;; `define-generative`'s, its representation in `(§datatype n rep)`, `n` how many the group has
;; from it on, by which the checker reads them together (`k-resolve-items`).
(define members-items (->* (syn syns-a) mod-items)
  (lambda (f ms)
    (if (null? ms)
        nil
        (let* ((m (car ms)) (a (syn-start f)) (b (syn-end f)) (head (member-head m))
               (name (syn-symbol (car (name-of head)))) (rep0 (member-rep m))
               (ra (syn-start rep0)) (rb (syn-end rep0))
               (rep (mk-form "§datatype" (list (mk-int (len ms) ra rb) rep0) ra rb))
               (it (the mod-item
                        (product (1 0)
                                 (2 (the names (list name
                                                     (syn-symbol (car (member-names m 'seal)))
                                                     (syn-symbol (car (member-names m 'unseal))))))
                                 (3 (if (pair? (drop-first (listed head)))
                                        (the syns-a (list rep head))
                                        (one-syn rep)))
                                 (4 (the exp-list (list (identity-at a b) (identity-at a b))))))))
          (cons it (members-items f (cdr ms)))))))
(define drop-first (->* (syns-a) syns-a) (lambda (xs) (if (null? xs) xs (cdr xs))))
;; `its`' marks, hidden (`hidden-marks`), before `rest`.
(define members-marks (->* (syn mod-items mod-items) mod-items)
  (lambda (f its rest)
    (if (null? its)
        rest
        (append (cdr (hidden-marks (car its) f nil)) (members-marks f (cdr its) rest)))))
;; Group `f`'s items, a module's, before the items `rest`; marked after them if `hid?`.
(define group-items (->* (syn bool mod-items) mod-items)
  (lambda (f hid? rest)
    (let ((its (members-items f (group-members f))))
      (append its (if hid? (members-marks f its rest) rest)))))
