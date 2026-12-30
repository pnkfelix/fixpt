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
(import parser-module syn-symbol? syn-symbol syn-string? syn-name syn-start syn-end len drop
        form-of? mk-symbol mk-list mk-form mk-pure-subr mk-poly dt-labelled mk-int one-syn
        identity-at hidden-marks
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

;; What is said of an `#:invariant` (`TODO.md` §362) that is not one.
(define module-invariant "a module's type has no `#:invariant` yet: only a program's own")
(define family-invariant "a type with parameters has no `#:invariant` yet")
(define not-generative
  (string-append "an `#:invariant` is a generative datatype's: say `#:generative` before its "
                 "variants"))

;; A datatype as written: its head; its conversions' names, `#:seal`'s and `#:unseal`'s, a list of
;; none or one each; its variants; where it is; and its `#:witness`, a list of none or one.
(define-type written
  (productof (1 syn) (2 syns-a) (3 syns-a) (4 syns-a) (5 int) (6 int) (7 syns-a)))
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
        ((go (subr (maxeff parses spin) (syns-a syns-a syns-a syns-a) written)
           (lambda (rest seal unseal witness)
             (if (or (null? rest) (not (word? (car rest))))
                 (cond ((or (null? (name-of head)) (null? rest)) (fail-at fail how s))
                       (else (product (1 head) (2 seal) (3 unseal) (4 rest)
                                      (5 (syn-start s)) (6 (syn-end s)) (7 witness))))
                 (let* ((w (car rest)) (seal? (word-is? w 'seal)) (more (cdr rest)))
                   (cond ((and (word-is? w 'witness) (not generative?))
                          (fail-at fail not-generative w))
                         ((word-is? w 'witness)
                          (if (or (null? more) (not (null? witness)))
                              (fail-at fail how w)
                              (go (cdr more) seal unseal (one (car more)))))
                         ((not (or seal? (word-is? w 'unseal))) (fail-at fail how w))
                         ((not generative?)
                          (fail-at fail (string-append "`#:seal` and `#:unseal` name a generative "
                                                       "datatype's conversions: say "
                                                       "`#:generative` before them")
                                   w))
                         ((or (null? more) (not (syn-symbol? (car more)))
                              (not (null? (if seal? seal unseal))))
                          (fail-at fail how w))
                         (seal? (go (cdr more) (one (car more)) unseal witness))
                         (else (go (cdr more) seal (one (car more)) witness))))))))
      (go rest nil nil nil))))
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
;; A variant's member as a type: `(x : T)`'s, `T`.
(define member-type (->* (syn) syn)
  (lambda (m)
    (let ((l (listed m)))
      (if (and (= (len l) 3) (syn-symbol? (car l)) (syn-symbol? (car (cdr l)))
               (string=? (syn-name (car (cdr l))) ":"))
          (car (cdr (cdr l)))
          m))))
(define member-types (->* (syns-a) syns-a)
  (lambda (ms) (if (null? ms) nil (cons (member-type (car ms)) (member-types (cdr ms))))))
;; Of a variant's parts: those before its `#:invariant`, and from it on, none if it has none.
(define before-invariant (->* (syns-a) syns-a)
  (lambda (ps)
    (if (or (null? ps) (word-is? (car ps) 'invariant))
        nil
        (cons (car ps) (before-invariant (cdr ps))))))
(define from-invariant (->* (syns-a) syns-a)
  (lambda (ps)
    (if (or (null? ps) (word-is? (car ps) 'invariant)) ps (from-invariant (cdr ps)))))
;; #t, once `said`, a variant's parts from its `#:invariant` on, are ones that may be: of a
;; datatype `generative?` or not, with parameters or not, a module's or not.
(define invariant-fine (->* (fails syns-a bool bool bool) bool)
  (lambda (fail said generative? family? module?)
    (cond ((null? said) #t)
          ((not generative?) (fail-at fail not-generative (car said)))
          ((not (= (len said) 2))
           (fail-at fail (string-append "an invariant ends its variant, `(tag (x : type) … "
                                        "#:invariant p)`: `p` what holds of its members, by "
                                        "their names")
                    (car said)))
          (family? (fail-at fail family-invariant (car said)))
          (module? (fail-at fail module-invariant (car said)))
          (else #t))))
;; #t, once variant `v` of datatype `name` is one that may be.
(define variant-fine (->* (fails syn syn bool bool bool) bool)
  (lambda (fail v name generative? family? module?)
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
                  (else (invariant-fine fail (from-invariant (cdr parts)) generative? family?
                                        module?))))))))
(define variants-fine (->* (fails syns-a syn bool bool bool) bool)
  (lambda (fail vs name generative? family? module?)
    (or (null? vs)
        (and (variant-fine fail (car vs) name generative? family? module?)
             (variants-fine fail (cdr vs) name generative? family? module?)))))
;; How many of variants `vs` have an invariant.
(define invariants (->* (syns-a) int)
  (lambda (vs)
    (if (null? vs)
        0
        (+ (if (null? (from-invariant (listed (car vs)))) 0 1) (invariants (cdr vs))))))
;; The constructor that makes datatype `m`'s witness (`datatypes.rs`'s `datatype_witness`), in a
;; list of one; none if it has none, which is refused if none of its variants is without an
;; invariant.
(define witness-made (->* (fails written) syns-a)
  (lambda (fail m)
    (let ((said (invariants (extract m 4))) (seal (extract m 2)) (w (extract m 7)))
      (cond ((and (> said 0) (not (null? seal)))
             (fail-at fail (string-append "a datatype with an `#:invariant` has no `#:seal`: its "
                                          "constructors alone make its values")
                      (car seal)))
            ((and (null? w) (= said (len (extract m 4))))
             (fail-at fail (string-append "a datatype whose every variant has an `#:invariant` "
                                          "names a value there is, `#:witness (tag e …)`, before "
                                          "its variants")
                      (extract m 1)))
            ((null? w) nil)
            ((= said 0)
             (fail-at fail "a `#:witness` is of a type with an `#:invariant`" (car w)))
            (else
             (let ((tag (tag-among (listed (car w)) (tags (extract m 4)))))
               (if (null? tag)
                   (fail-at fail (string-append "a `#:witness` is a value one of the type's "
                                                "constructors makes, `(tag e …)`")
                            (car w))
                   tag)))))))
;; That of `tags` the first of `items` names, in a list of one; or none.
(define tag-among (->* (syns-a syns-a) syns-a)
  (lambda (items tags)
    (cond ((or (null? items) (null? tags) (not (syn-symbol? (car items)))) nil)
          ((symbol=? (syn-symbol (car items)) (syn-symbol (car tags))) (one (car tags)))
          (else (tag-among items (cdr tags))))))
;; `(tempest (the name e))`, `e` datatype `m`'s witness, which a proof and a test owe; or none.
(define witness-owed (->* (written) syns-a)
  (lambda (m)
    (let ((a (extract m 5)) (b (extract m 6)) (w (extract m 7)))
      (if (null? w)
          w
          (one (mk-form "tempest" (one (mk-form "the" (list (extract m 1) (car w)) a b)) a b))))))

;; Each variant's arm of the sum, `(tag (productof (1 T) …))`.
(define arms (->* (syns-a int int) syns-a)
  (lambda (vs a b)
    (if (null? vs)
        nil
        (let* ((parts (listed (car vs)))
               (types (member-types (before-invariant (cdr parts))))
               (prod (mk-form "productof" (dt-labelled types 1 a b) a b))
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
;; Each constructor: of type `(subr pure (member …) used)`, and `(requires p)` if its variant says
;; `#:invariant p`, polymorphic in the parameters if there are any; its value the sum, given to
;; `seal`, if one is, a module's, whose types are abstract.
(define constructors (->* (written syns-a syns-a syns-a) syns-a)
  (lambda (m bs vs seal)
    (if (null? vs)
        nil
        (let* ((a (extract m 5)) (b (extract m 6))
               (parts (listed (car vs)))
               (tag (tag-of (car parts)))
               (members (before-invariant (cdr parts))) (said (from-invariant (cdr parts)))
               (ty (poly-of m bs
                            (if (null? said)
                                (mk-pure-subr members (used-of m bs) a b)
                                (mk-form "subr"
                                         (list (mk-symbol "pure" a b) (mk-list members a b)
                                               (used-of m bs) (mk-form "requires" (cdr said) a b))
                                         a b))))
               (xs (vars members 1 a b))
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
(define read-binders (->* (fails written bool bool) syns-a)
  (lambda (fail m generative? module?)
    (let* ((bs (if (family? m)
                   (params-of fail (cdr (listed (extract m 1))) generative?)
                   (the syns-a nil)))
           (fine (variants-fine fail (extract m 4) (written-name m) generative? (family? m)
                                module?)))
      bs)))

(define structural (->* (fails writtens) syns-a)
  (lambda (fail ms)
    (if (null? ms)
        nil
        (let* ((m (car ms)) (a (extract m 5)) (b (extract m 6)) (bs (read-binders fail m #f #f))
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
;; A group's members, `(head rep word …)` each, what follows it, and the witnesses after that.
(define-type grouped (productof (1 syns-a) (2 syns-a) (3 syns-a)))
(define group
  (->* (fails writtens bool (listof symbol acyclic) (listof symbol acyclic)) grouped)
  (lambda (fail ms module? types names)
    (if (null? ms)
        (product (1 (the syns-a nil)) (2 (the syns-a nil)) (3 (the syns-a nil)))
        (let* ((m (car ms)) (a (extract m 5)) (b (extract m 6)) (name (written-name m))
               (once (if (has-name? types (syn-symbol name))
                         (fail (string-append "`" (syn-name name)
                                              "` is defined twice in this group")
                               (syn-start (extract m 1)) (syn-end (extract m 1)))
                         #u))
               (seal (conversion-name (extract m 2) "seal" m module?))
               (unseal (conversion-name (extract m 3) "unseal" m module?))
               (bs (read-binders fail m #t module?)) (witness (witness-made fail m))
               (rep (rep-of-variants m)) (makes (tags (extract m 4)))
               (word (lambda ((k symbol) (n syns-a))
                       (if (null? n) n (cons (word-at k a b) n))))
               (member (mk-list (cons (extract m 1)
                                      (cons rep
                                            (append (word 'seal seal)
                                                    (append (word 'unseal unseal)
                                                            (append (word 'witness witness)
                                                                    (cons (word-at 'makes a b)
                                                                          makes))))))
                                a b))
               (names (named-once fail names (append (extract m 2) (append (extract m 3) makes))))
               (after (append (if module? (the syns-a nil) (conversions m bs rep))
                              (constructors m bs (extract m 4)
                                            (if module? seal (the syns-a nil)))))
               (rest (group fail (cdr ms) module? (cons (syn-symbol name) types) names)))
          (product (1 (the syns-a (cons member (extract rest 1))))
                   (2 (the syns-a (append after (extract rest 2))))
                   (3 (the syns-a (append (witness-owed m) (extract rest 3)))))))))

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
                     (append (extract g 2) (extract g 3)))))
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

;;; ------------------------------------------------------------ `define-generative`
;; A `define-generative`'s conversions' names, from its parts after its type, `rest`, `#:seal mk
;; #:unseal get` (`docs/research/generative-types.md` §7), which it must name. What is wrong said
;; through `fail`, at `s`, the form, or at the part; as the Rust checker's `generative_parts`, its
;; messages too.
(define generative-conversions (->* (fails syns-a symbol syn) names)
  (lambda (fail rest n s)
    (let ((given (gen-named fail rest '§none '§none #f #f #f s)) (t (§symbol->string n)))
      (if (null? given)
          (begin (fail-at fail (string-append "a generative type names its conversions, "
                                                  "`#:seal` and `#:unseal`: as they were, "
                                                  "`(define-generative " t " … #:seal up-" t
                                                  " #:unseal down-" t ")`")
                              s)
                 given)
          given))))
(define gen-usage
  (string-append "`(define-generative name type #:seal name #:unseal name)`, or "
                 "`(define-generative (name (param kind) …) type …)`, "
                 "`#:invariant (x p) #:witness e`, `#:identity-via-rep` or "
                 "`#:show \"text\"` after"))
(define invariant-usage
  (string-append "an invariant is `#:invariant (x p) #:witness e`: `p` what holds of `x`, "
                 "what a value is made of, and `e` one it holds of"))
(define gen-both? (->* (symbol symbol) bool)
  (lambda (seal unseal) (not (or (symbol=? seal '§none) (symbol=? unseal '§none)))))
;; The names `rest`'s pairs give, `seal` and `unseal` so far (`§none` if not): both, or none;
;; after them, each once if at all, `#:identity-via-rep` (`via`), `#:show "text"` (`shown`), and
;; `#:invariant (x p) #:witness e` (`inv`).
(define gen-named (->* (fails syns-a symbol symbol bool bool bool syn) names)
  (lambda (fail rest seal unseal via shown inv s)
    (cond ((null? rest)
           (cond ((and (symbol=? seal '§none) (symbol=? unseal '§none)) (the names nil))
                 ((or (symbol=? seal '§none) (symbol=? unseal '§none))
                  (fail-at fail (string-append "a generative type's conversions are named "
                                                   "both, `#:seal` and `#:unseal`: one alone, "
                                                   "not yet")
                               s))
                 (else (the names (list seal unseal)))))
          ((and (word-is? (car rest) 'identity-via-rep) (not via) (gen-both? seal unseal))
           (gen-named fail (cdr rest) seal unseal #t shown inv s))
          ((and (word-is? (car rest) 'show) (not shown) (not (null? (cdr rest)))
                (syn-string? (car (cdr rest))) (gen-both? seal unseal))
           (gen-named fail (cdr (cdr rest)) seal unseal via #t inv s))
          ((and (word-is? (car rest) 'invariant) (not inv) (gen-both? seal unseal))
           (if (null? (gen-invariant rest))
               (fail-at fail invariant-usage (car rest))
               (gen-named fail (drop rest 4) seal unseal via shown #t s)))
          ((or (null? (cdr rest)) (not (syn-symbol? (car (cdr rest)))))
           (fail-at fail gen-usage (car rest)))
          ((and (word-is? (car rest) 'seal) (symbol=? seal '§none))
           (gen-named fail (cdr (cdr rest)) (syn-symbol (car (cdr rest))) unseal via shown inv s))
          ((and (word-is? (car rest) 'unseal) (symbol=? unseal '§none))
           (gen-named fail (cdr (cdr rest)) seal (syn-symbol (car (cdr rest))) via shown inv s))
          (else (fail-at fail gen-usage (car rest))))))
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
          ((word-is? (car rest) 'show) (the syns-a (list (car (cdr rest)))))
          (else (gen-show-text (cdr rest))))))
(define gen-via-rep? (->* (syns-a) bool)
  (lambda (rest)
    (and (not (null? rest))
         (or (word-is? (car rest) 'identity-via-rep) (gen-via-rep? (cdr rest))))))
;; What a `define-generative`'s parts after its type say each value satisfies, `#:invariant (x p)
;; #:witness e` (`TODO.md` §362): `x`, `p` and `e`; none if they do not, or not so.
(define gen-invariant (->* (syns-a) syns-a)
  (lambda (rest)
    (cond ((null? rest) nil)
          ((not (word-is? (car rest) 'invariant)) (gen-invariant (cdr rest)))
          ((< (len rest) 4) nil)
          (else
           (let ((said (listed (car (cdr rest)))) (more (cdr (cdr rest))))
             (if (and (= (len said) 2) (syn-symbol? (car said)) (word-is? (car more) 'witness))
                 (the syns-a (list (car said) (car (cdr said)) (car (cdr more))))
                 nil))))))
;; A module's `define-generative`'s conversions' names, as `generative-conversions`; which has no
;; invariant yet, as a specification calls globals only.
(define module-conversions (->* (fails syns-a symbol syn) names)
  (lambda (fail rest n s)
    (let ((ns (generative-conversions fail rest n s)))
      (if (null? (gen-invariant rest))
          ns
          (fail-at fail module-invariant s)))))
;; A parameter as a binder, its variance left out.
(define gen-binder (->* (fails syn int int) syn)
  (lambda (fail param a b)
    (let ((p (listed param)))
      (if (>= (len p) 2)
          (mk-list (list (car p) (car (cdr p))) a b)
          (fail-at fail "a parameter is `(name kind)`, `(name kind +)` or `(name kind -)`"
                   param)))))
;; The parameters as binders, and their names.
(define gen-binders (->* (fails syns-a int int) syns-a)
  (lambda (fail ps a b)
    (if (null? ps)
        nil
        (let ((binder (gen-binder fail (car ps) a b)))
          (cons binder (gen-binders fail (cdr ps) a b))))))
(define gen-names (->* (syns-a) syns-a)
  (lambda (bs)
    (if (null? bs)
        nil
        (cons (car (listed (car bs))) (gen-names (cdr bs))))))
;; The types of its seal and its unseal, between `rep` and `used`, under `binders`, if it has
;; parameters; what `inv`, its `gen-invariant`, says, required by the one and ensured by the other.
(define conversion-types (->* (fails bool syns-a syns-a syn syn syn int int) syns-a)
  (lambda (fail family? binders inv rep used s a b)
    (let ((plain (lambda ((from syn) (to syn))
                   (let ((t (mk-pure-subr (one from) to a b)))
                     (if family? (mk-poly binders t a b) t))))
          (says (lambda ((word string) (of syns-a) (from syn) (to syn))
                  (mk-form "subr" (list (mk-symbol "pure" a b) (mk-list (one from) a b) to
                                        (mk-form word of a b))
                           a b))))
      (cond ((null? inv) (the syns-a (list (plain rep used) (plain used rep))))
            (family? (fail-at fail family-invariant s))
            (else
             (let* ((x (car inv)) (p (car (cdr inv)))
                    (param (mk-list (list x (mk-symbol ":" a b) rep) a b)))
               (the syns-a (list (says "requires" (one p) param used)
                                 (says "ensures" (list x p) used rep)))))))))
;; That the seal, named `up`, takes the value `inv` says it does, for a proof and a test.
(define witness-form (->* (symbol syns-a int int) syn)
  (lambda (up inv a b)
    (let ((made (list (mk-symbol (§symbol->string up) a b) (car (cdr (cdr inv))))))
      (mk-form "tempest" (one (mk-list made a b)) a b))))
