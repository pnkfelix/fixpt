;;; Typed hygienic macros, in FX-26: what binds what in syntax aligned with
;;; syntax types (`macros-align.fx`'s nodes), walked by Herman's rules, and
;;; a pattern variable placed in a template checked against its signature
;;; (`macros.rs`'s `walk`, `eval`, `levels_of` and `placed`). Part of the
;;; expander: loaded by `macros-match.fx`, and loading `macros-align.fx`,
;;; so that `macros.fx` takes one instance of each through it.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define align-module ((proj (load-module "fx26:macros-align.fx") rs re rm rc rp)))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type syn))
(import parser-module syn-start syn-end syn-symbol? syn-symbol syn-expansion syn-name syn-datums
        syn->datum (type syns-a names))
(import types-module fail-at kind-of unfold simple-kind? sub? atm-var atm-rib-of atm-lit show-syn
        split syn-nil? name-in? addr=? reserved-sym?
        bind-rib bind-cage bind-direct bind-earlier bind-shape ring-rib ring-at ring-shape
        s-expr s-defn s-literal s-mark
        (type fails addr entries rings bind sty atm atms))
(import align-module sorted-strings
        node-export node-imports node-syn node-core node-kids node-many? repeated?
        seq-depths
        cage-seq? program-walk lv-rib lv-cage lv-earlier lv-shape k-pair k-pvar k-binder k-ref
        k-form k-desc k-seq
        env-within binder-name align nodes-reset! nnodes heads pending pending-node? head-read
        env-empty env-levels env-lookup unplaced node-path macro? makes-desc? scoped-on scoped-apps
        scoped-whole addr-in? exports-nothing? macro-of defined
        (type level levels found rooted pinfo pvars env))
(define nodes-module (with align-module nodes-module))
(import nodes-module scoped-words scoped-head? top-words fx-word node-head mark-now module-bound?
        standards-in quoting? gives-at? with-words-on given-places (type given))
;; What a module a form opens gives as macros (`TODO.md` §341, 5, C), and
;; the helpers moved to `macros-words.fx`, given on from here.
(define words-module (with nodes-module words-module))
(import words-module gives-macro-at macro-by given-macro-name? scoped-given given-path given-around
        given-paths given-toggled around-any? addr-without all-given-macros names-ungiven
        macro-names-onto reserved-only names-among syn-defined-names reserved-onto opened-of
        opened-by opened-around scopes-around outside-of (type opened openeds)
        at-places at-place rebuilt list-at pt-use pt-path pt-app path-named? part-here index-path
        uses-sorted uses-in uses-past (type ixs part uses))

;;; ------------------------------------------------------------ binding

;; The tree under `at`, walked with environment `env`, under `depth0`
;; ellipses: what it finds, in the order a walk finds them; each node an
;; ellipsis follows noted in `seq-depths`.
(define walk (->* (fails int env bool int) found)
  (lambda (fail at env many0 depth0)
    (let* ((many (or many0 (node-many? at)))
           (depth (if (repeated? at) (+ depth0 1) depth0))
           (noted (if (repeated? at) (set seq-depths (cons (tuple at depth) (get seq-depths))) #u))
           (env2 (imported fail (node-imports at) env (node-syn at)))
           ;; A pending list's scope, for its head (`Node::head`).
           (head (if (and (not (null? (get pending))) (pending-node? at))
                     (the found (list (tuple at env2 many depth)))
                     nil)))
      (append head (tagcase (node-kids at)
        (k-pair (x y) (append (walk fail x env2 many depth) (walk fail y env2 many depth)))
        (k-form (x) (walk fail x env2 many depth))
        ;; An element of a ribcage's list, in the scope of what the
        ;; repetitions before it bound.
        (k-seq (x) (walk fail x (if (cage-seq? at) (earlier fail x env2) env2) many depth))
        (k-desc (xs) (walk-each fail xs env2 many depth))
        (k-pvar (n) (the found (list (tuple at env2 many depth))))
        (k-binder (n d) (the found (list (tuple at env2 many depth))))
        (k-ref (n d free) (the found (list (tuple at env2 many depth))))
        (else y (the found nil)))))))
(define walk-each (->* (fails (listof int acyclic) env bool int) found)
  (lambda (fail xs env many depth)
    (if (null? xs)
        nil
        (let ((first (walk fail (car xs) env many depth)))
          (append first (walk-each fail (cdr xs) env many depth))))))
;; `env` with what the repetitions of element `x` before each bound, which
;; its binders' names cannot tell from its own.
(define earlier (->* (fails int env) env)
  (lambda (fail x env)
    (let ((ls (levels-of fail x (node-syn x))))
      (env-within env (cons (lv-earlier (earlier-atoms ls)) (earlier-cages ls)) binder-name))))
(define earlier-atoms (->* (levels) atms)
  (lambda (ls)
    (if (null? ls)
        nil
        (append (tagcase (car ls)
                  (lv-rib (as) as) (lv-earlier (as) as) (lv-cage (n) nil) (lv-shape (m) nil))
                (earlier-atoms (cdr ls))))))
(define earlier-cages (->* (levels) levels)
  (lambda (ls)
    (cond ((null? ls) nil)
          ((tagcase (car ls) (lv-cage (n) #t) (lv-shape (m) #t) (else y #f))
           (cons (car ls) (earlier-cages (cdr ls))))
          (else (earlier-cages (cdr ls))))))
;; `env` with what each import binds before it, the last import innermost.
(define imported (->* (fails rooted env syn) env)
  (lambda (fail is env s)
    (if (null? is)
        env
        (imported fail (cdr is)
                  (env-within env
                              (own-first
                                (evaluate fail (extract (car is) 1) (extract (car is) 2) s))
                              binder-name)
                  s))))
;; In a program's walk, what one import binds of its own before the modules
;; it opens: a module's items before what its `include`s give, as the
;; checkers read them (`macros/shapes.rs`'s `segments_of`).
(define own-first (->* (levels) levels)
  (lambda (ls)
    (if (get program-walk)
        (append (levels-shaped #f ls) (levels-shaped #t ls))
        ls)))
(define levels-shaped (->* (bool levels) levels)
  (lambda (shaped ls)
    (cond ((null? ls) nil)
          ((eq? shaped (tagcase (car ls) (lv-shape (m) #t) (else y #f)))
           (cons (car ls) (levels-shaped shaped (cdr ls))))
          (else (levels-shaped shaped (cdr ls))))))
;; What `b` binds, its addresses from `root`: levels, innermost first.
(define evaluate (->* (fails bind int syn) levels)
  (lambda (fail b root s)
    (tagcase b
      (bind-rib (es) (list (lv-rib (rib fail es root s))))
      (bind-cage (rings) (cage fail rings root s))
      (bind-direct (as) (list (lv-rib as)))
      (bind-earlier (as) (list (lv-earlier as)))
      (bind-shape (a) (list (lv-shape (nav fail root a s)))))))
(define cage (->* (fails rings int syn) levels)
  (lambda (fail rings root s)
    (if (null? rings)
        nil
        (append (tagcase (car rings)
                  (ring-rib (es) (the levels (list (lv-rib (rib fail es root s)))))
                  (ring-at (a) (levels-of fail (nav fail root a s) s))
                  (ring-shape (a) (the levels (list (lv-shape (nav fail root a s))))))
                (cage fail (cdr rings) root s)))))
(define rib (->* (fails entries int syn) atms)
  (lambda (fail es root s)
    (if (null? es)
        nil
        (let* ((t (nav fail root (extract (car es) 1) s)) (delta (extract (car es) 2))
               (ts (node-syn t)) (rest (rib fail (cdr es) root s)))
          (tagcase (node-kids t)
            (k-pvar (n)
              (cond ((binder-delta? delta) (append (binder-atms fail t delta) rest))
                    ;; A use's description: what its own `poly`s bind is the
                    ;; use's, which nothing the template writes can name.
                    ((and (= delta 2) (= (kind-of (node-core t)) 4)) rest)
                    ((and (= delta 2) (exports-nothing? t)) rest)
                    ((= delta 2) (cons (atm-rib-of n) rest))
                    ((= delta 3) (begin (env-in-rib fail ts) rest))
                    (else rest)))
            (k-binder (n d)
              (cond ((binder-delta? delta) (append (binder-atms fail t delta) rest))
                    ((= delta 2) (append (exported-rib fail t ts s) rest))
                    ((= delta 3) (begin (env-in-rib fail ts) rest))
                    (else rest)))
            (else y
              (cond ((binder-delta? delta) (append (binder-atms fail t delta) rest))
                    ((= delta 2) (append (exported-rib fail t ts s) rest))
                    ((= delta 3) (begin (env-in-rib fail ts) rest))
                    (else rest))))))))
;; Whether δ `delta` binds a variable: a value's, a description's, or both.
(define binder-delta? (->* (int) bool)
  (lambda (delta) (or (= delta 1) (= delta 4) (= delta 5) (>= delta 100))))
;; What the binder at node `t` binds, which the signature says binds a value
;; (δ 1), a description (4) or both, a place (5): refused if it binds what
;; the signature does not say.
(define binder-atms (->* (fails int int) atms)
  (lambda (fail t delta)
    (let* ((d (and (not (= delta 1)) (< delta 100)))
           (desc? (tagcase (node-kids t)
                    (k-binder (n e) e)
                    (k-pvar (n) (= (kind-of (node-core t)) 12))
                    (else y (not d))))
           (one (lambda ((e bool))
                  (tagcase (node-kids t) (k-pvar (n) (atm-var n e 0)) (else y (atm-lit t e))))))
      (begin
        (if (eq? desc? d)
            #u
            (fail-at fail (string-append "the signature says a " (if d "description's" "value's")
                                         " binder is here")
                     (node-syn t)))
        (if (= delta 5) (list (one #t) (one #f)) (list (one d)))))))
(define env-in-rib (->* (fails syn) unit)
  (lambda (fail s) (fail-at fail "a ribcage (`env`) in a rib: write it `(at ℓ)` in a `cage`" s)))
;; The rib node `t` exports, its addresses read at `s`'s place, as the
;; import's are: a form's, its operands' (a definition's); none, a use of
;; a macro that makes definitions, which the template sees none of.
(define exported-rib (->* (fails int syn syn) atms)
  (lambda (fail t ts s)
    (let ((e (node-export (exporter t))))
      (if (null? e)
          (if (form-node? t)
              (the atms nil)
              (begin (fail-at fail (string-append "the signature says what is here exports a rib, "
                                                  "and it exports none")
                              ts)
                     (the atms nil)))
          (tagcase (extract (car e) 1)
            (bind-rib (es) (gathered t (rib fail es (extract (car e) 2) s)))
            (bind-direct (as) as)
            (else y (begin (fail-at fail (string-append "the signature says what is here exports "
                                                        "a rib, and it exports none")
                                    ts)
                           (the atms nil))))))))
(define levels-of (->* (fails int syn) levels)
  (lambda (fail t s)
    (tagcase (node-kids t)
      ;; Of a type that exports nothing (its members' alike, narrowed):
      ;; nothing; else what it gives.
      (k-pvar (n) (if (exports-nothing? t) nil (list (lv-cage n))))
      ;; A ribcage's list by ellipsis: what each element exports.
      (k-seq (x)
        (gathered-levels t (if (and (cage-seq? t) (null? (node-export t)))
                               (levels-of fail x s)
                               (exported-levels fail t s))))
      (else y (exported-levels fail t s)))))
(define exported-levels (->* (fails int syn) levels)
  (lambda (fail t s)
    (let ((e (node-export (exporter t))))
      (cond ((not (null? e)) (evaluate fail (extract (car e) 1) (extract (car e) 2) s))
            ((form-node? t) (the levels nil))
            (else
             (begin (fail-at fail (string-append "the signature says what is here exports a "
                                                 "ribcage, and it exports none")
                             (node-syn t))
                    (the levels nil)))))))
;; Atoms `as` node `t` exports: if `t` is a list by ellipsis, what its
;; elements export, every repetition's (`macros.rs`'s `gathered`).
(define gathered (->* (int atms) atms)
  (lambda (t as)
    (tagcase (node-kids t)
      (k-seq (x)
        (let ((e (node-export t)))
          (if (or (null? e) (= (extract (car e) 2) x)) (gathered-each as) as)))
      (else y as))))
(define gathered-each (->* (atms) atms)
  (lambda (as)
    (if (null? as)
        nil
        (cons (tagcase (car as) (atm-var (n d g) (atm-var n d (+ g 1))) (else y (car as)))
              (gathered-each (cdr as))))))
(define gathered-levels (->* (int levels) levels)
  (lambda (t ls)
    (if (null? ls)
        nil
        (cons (tagcase (car ls)
                (lv-rib (as) (lv-rib (gathered t as)))
                (lv-earlier (as) (lv-earlier (gathered t as)))
                (else y (car ls)))
              (gathered-levels t (cdr ls))))))
;; The node whose export is what node `t` exports: a form's operands' (a
;; definition's), else its own.
(define exporter (->* (int) int)
  (lambda (t) (tagcase (node-kids t) (k-form (x) x) (else y t))))
(define form-node? (->* (int) bool)
  (lambda (t) (tagcase (node-kids t) (k-form (x) #t) (else y #f))))
;; The node at `a` from `root`.
(define nav (->* (fails int addr syn) int)
  (lambda (fail root a s)
    (if (null? a)
        root
        (tagcase (node-kids root)
          (k-pair (x y) (nav fail (if (car a) x y) (cdr a) s))
          (k-pvar (n)
            (begin (fail-at fail (string-append "an address into pattern variable `"
                                                (symbol->string n) "`: the prototype names a part "
                                                "only where the pattern names it")
                            s)
                   root))
          (else y (begin (fail-at fail "an address to no part" s) root))))))

;; Pattern variable `n`, of `info`, placed in the template where type
;; `want` is, in environment `env`: Herman's rules. `ps`, the pattern's.
(define placed (->* (fails symbol pinfo sty levels syn pvars) unit)
  (lambda (fail n info want env s ps)
    (let* ((name (symbol->string n)) (have (extract info 1)) (kh (kind-of have))
           (kw (kind-of (unfold want)))
           (said (lambda ((why string)) (fail-at fail (string-append "`" name "` " why) s)))
           (simple? (lambda ((k int)) (simple-kind? k))))
      (cond
        ((or (and (= kh 1) (= kw 1)) (and (= kh 12) (= kw 12))) #u)
        ;; A pattern's binder referred to, a value's or a description's: in
        ;; its scope, and where no other of the pattern's binders of its
        ;; namespace may shadow it (the shadow restriction).
        ((and (or (= kh 1) (= kh 12)) (or (= kw 0) (= kw 2) (and (= kh 12) (= kw 4))))
         (let* ((d (= kw 4)) (i (rib-binding n d env 0)))
           (cond ((< i 0) (said "is referred to where the template does not bind it"))
                 ((tagcase (nth-level env i) (lv-earlier (as) #t) (else y #f))
                  (said repeats-said))
                 ((shadowing? env i ps d)
                  (said (string-append "is referred to where another of the pattern's binders "
                                       "may shadow it (Herman's shadow restriction): a use "
                                       "giving both one name would change what it refers to")))
                 (else #u))))
        ;; An untyped part where a lambda is wanted: it promises nothing, and
        ;; its uses' expansions are checked; a typed hole says it is a lambda
        ;; (`typed-macros.md`, "Typed holes": two tiers).
        ((and (= kh 0) (= kw 10) (not (null? (extract info 4))))
         (said (string-append "is placed where a lambda is wanted: a typed hole there is a "
                              "lambda, `(lambda #:type T)`")))
        ((or (and (= kh 3) (= kw 3)) (and (= kh 4) (= kw 4)) (and (= kh 5) (= kw 5))
             (and (= kh 13) (= kw 13)))
         #u)
        ;; A literal where one of its kind is, or a datum: a `oneof` of
        ;; literals, `()` and lists of them too.
        ((and (or (= kh 17) (= kw 3)) (sub? have want nil)) #u)
        (else
         ;; In a macro the template defines, whose own check is the defined
         ;; macro's, where it is defined.
         (let ((fits (cond ((= kw 16) #t)
                           ((and (= kh 0) (= kw 0)) #t)
                           ((and (= kh 10) (or (= kw 10) (= kw 0))) #t)
                           ((and (= kh 0) (= kw 10)) #t)
                           ((and (= kh 2) (or (= kw 0) (= kw 2))) #t)
                           ((or (simple? kh) (simple? kw)) #f)
                           (else (sub? have want nil)))))
           (cond ((not fits)
                  (said "is placed where its syntax type is not one the form takes there"))
                 ((not (levels=? (normal env) (normal (extract info 2))))
                  (said (string-append "is placed in " (scope-said env)
                                       ", but its signature says it is in "
                                       (scope-said (extract info 2)))))
                 (else #u))))))))
;; Environment `env` as a refusal says it (Heist's should-work note, entry 2): its levels outermost
;; first, each by the pattern's binders it holds, `x`, `(x ...)` every repetition's, a rib's in the
;; order of their names (`macros.rs`'s `scope_said`).
(define scope-said (->* (levels) string)
  (lambda (env)
    (let ((ls (levels-said (reverse (normal env)))))
      (if (null? ls)
          "no scope of the pattern's binders"
          (string-append "the scope of " (car ls) (inside-said (cdr ls)))))))
(define inside-said (->* ((listof string acyclic)) string)
  (lambda (ls)
    (if (null? ls) "" (string-append ", and inside that of " (car ls) (inside-said (cdr ls))))))
(define levels-said (->* (levels) (listof string acyclic))
  (lambda (ls)
    (if (null? ls)
        nil
        (let ((rest (levels-said (cdr ls))))
          (tagcase (car ls)
            (lv-rib (as) (cons (atms-said as) rest))
            (lv-earlier (as)
              (cons (string-append "the earlier repetitions' " (atms-said as)) rest))
            (lv-cage (n) (cons (string-append "what `" (symbol->string n) "` gives") rest))
            (lv-shape (m) rest))))))
(define atms-said (->* (atms) string)
  (lambda (as) (and-joined (sorted-strings (atm-names as) nil))))
(define atm-names (->* (atms) (listof string acyclic))
  (lambda (as)
    (if (null? as)
        nil
        (let ((rest (atm-names (cdr as))))
          (tagcase (car as)
            ;; Gathered by `k` lists, `((x ...) ...)`; a description's binder
            ;; said so.
            (atm-var (n d k)
              (let ((s (string-append "`" (with-lists (symbol->string n) k) "`")))
                (cons (if d (string-append s ", a description") s) rest)))
            (atm-rib-of (n) (cons (string-append "`(" (symbol->string n) " ...)`") rest))
            (atm-lit (t d) rest))))))
(define with-lists (->* (string int) string)
  (lambda (s k) (if (<= k 0) s (with-lists (string-append "(" s " ...)") (- k 1)))))
(define and-joined (->* ((listof string acyclic)) string)
  (lambda (ss)
    (cond ((null? ss) "")
          ((null? (cdr ss)) (car ss))
          (else (string-append (car ss) " and " (and-joined (cdr ss)))))))
;; The first level of `env`, from `i`, whose rib binds pattern variable `n`; -1 if none.
(define rib-binding (->* (symbol bool levels int) int)
  (lambda (n d env i)
    (cond ((null? env) -1)
          ((tagcase (car env)
             (lv-rib (as) (named-in? n d as))
             (lv-earlier (as) (named-in? n d as))
             (else y #f))
           i)
          (else (rib-binding n d (cdr env) (+ i 1))))))
;; Whether `as` binds pattern variable `n` (a description's if `d`), by its
;; name: a reference finds its binder whichever repetitions are gathered.
(define named-in? (->* (symbol bool atms) bool)
  (lambda (n d as)
    (and (not (null? as))
         (or (tagcase (car as) (atm-var (m e g) (and (symbol=? n m) (eq? d e))) (else y #f))
             (named-in? n d (cdr as))))))
(define nth-level (->* (levels int) level)
  (lambda (env i) (if (= i 0) (car env) (nth-level (cdr env) (- i 1)))))
;; Why a name bound by a repeated part (an element of a ribcage's list, a
;; parameter named) is refused where that part refers to it.
(define repeats-said string
  (string-append "is bound by the repetitions before this one, which its name does not tell "
                 "apart: a repeated part refers to no binder it repeats in its own scope"))
;; The template's binder of `n` in `env`, innermost first, in a
;; description's namespace if `d`, else a value's: its node, in a list of
;; one; refused, at `s`, if the repetitions before an element bind it.
(define binder-of (->* (fails symbol bool levels syn) (listof int acyclic))
  (lambda (fail n d env s)
    (if (null? env)
        nil
        (tagcase (car env)
          (lv-rib (as)
            (let ((here (lit-binding n d as)))
              (if (null? here) (binder-of fail n d (cdr env) s) here)))
          (lv-earlier (as)
            (if (null? (lit-binding n d as))
                (binder-of fail n d (cdr env) s)
                (begin (fail-at fail (string-append "`" (symbol->string n) "` " repeats-said) s)
                       nil)))
          (else y (binder-of fail n d (cdr env) s))))))
(define lit-binding (->* (symbol bool atms) (listof int acyclic))
  (lambda (n d as)
    (if (null? as)
        nil
        (let ((rest (lit-binding n d (cdr as))))
          (tagcase (car as)
            (atm-lit (t e)
              (tagcase (node-kids t)
                (k-binder (m f) (if (and (symbol=? m n) (eq? e d)) (list t) rest))
                (else y rest)))
            (else y rest))))))
;; Whether a level of `env` before the `i`th is a ribcage, or a rib with one
;; of the pattern's binders of a description's namespace if `d`, else a
;; value's: a value's binder never shadows a description's.
(define shadowing? (->* (levels int pvars bool) bool)
  (lambda (env i ps d)
    (and (> i 0)
         (or (tagcase (car env)
               (lv-cage (n) #t)
               (lv-rib (as) (any-pattern-atom? as ps d))
               (lv-earlier (as) (any-pattern-atom? as ps d))
               (lv-shape (m) #f))
             (shadowing? (cdr env) (- i 1) ps d)))))
(define any-pattern-atom? (->* (atms pvars bool) bool)
  (lambda (as ps d)
    (and (not (null? as))
         (or (tagcase (car as)
               (atm-lit (t e) #f)
               (atm-var (m e g) (eq? e d))
               (else y #t))
             (any-pattern-atom? (cdr as) ps d)))))
(define atm=? (->* (atm atm) bool)
  (lambda (a b)
    (tagcase a
      (atm-var (n d g)
        (tagcase b (atm-var (m e h) (and (symbol=? n m) (eq? d e) (= g h))) (else y #f)))
      (atm-rib-of (n) (tagcase b (atm-rib-of (m) (symbol=? n m)) (else y #f)))
      (atm-lit (t d) (tagcase b (atm-lit (u e) (and (= t u) (eq? d e))) (else y #f))))))
(define atm-in? (->* (atm atms) bool)
  (lambda (a as) (and (not (null? as)) (or (atm=? a (car as)) (atm-in? a (cdr as))))))
;; An environment as compared: the template's own binders left out (made
;; fresh, they bind nothing a use wrote), empty ribs gone.
(define normal (->* (levels) levels)
  (lambda (env)
    (if (null? env)
        nil
        (tagcase (car env)
          (lv-rib (as)
            (let ((kept (pattern-atoms as)))
              (if (null? kept) (normal (cdr env)) (cons (lv-rib kept) (normal (cdr env))))))
          (lv-earlier (as)
            (let ((kept (pattern-atoms as)))
              (if (null? kept) (normal (cdr env)) (cons (lv-earlier kept) (normal (cdr env))))))
          (lv-cage (n) (cons (car env) (normal (cdr env))))
          (lv-shape (m) (normal (cdr env)))))))
(define pattern-atoms (->* (atms) atms)
  (lambda (as)
    (cond ((null? as) nil)
          ((tagcase (car as) (atm-lit (t d) #t) (else y #f)) (pattern-atoms (cdr as)))
          (else (cons (car as) (pattern-atoms (cdr as)))))))
;; Whether two environments are the same, each rib's atoms in any order.
(define levels=? (->* (levels levels) bool)
  (lambda (xs ys)
    (if (null? xs)
        (null? ys)
        (and (not (null? ys))
             (tagcase (car xs)
               (lv-rib (as) (tagcase (car ys) (lv-rib (bs) (same-atoms? as bs)) (else y #f)))
               (lv-earlier (as)
                 (tagcase (car ys) (lv-earlier (bs) (same-atoms? as bs)) (else y #f)))
               (lv-cage (n) (tagcase (car ys) (lv-cage (m) (symbol=? n m)) (else y #f)))
               (lv-shape (n) (tagcase (car ys) (lv-shape (m) (= n m)) (else y #f))))
             (levels=? (cdr xs) (cdr ys))))))
(define same-atoms? (->* (atms atms) bool)
  (lambda (as bs)
    (if (null? as)
        (null? bs)
        (let ((rest (without (car as) bs)))
          (and (= (len-atms rest) (- (len-atms bs) 1)) (same-atoms? (cdr as) rest))))))
(define without (->* (atm atms) atms)
  (lambda (a bs)
    (cond ((null? bs) nil)
          ((atm=? a (car bs)) (cdr bs))
          (else (cons (car bs) (without a (cdr bs)))))))
(define len-atms (->* (atms) int)
  (lambda (as) (if (null? as) 0 (+ 1 (len-atms (cdr as))))))

;;; ------------------------------------------------------------ heads read by scope

;; Template `template`, of type `made`, aligned and walked, each pending list
;; read by its scope, to a fixed point (`typed-macros.md`, "Decided: a
;; template's heads read by their scope, to a fixed point"; `clause`'s): its
;; root, what the walk found, and each pending list's reading (`heads-read`).
;; Each macro reading kept (`heads`); one an application may become a macro
;; in a later round, never the other way: refused.
(define-type head-reading (tupleof int (listof int acyclic) (listof int acyclic)))
(define-type head-readings (listof head-reading acyclic))
(define aligned-heads (->* (fails pvars sty syn) (tupleof int found head-readings))
  (lambda (fail ps made template)
    (let* ((root (begin (nodes-reset!) (align fail 1 ps made template -1 nil)))
           (found (walk fail root env-empty #f 0))
           (read (if (null? (get pending)) (the head-readings nil) (heads-read fail found)))
           (new (new-heads fail read)))
      (if (null? new)
          (begin (template-words-said fail) (tuple root found read))
          (begin (set heads (append (get heads) new)) (aligned-heads fail ps made template))))))
;; A kernel's word, a macro's name or a trailmark the template binds and
;; writes where a form or macro reads it by name: read by its spelling, not
;; as its binder, so refused (`macros.rs`'s `clause`, `TODO.md` §341, 2).
(define template-words-said (->* (fails) unit)
  (lambda (fail)
    (let ((ws (bound-words 0 (get nnodes) nil)))
      (if (null? ws) #u (words-read-said fail ws 0 (get nnodes))))))
(define bound-words (->* (int int names) names)
  (lambda (i n out)
    (if (>= i n)
        out
        (bound-words (+ i 1) n (tagcase (node-kids i)
                                 (k-binder (w d) (if (or d (not (spelt-word? w))) out (cons w out)))
                                 (else y out))))))
(define words-read-said (->* (fails names int int) unit)
  (lambda (fail ws i n)
    (cond ((>= i n) #u)
          ((null? (word-read-at i ws)) (words-read-said fail ws (+ i 1) n))
          (else (let ((w (symbol->string (car (word-read-at i ws)))))
                  (fail-at fail (string-append "this template binds `" w "` and writes it where a "
                                               "form or a macro reads it by its name, which a "
                                               "template reads by its spelling, not as its "
                                               "binder: rename the binder") (node-syn i)))))))
(define word-read-at (->* (int names) names)
  (lambda (i ws)
    (let ((one (lambda ((n symbol)) (if (name-in? n ws) (list n) (the names nil)))))
      (tagcase (node-core i)
        (s-expr () (head-word (node-syn i) one)) (s-defn () (head-word (node-syn i) one))
        (s-literal (n) (one n)) (s-mark (n k) (one n)) (else y nil)))))
(define head-word (->* (syn (subr pure (symbol) names)) names)
  (lambda (s one)
    (let ((p (split s)))
      (if (and (not (null? p)) (syn-symbol? (car p))) (one (syn-symbol (car p))) nil))))
(define spelt-word? (->* (symbol) bool)
  (lambda (w) (or (reserved-sym? w) (macro? w) (> (mark-now w) 0))))
;; The macro readings of `rs` not yet kept, each by its list's place; a
;; reading kept that is now another, refused.
(define new-heads (->* (fails head-readings) (listof (tupleof int int int) acyclic))
  (lambda (fail rs)
    (if (null? rs)
        nil
        (let* ((s (node-syn (extract (car rs) 1))) (was (head-read s)) (now (extract (car rs) 2))
               (said (lambda ((r (listof int acyclic)))
                       (if (null? r)
                           "an application"
                           "a use of the macro a use before it defines")))
               (rest (new-heads fail (cdr rs))))
          (cond ((and (null? was) (null? now)) rest)
                ((null? was) (cons (tuple (syn-start s) (syn-end s) (car now)) rest))
                ((and (not (null? now)) (= (car was) (car now))) rest)
                (else
                 (begin (fail-at fail (string-append "this template's scopes have no one reading: `"
                                                     (show-syn s) "`, headed by `"
                                                     (symbol->string (syn-symbol (car (split s))))
                                                     "`, is read as " (said was) " and then as "
                                                     (said now))
                                 s)
                        rest)))))))
;; How each pending list is read by the scopes the walk found, `fs`
;; (`Aligner::heads_read`), the first found first: a use of a macro if its
;; head's innermost binder is what a `(macro σ made)` entry binds, a pattern
;; variable or a template's binder at that part of a use (its δ, in a list
;; of one); else an application (none). Each with its node, and its
;; binder, if a template's, in a list of one.
(define heads-read (->* (fails found) head-readings)
  (lambda (fail fs)
    (let ((sx (syntax-binders fail 0 (get nnodes) nil)))
      (readings-of fail (reverse (get pending)) fs sx))))
(define-type syntax-binder (tupleof bool symbol int int))
(define syntax-binders (->* (fails int int (listof syntax-binder acyclic))
                            (listof syntax-binder acyclic))
  (lambda (fail i n out)
    (if (= i n)
        out
        (syntax-binders fail (+ i 1) n
          (let ((ex (node-export i)))
            (if (null? ex)
                out
                (tagcase (extract (car ex) 1)
                  (bind-rib (es) (syntax-entries fail es (extract (car ex) 2) (node-syn i) out))
                  (else y out))))))))
(define syntax-entries (->* (fails entries int syn (listof syntax-binder acyclic))
                            (listof syntax-binder acyclic))
  (lambda (fail es root s out)
    (if (null? es)
        out
        (let ((d (extract (car es) 2)) (rest (syntax-entries fail (cdr es) root s out)))
          (if (< d 100)
              rest
              (let ((t (nav fail root (extract (car es) 1) s)))
                (tagcase (node-kids t)
                  (k-pvar (m) (cons (tuple #t m 0 d) rest))
                  (k-binder (m e) (if e rest (cons (tuple #f m t d) rest)))
                  (else y rest))))))))
(define readings-of (->* (fails (listof (tupleof int bool) acyclic) found
                           (listof syntax-binder acyclic))
                       head-readings)
  (lambda (fail ps fs sx)
    (if (null? ps)
        nil
        (let* ((at (extract (car ps) 1))
               (h (syn-symbol (car (split (node-syn at)))))
               (env (found-env at fs))
               (r (head-binder h (env-levels env) sx)))
          (cons (tuple at (extract r 1) (extract r 2)) (readings-of fail (cdr ps) fs sx))))))
(define found-env (->* (int found) env)
  (lambda (at fs)
    (cond ((null? fs) env-empty) ((= at (extract (car fs) 1)) (extract (car fs) 2))
          (else (found-env at (cdr fs))))))
;; Head `h`'s innermost binder in `ls`: its reading, and its node if a template's binder.
(define head-binder (->* (symbol levels (listof syntax-binder acyclic))
                         (tupleof (listof int acyclic) (listof int acyclic)))
  (lambda (h ls sx)
    (if (null? ls)
        (tuple (the (listof int acyclic) nil) (the (listof int acyclic) nil))
        (let ((as (tagcase (car ls) (lv-rib (as) as) (lv-earlier (as) as) (else y nil))))
          (let ((r (atoms-binder h as sx)))
            (if (null? r) (head-binder h (cdr ls) sx) (car r)))))))
(define atoms-binder (->* (symbol atms (listof syntax-binder acyclic))
                          (listof (tupleof (listof int acyclic) (listof int acyclic)) acyclic))
  (lambda (h as sx)
    (if (null? as)
        nil
        (tagcase (car as)
          (atm-var (m d g)
            (if (and (symbol=? m h) (not d))
                (list (tuple (syntax-of-pvar h sx) (the (listof int acyclic) nil)))
                (atoms-binder h (cdr as) sx)))
          (atm-lit (b d)
            (tagcase (node-kids b)
              (k-binder (m e)
                (if (and (symbol=? m h) (not d))
                    (list (tuple (syntax-of-node b sx) (list b)))
                    (atoms-binder h (cdr as) sx)))
              (else y (atoms-binder h (cdr as) sx))))
          (else y (atoms-binder h (cdr as) sx))))))
(define syntax-of-pvar (->* (symbol (listof syntax-binder acyclic)) (listof int acyclic))
  (lambda (n sx)
    (cond ((null? sx) nil)
          ((and (extract (car sx) 1) (symbol=? n (extract (car sx) 2))) (list (extract (car sx) 4)))
          (else (syntax-of-pvar n (cdr sx))))))
(define syntax-of-node (->* (int (listof syntax-binder acyclic)) (listof int acyclic))
  (lambda (b sx)
    (cond ((null? sx) nil)
          ((and (not (extract (car sx) 1)) (= b (extract (car sx) 3))) (list (extract (car sx) 4)))
          (else (syntax-of-node b (cdr sx))))))

;;; ------------------------------------------------------------ a program read by its scopes

;; Program form `s`, of syntax type `core`, aligned and walked, each list a macro's name heads read
;; by its scope (`macros.rs`'s `Aligner::program`, `TODO.md` §295): an application where the program
;; wrote its head (a template's is its macro, by hygiene), it makes no description, and a binder
;; around it binds the name, or `bound` has it (the macros' names bound around `s`); else a use,
;; whole if `whole` (where a form is expanded), else by its signature. Read to a fixed point: each
;; list read otherwise than it is now, with none such around it, read anew, as what binds a head is
;; read by the lists around it alone; so each round settles one for good, and it ends. Its root,
;; what the walk found, and each such list's node, whether it is read an application, and its
;; environment.
(define-type heads-read (listof (tupleof int bool env) acyclic))
(define program-scoped (->* (fails sty syn bool names) (tupleof int found heads-read))
  (lambda (fail core s whole bound0)
    ;; The words its top level defines, bound around it (`top-words`).
    (let ((bound (append (get top-words) bound0)))
      (begin (set scoped-apps nil) (set scoped-given nil) (set scoped-whole whole)
             (set scoped-words (scoped-words-of s bound))
             (program-scoped-from fail core s bound)))))
;; The kernel's words (`reserved-sym?`) `s` may both bind and write at a
;; list's head, two places: each written in it twice at least, anywhere,
;; quoted data too; or bound around it, of `bound`, and written in it
;; (`macros.rs`'s `words_written`, `Scoped::words`; `TODO.md` §341).
(define scoped-words-of (->* (syn names) names)
  (lambda (s bound)
    (let ((w (written-twice s (tuple nil nil))))
      (reserved-onto bound (extract w 1) (with-words-on s (extract w 2))))))
;; The kernel's words written in `s`, once at least.
(define words-in (->* (syn) names)
  (lambda (s) (append (extract (written-twice s (tuple nil nil)) 1) (standards-in s nil))))

;; The kernel's words in `s` onto `acc`: those seen, and those seen twice.
(define written-twice (->* (syn (tupleof names names)) (tupleof names names))
  (lambda (s acc)
    (tagcase s
      (lst (items d a b x) (twice-each items acc))
      (dotted (items t d a b x) (written-twice t (twice-each items acc)))
      (vec (items d a b x) acc)
      (atom (d a b x)
        (if (and (syn-symbol? s) (or (reserved-sym? (syn-symbol s)) (std-alias? (syn-symbol s))))
            (let ((n (syn-symbol s)) (seen (extract acc 1)) (twice (extract acc 2)))
              (cond ((name-in? n twice) acc)
                    ((name-in? n seen) (tuple seen (cons n twice)))
                    (else (tuple (cons n seen) twice))))
            acc)))))
;; Whether `n` is an alias of a word a kernel's form reads, `else`
;; (`macros-words.fx`'s `alias-mark?`).
(define std-alias? (->* (symbol) bool)
  (lambda (n) (let ((m (mark-now n))) (and (> m 0) (< m 3) (not (reserved-sym? n))))))
(define twice-each (->* (syns-a (tupleof names names)) (tupleof names names))
  (lambda (xs acc) (if (null? xs) acc (twice-each (cdr xs) (written-twice (car xs) acc)))))
(define program-scoped-from (->* (fails sty syn names) (tupleof int found heads-read))
  (lambda (fail core s bound)
    (let* ((root (begin (nodes-reset!) (set unplaced nil) (set program-walk #t) (set scoped-on #t)
                        (align fail 3 (the pvars nil) core s -1 nil)))
           (found (walk fail root env-empty #f 0))
           (read (begin (set program-walk #f) (set scoped-on #f) (heads-bound found bound nil)))
           (changed (heads-changed read nil)) (given (given-changed read nil))
           (all (append (given-paths given) changed)))
      (if (null? all)
          (tuple root found read)
          (begin (set scoped-apps (apps-toggled changed all (get scoped-apps)))
                 (set scoped-given (given-toggled given all (get scoped-given)))
                 (program-scoped-from fail core s bound))))))
;; The name the expander has the macro `h` heading the list at `at`, in
;; `env`, by: one a module opened there gives, nothing nearer binding `h`,
;; in a list of one (`macros.rs`'s `heads_bound`; `TODO.md` §341, 5, C).
(define given-at (->* (int env) names)
  (lambda (at env)
    (let ((hd (node-head at)))
      (if (and (syn-symbol? hd) (program-wrote? hd) (given-macro-name? (syn-symbol hd))
               (syn-symbol? (car (split (node-syn at))))
               (symbol=? (syn-symbol hd) (syn-symbol (car (split (node-syn at))))))
          ;; One whose definition was refused, none: its load says why.
          (let ((g (given-macro-at (syn-symbol hd) at env)))
            (if (or (null? g) (macro? (car g))) g nil))
          nil))))
;; `n`'s at the list at `at`, in `env`: a `module`'s around it whose items bind no `n`, by the name
;; its items have it by (`macros.rs`'s `Withs::module_scopes`); else as `given-macro`.
(define given-macro-at (->* (symbol int env) names)
  (lambda (n at env)
    (let ((q (scope-giving n at env))) (if (null? q) (given-macro n env 0) q))))
(define scope-giving (->* (symbol int env) names)
  (lambda (n at env)
    (let ((qs (scopes-defining n (scopes-around (node-syn at)))))
      (if (or (null? qs) (bound-within? n env (car qs) 0)) nil (macro-by n (extract (car qs) 3))))))
(define-type scope (tupleof int int (listof (tupleof symbol symbol) acyclic)))
(define scopes-defining (->* (symbol (listof scope acyclic)) (listof scope acyclic))
  (lambda (n qs)
    (cond ((null? qs) nil)
          ((not (null? (macro-by n (extract (car qs) 3)))) (list (car qs)))
          (else (scopes-defining n (cdr qs))))))
;; Whether `env` binds `n` in scope `q`'s form: a binder there, or a module opened there that gives
;; `n` (`macros.rs`'s `bound_within`).
(define bound-within? (->* (symbol env scope int) bool)
  (lambda (n env q from)
    (let ((l (env-lookup env n #f from binder-name)))
      (case (extract l 1)
        ((0) (or (within? (node-syn (extract l 2)) q) (bound-within? n env q (extract l 3))))
        ((1) (let ((m (node-syn (extract l 2))))
               (or (and (within? m q) (or (gives-at? m n) (not (null? (gives-macro-at m n)))))
                   (bound-within? n env q (extract l 3)))))
        (else #f)))))
(define within? (->* (syn scope) bool)
  (lambda (s q) (and (<= (extract q 1) (syn-start s)) (<= (syn-end s) (extract q 2)))))
;; The module's expression `n`, a macro, is given by in `env`, as `given-macro` finds it; or as
;; those opened around the form give it (`opened-around`); none if a module's items give it.
(define given-opened (->* (symbol env int) (listof opened acyclic))
  (lambda (n env from)
    (let ((l (env-lookup env n #f from binder-name)))
      (case (extract l 1)
        ((0) nil)
        ((1) (let ((m (node-syn (extract l 2))))
               (cond ((not (null? (gives-macro-at m n))) (list (opened-of m)))
                     ((gives-at? m n) nil)
                     (else (given-opened n env (extract l 3))))))
        (else (opened-by n (get opened-around)))))))
;; Of `g`, the macros given at the list at `at`, each a module opened there gives, with its
;; expression (`opened_at`).
(define openeds-at (->* (int env (listof (tupleof symbol symbol) acyclic)) openeds)
  (lambda (at env g)
    (if (null? g)
        nil
        (let ((n (extract (car g) 1)))
          (if (null? (scope-giving n at env))
              (let ((o (given-opened n env 0)))
                (if (null? o)
                    (openeds-at at env (cdr g))
                    (cons (tuple n (car o)) (openeds-at at env (cdr g)))))
              (openeds-at at env (cdr g)))))))
;; `n`'s, as a module opened in `env` from its `from`th group on gives it;
;; else as those opened around the form give it (`given-around`).
(define given-macro (->* (symbol env int) names)
  (lambda (n env from)
    (let ((l (env-lookup env n #f from binder-name)))
      (case (extract l 1)
        ((0) nil)
        ((1) (let ((m (gives-macro-at (node-syn (extract l 2)) n)))
               (cond ((not (null? m)) m)
                     ((gives-at? (node-syn (extract l 2)) n) nil)
                     (else (given-macro n env (extract l 3))))))
        (else (macro-by n (get given-around)))))))
;; The lists of `rs` read otherwise than now as a module's macro's uses,
;; each with the name it is now read by, if any.
(define given-changed (->* (heads-read (listof (tupleof addr names) acyclic))
                           (listof (tupleof addr names) acyclic))
  (lambda (rs out)
    (if (null? rs)
        out
        (let* ((at (extract (car rs) 1)) (p (node-path at))
               (g (given-at at (extract (car rs) 3))) (now (given-path p (get scoped-given))))
          (given-changed (cdr rs)
                         (if (or (and (null? g) (null? now))
                                 (and (not (null? g)) (not (null? now))
                                      (symbol=? (car g) (car now))))
                             out
                             (cons (tuple p g) out)))))))
;; Each pending list the walk found, `fs`: its node, whether its head is
;; bound around it, and its environment.
(define heads-bound (->* (found names heads-read) heads-read)
  (lambda (fs bound out)
    (if (null? fs)
        out
        (heads-bound (cdr fs) bound
                     (let ((at (extract (car fs) 1)) (env (extract (car fs) 2)))
                       (if (pending-node? at)
                           (cons (tuple at (head-bound? at env bound) env) out)
                           out))))))
(define head-bound? (->* (int env names) bool)
  (lambda (at env bound)
    (let* ((hd (node-head at)) (h (syn-symbol hd)))
      (and (program-wrote? hd) (not (makes-desc? h))
           (or (name-in? h bound) (bound-in? h env 0))))))
;; Whether the program wrote `s`, no expansion: of none, and at a text's
;; place, not at a key the FX-26 expander gives a template's part (from
;; `macros-procedural.fx`'s `source-base`) nor a provenance's id, as a part
;; the Rust expander made is handed over (`provenance.rs`'s `SOURCE_KEYS`).
(define program-wrote? (->* (syn) bool)
  (lambda (s) (and (= (syn-expansion s) 0) (< (syn-start s) 1125899906842624))))
;; Whether value `n` is bound in `env` from its `from`th group on: by a binder, or a module's
;; names that give it (`gives-at?`).
(define bound-in? (->* (symbol env int) bool)
  (lambda (n env from)
    (let ((l (env-lookup env n #f from binder-name)))
      (case (extract l 1)
        ((0) #t)
        ((1) (or (gives-at? (node-syn (extract l 2)) n) (bound-in? n env (extract l 3))))
        (else #f)))))
;; The paths of the lists of `rs` read otherwise than they are now.
(define heads-changed (->* (heads-read (listof addr acyclic)) (listof addr acyclic))
  (lambda (rs out)
    (cond ((null? rs) out)
          ((eq? (extract (car rs) 2) (addr-in? (node-path (extract (car rs) 1)) (get scoped-apps)))
           (heads-changed (cdr rs) out))
          ;; A name only a module may give as a macro, or a use of one.
          ((let ((at (extract (car rs) 1)))
             (or (not (scoped-head? (syn-symbol (node-head at))))
                 (not (null? (given-path (node-path at) (get scoped-given))))))
           (heads-changed (cdr rs) out))
          (else (heads-changed (cdr rs) (cons (node-path (extract (car rs) 1)) out))))))
;; `apps`, each of `ps` around which none of `all` is read anew.
(define apps-toggled
  (->* ((listof addr acyclic) (listof addr acyclic) (listof addr acyclic)) (listof addr acyclic))
  (lambda (ps all apps)
    (cond ((null? ps) apps)
          ((around-any? (car ps) all) (apps-toggled (cdr ps) all apps))
          ((addr-in? (car ps) apps) (apps-toggled (cdr ps) all (addr-without (car ps) apps)))
          (else (apps-toggled (cdr ps) all (cons (car ps) apps))))))

;; The uses of macros in `s`, of type `core`, `bound` the macros' names bound around it, as the walk
;; finds them, each whole (`program-scoped`; `Macros::uses_found`): each by its place, the indices
;; of the items it is in, list by list from `s` (`index-path`), in the order they are written, with
;; the macros' names bound around it that the program wrote in it. And each path, `a::b::c`, where a
;; value or a description is named (`TODO.md` §296); none where a name is bound.
(define uses-found (->* (fails sty syn names) uses)
  (lambda (fail core s bound)
    (let ((read (extract (program-scoped fail core s #t bound) 3)))
      (uses-sorted (path-parts fail 0 (get nnodes) (uses-of read bound nil))))))
;; Each path from node `i` to `n`, onto `out`: a reference's; a binder's, refused.
(define path-parts (->* (fails int int uses) uses)
  (lambda (fail i n out)
    (if (>= i n)
        out
        (path-parts fail (+ i 1) n
                    (tagcase (node-kids i)
                      (k-ref (x d free)
                        (if (path-named? (symbol->string x))
                            (cons (tuple (index-path (node-path i)) (pt-path d)) out)
                            out))
                      (k-binder (x d)
                        (if (path-named? (symbol->string x))
                            (begin
                              (fail-at fail (string-append "`" (symbol->string x) "` is a path, "
                                                           "`module::name`, not a name that may "
                                                           "be bound")
                                       (node-syn i))
                              out)
                            out))
                      (else y out))))))
(define uses-of (->* (heads-read names uses) uses)
  (lambda (rs bound out)
    (if (null? rs)
        out
        (uses-of (cdr rs) bound
                 (let* ((at (extract (car rs) 1)) (env (extract (car rs) 3))
                        (by (given-path (node-path at) (get scoped-given)))
                        ;; And those around the form (`Withs::given_around`).
                        (g (macros-given-at at env (all-given-macros (get given-places)
                                                                     (macro-names-onto
                                                                      (get given-around) nil))))
                        (ops (openeds-at at env g)))
                   (cond ((not (null? by))
                          (cons (tuple (index-path (node-path at))
                                       (pt-use (names-ungiven (names-bound (macro-names-in
                                                                            (node-syn at) nil)
                                                                           env bound)
                                                              g)
                                               by g ops))
                                out))
                         ((word-list? at) out)
                         ;; Read as an application: `(%app name …)` (`Part::App`).
                         ((extract (car rs) 2)
                          (if (program-wrote? (node-head at))
                              (cons (tuple (index-path (node-path at)) (pt-app)) out)
                              out))
                         (else (cons (tuple (index-path (node-path at))
                                            (pt-use (names-ungiven (names-bound (macro-names-in
                                                                                 (node-syn at) nil)
                                                                                env bound)
                                                                   g)
                                                    nil g ops))
                                     out))))))))
;; Those of `ns` a module opened in `env`, or around the form, gives as a
;; macro there, nothing nearer binding it, each with its name the expander
;; has it by (`Withs::given_around`).
(define macros-given-at (->* (int env names) (listof (tupleof symbol symbol) acyclic))
  (lambda (at env ns)
    (if (null? ns)
        nil
        (let ((m (given-macro-at (car ns) at env)))
          (if (null? m)
              (macros-given-at at env (cdr ns))
              (cons (tuple (car ns) (car m)) (macros-given-at at env (cdr ns))))))))
;; The tag of `h`'s module, a `module`'s macro's used where its module is opened (kind 4), in a
;; list of one (`DefEnv::module_tag`).
(define macro-tag (->* (symbol) names)
  (lambda (h)
    (let ((m (macro-of h (get defined))))
      (if (or (null? m) (null? (extract (car m) 2)))
          nil
          (let ((e (extract (car (extract (car m) 2)) 6)))
            (if (= (extract e 1) 4) (list (extract e 5)) nil))))))
;; Whether the list at `at` is a kernel's word's, not read as an application: its form, no use.
(define word-list? (->* (int) bool)
  (lambda (at) (not (macro? (syn-symbol (node-head at))))))
;; `bound`, and those of `ns` that `env` binds.
(define names-bound (->* (names env names) names)
  (lambda (ns env bound)
    (cond ((null? ns) bound)
          ((and (not (name-in? (car ns) bound)) (bound-in? (car ns) env 0))
           (cons (car ns) (names-bound (cdr ns) env bound)))
          (else (names-bound (cdr ns) env bound)))))
;; The macros' names the program wrote in `s`, onto `out`, each once; and
;; the kernel's words its walk reads by their scopes (`scoped-head?`).
(define macro-names-in (->* (syn names) names)
  (lambda (s out)
    (tagcase s
      (lst (items d a b x) (macro-names-each items out))
      (dotted (items t d a b x) (macro-names-each items (macro-names-in t out)))
      (vec (items d a b x) out)
      (atom (d a b x)
        (if (and (syn-symbol? s) (= x 0)
                 (or (scoped-head? (syn-symbol s)) (> (mark-now (syn-symbol s)) 0))
                 (not (name-in? (syn-symbol s) out)))
            (cons (syn-symbol s) out)
            out)))))
(define macro-names-each (->* (syns-a names) names)
  (lambda (xs out) (if (null? xs) out (macro-names-each (cdr xs) (macro-names-in (car xs) out)))))
;; Whether a macro's name or a path is written in `s`, outside a quoted
;; datum.
(define names-macro? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (and (not (quoting? items)) (any-names-macro? items)))
      (dotted (items t d a b x)
        (and (not (quoting? items)) (or (any-names-macro? items) (names-macro? t))))
      (vec (items d a b x) #f)
      (atom (d a b x)
        (and (syn-symbol? s)
             (or (macro? (syn-symbol s)) (std-alias? (syn-symbol s))
                 (given-macro-name? (syn-symbol s))
                 (path-named? (symbol->string (syn-symbol s)))))))))
(define any-names-macro? (->* (syns-a) bool)
  (lambda (xs) (and (not (null? xs)) (or (names-macro? (car xs)) (any-names-macro? (cdr xs))))))
