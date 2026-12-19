;;; Typed hygienic macros, in FX-26: each typed macro's templates checked
;;; once, where it is defined (`macros.rs`'s `template_checks`;
;;; `typed-macros.md`, "Proposed: typed holes"), each template as a
;;; procedure over its holes, a hidden definition the checker checks as it
;;; checks any. On top of the expander (`macros.fx`), which it loads and
;;; gives on (`macros-module`), so that the parser's instance is one.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define macros-module ((proj (load-module "fx26:macros.fx") rs re rm rc rp)))
(define files-module (with macros-module files-module))
(import files-module aliased?)
(define align-module (with files-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst (type syn))
(import parser-module syn-start syn-end syn-symbol? syn-symbol syn-name len nth mk-list mk-symbol
        parse-tag p-ok p-err (type syns-a presult) (effect parses))
(import types-module fail-at split datum->syn kernel-sigs kernel-definitions s-pair s-import
        s-export s-nil s-literal s-mark s-union s-bvar s-dvar s-mu s-many s-typed bind-rib bind-cage
        ring-rib unfold-mu (type fails sty stys named bind entries rings))
(define nodes-module (with align-module nodes-module))
(import nodes-module earlier-saved earlier-begin! earlier-restore! sorted-strings (type strings))
(define worlds-module (with align-module worlds-module))
(import worlds-module clause-worlds member-worlds words-out exports? w-families ok? w-params
        w-result all-worlds spaced (type families said-params))
(define graph-module (with worlds-module graph-module))
(import graph-module includes?)
(import align-module defined macro-of pvar-of atm-var lv-rib
        (type macro clause clauses pvars levels atms))
(import macros-module transcribe checking list-at bound-of def-env! pattern-vars (type binds))
(define fresh-module (with macros-module fresh-module))
(import fresh-module fresh-tag)

;;; ------------------------------------------------------------ checking templates

;; The checks of macro `n`'s templates, once, where it is defined
;; (`Macros::template_checks`; `typed-macros.md`, "Proposed: typed holes"):
;; for each clause whose parts are typed, a hidden definition of the
;; template as a procedure over its holes, each hole a parameter called
;; where the template places it, `(subr E (U …) T)`, given the template's
;; binders in its scope, of the `bvar`s' types; each part left out a binder
;; of the procedure's `plambda`. Checked as any definition is.
(define template-checks (->* (fails symbol) syns-a)
  (lambda (fail n)
    ;; A trailmark has no templates.
    (let ((m (macro-of n (get defined))))
      (if (null? m) nil (checks-of fail n (car m) (extract (car m) 2))))))
(define checks-of (->* (fails symbol macro clauses) syns-a)
  (lambda (fail n m cs)
    (cond ((null? cs) nil)
          ((untyped? (extract (car cs) 4)) (checks-of fail n m (cdr cs)))
          (else (let ((c (template-check fail n m (car cs))))
                  (cons c (checks-of fail n m (cdr cs))))))))
(define untyped? (->* (pvars) bool)
  (lambda (ps) (or (null? ps) (and (null? (extract (extract (car ps) 2) 4)) (untyped? (cdr ps))))))
(define-type params (tupleof syns-a binds syns-a))
(define template-check (->* (fails symbol macro clause) syn)
  (lambda (fail n m c)
    (let* ((template (extract c 2)) (a (syn-start template)) (b (syn-end template))
           (binders (bvar-binds fail c (extract c 4) nil))
           (made (hole-params fail c (extract c 4) a b (tuple (the syns-a nil) binders
                                                              (extract m 3))))
           (body (begin (set checking #t) (def-env! 0 (extract c 6))
                        (let ((x (transcribe fail c template nil (extract made 2) 0)))
                          (begin (set checking #f) x))))
           (params (extract made 1)) (poly (extract made 3))
           (lam (mk-list (list (mk-symbol "lambda" a b) (list-at a b 0 params nil) body) a b))
           (proc (if (null? poly)
                     lam
                     (mk-list (list (mk-symbol "plambda" a b) (mk-list poly a b) lam) a b)))
           (hidden (fresh-symbol (string-append "%template:" (symbol->string n) ":"))))
      (mk-list (list (mk-symbol "define" a b) (atom hidden a b 0) proc) a b))))
;; A name made fresh: `prefix` and the count.
(define fresh-symbol (->* (string) symbol)
  (lambda (prefix)
    (string->symbol (string-append prefix (fresh-tag)))))
;; Where pattern variable `n` is in clause `c`'s pattern (else the pattern).
(define pattern-place (->* (clause symbol) syn)
  (lambda (c n)
    (let ((found (symbol-in (extract c 1) n))) (if (null? found) (extract c 1) (car found)))))
(define symbol-in (->* (syn symbol) syns-a)
  (lambda (s n)
    (cond ((syn-symbol? s) (if (symbol=? (syn-symbol s) n) (list s) nil))
          ((null? (split s)) nil)
          (else (let ((first (symbol-in (car (split s)) n)))
                  (if (null? first) (symbol-in (nth (split s) 1) n) first))))))
;; Each binder of the clause a fresh name, for the holes in its scope to be
;; given; any part but an `expr` or a `bvar`, refused.
(define bvar-binds (->* (fails clause pvars binds) binds)
  (lambda (fail c ps out)
    (if (null? ps)
        out
        (let* ((n (extract (car ps) 1))
               (k ((with types-module kind-of) (extract (extract (car ps) 2) 1))))
          (cond ((or (= k 0) (= k 10)) (bvar-binds fail c (cdr ps) out))
                ((= k 1)
                 (let ((f (fresh-symbol (string-append "%" (symbol->string n) ":"))))
                   (bvar-binds fail c (cdr ps)
                               (append out (the binds (list (tuple n (mk-symbol (symbol->string f)
                                                                                0 0))))))))
                (else
                 (begin
                   (fail-at fail (string-append "`" (symbol->string n) "` is not an `expr`, a "
                                                "`lambda` or a `bvar`: a macro whose parts are "
                                                "typed is checked once, of those alone, not yet")
                            (pattern-place c n))
                   out)))))))
;; Each hole's parameter, and its call bound to it, onto `acc`: its
;; parameters, the bindings, the `plambda`'s binders.
(define hole-params (->* (fails clause pvars int int params) params)
  (lambda (fail c ps a b acc)
    (if (null? ps)
        acc
        (let* ((n (extract (car ps) 1)) (info (extract (car ps) 2)) (h (extract info 4))
               (shown (symbol->string n)) (k ((with types-module kind-of) (extract info 1))))
          (cond
            ((not (or (= k 0) (= k 10))) (hole-params fail c (cdr ps) a b acc))
            ((null? h)
             (begin (fail-at fail (string-append "`" shown "` has no type or effect, and another "
                                                 "part of this macro does: a macro whose parts "
                                                 "are typed is checked once, each `expr` and "
                                                 "`lambda` part typed")
                             (pattern-place c n))
                    acc))
            (else
             (let* ((scope (hole-scope fail c n (reverse (extract info 2)) (extract c 4)))
                    ;; A lambda's stand-in is a lambda: its procedure, given,
                    ;; called with the lambda's arguments, of the types its
                    ;; type says; so its type is written, `(subr E (A …) R)`,
                    ;; and making it does nothing.
                    (lambda-ty (if (= k 10) (written-subr fail c n (extract (car h) 1)) nil))
                    (ty (hole-part (extract (car h) 1) "type" shown a b))
                    (eff (if (= k 10)
                             (list (mk-symbol "pure" a b))
                             (hole-part (extract (car h) 2) "effect" shown a b)))
                    (hole (mk-symbol (symbol->string (fresh-symbol (string-append "%h:" shown ":")))
                                     a b))
                    (subr (mk-list (list (mk-symbol "subr" a b) (car eff)
                                         (list-at a b 0 (scope-types scope) nil) (car ty))
                                   a b))
                    (call (list-at a b 0 (cons hole (scope-calls scope (extract acc 2))) nil))
                    (stand-in (if (null? lambda-ty)
                                  call
                                  (lambda-stand-in call (car lambda-ty) a b)))
                    (acc2 (tuple (append (extract acc 1)
                                         (the syns-a (list (mk-list (list hole subr) a b))))
                                 (append (extract acc 2) (the binds (list (tuple n stand-in))))
                                 (append (extract acc 3) (append (cdr ty) (cdr eff))))))
               (hole-params fail c (cdr ps) a b acc2))))))))
;; A `lambda` part's type, written `(subr E (A …) R)`, in a list of one.
(define written-subr (->* (fails clause symbol syns-a) syns-a)
  (lambda (fail c n ty)
    (let ((items (if (null? ty) nil (proper-of (car ty)))))
      (if (and (= (len items) 4) (syn-symbol? (car items))
               (string=? (syn-name (car items)) "subr")
               (or (not (null? (proper-of (nth items 2))))
                   ((with types-module syn-nil?) (nth items 2))))
          (list (car ty))
          (begin (fail-at fail (string-append "`" (symbol->string n) "` is a `lambda` part: its "
                                              "type is written, `(lambda #:type (subr E (A …) "
                                              "R))`, which its stand-in in the check is made of")
                          (pattern-place c n))
                 nil)))))
(define proper-of (->* (syn) syns-a)
  (lambda (s) (tagcase s (lst (items d a b x) items) (else y nil))))
;; `(lambda ((a A) …) (call a …))`, of the argument types of `ty`, each `a`
;; a fresh name.
(define lambda-stand-in (->* (syn syn int int) syn)
  (lambda (call ty a b)
    (let* ((names (arg-names (proper-of (nth (proper-of ty) 2)))))
      (mk-list (list (mk-symbol "lambda" a b)
                     (list-at a b 0 (arg-params names (proper-of (nth (proper-of ty) 2)) a b) nil)
                     (list-at a b 0 (cons call (arg-refs names a b)) nil))
               a b))))
(define arg-names (->* (syns-a) (listof symbol acyclic))
  (lambda (ts) (if (null? ts) nil (let ((v (fresh-symbol "%a:"))) (cons v (arg-names (cdr ts)))))))
(define arg-params (->* ((listof symbol acyclic) syns-a int int) syns-a)
  (lambda (ns ts a b)
    (if (null? ns)
        nil
        (cons (mk-list (list (mk-symbol (symbol->string (car ns)) a b) (car ts)) a b)
              (arg-params (cdr ns) (cdr ts) a b)))))
(define arg-refs (->* ((listof symbol acyclic) int int) syns-a)
  (lambda (ns a b)
    (if (null? ns) nil (cons (mk-symbol (symbol->string (car ns)) a b) (arg-refs (cdr ns) a b)))))
;; A hole's type or effect: as written, or a binder of `kind` named for the
;; hole `n` (`%type-of-e`), what a message about it says, in a list with
;; that binder.
(define hole-part (->* (syns-a string string int int) syns-a)
  (lambda (given kind n a b)
    (if (not (null? given))
        (list (car given))
        (let ((v (mk-symbol (string-append "%" kind "-of-" n) a b)))
          (list v (mk-list (list v (mk-symbol kind a b)) a b))))))
;; The binders in the scope of hole `n`, outermost first (`levels`), each a
;; typed `bvar`: its name and type.
(define-type scope-vars (listof (tupleof symbol syn) acyclic))
(define hole-scope (->* (fails clause symbol levels pvars) scope-vars)
  (lambda (fail c n levels ps)
    (if (null? levels)
        nil
        (tagcase (car levels)
          (lv-rib (as) (append (rib-scope fail c n as ps) (hole-scope fail c n (cdr levels) ps)))
          (else y
            (begin (fail-at fail (string-append "`" (symbol->string n) "` is in the scope of a "
                                                "part's ribcage: not yet where a macro's parts "
                                                "are typed")
                            (pattern-place c n))
                   (the scope-vars nil)))))))
(define rib-scope (->* (fails clause symbol atms pvars) scope-vars)
  (lambda (fail c n as ps)
    (if (null? as)
        nil
        (tagcase (car as)
          (atm-var (v e g)
            (let* ((info (pvar-of v ps)) (h (if (null? info) nil (extract (car info) 4))))
              (if (or (null? h) (null? (extract (car h) 1)))
                  (begin (fail-at fail (string-append "`" (symbol->string v)
                                                      "` binds a variable `" (symbol->string n)
                                                      "` is in the scope of: its type is written, "
                                                      "`(bvar #:type T)`, where a macro's parts "
                                                      "are typed")
                                  (pattern-place c v))
                         (the scope-vars nil))
                  (cons (tuple v (car (extract (car h) 1))) (rib-scope fail c n (cdr as) ps)))))
          (else y
            (begin (fail-at fail (string-append "`" (symbol->string n) "` is in the scope of the "
                                                "binders a part exports: not yet where a macro's "
                                                "parts are typed")
                            (pattern-place c n))
                   (the scope-vars nil)))))))
(define scope-types (->* (scope-vars) syns-a)
  (lambda (vs) (if (null? vs) nil (cons (extract (car vs) 2) (scope-types (cdr vs))))))
(define scope-calls (->* (scope-vars binds) syns-a)
  (lambda (vs bs)
    (if (null? vs) nil (append (bound-of (extract (car vs) 1) bs) (scope-calls (cdr vs) bs)))))

;;; ------------------------------------------------------------ one checker, step 2b

;; Each kernel form's signature, and each definition's, as the FX-26 type of its constructor over
;; worlds, as `Macros::kernel_worlds` says them, the same text: one per member of a signature that
;; is a choice (`name/i`); its parts a pattern's variables (`kernel-pattern`), aligned with the
;; signature as a clause's are (`pattern-vars`), and said as step 2a says a clause's
;; (`macros-worlds.fx`); then each family their parts are of, each of its members as its
;; constructor's type (`member-worlds`), to a fixed point. Sorted.
(define kernel-worlds (->* () strings)
  (lambda ()
    (begin
      (set kernel-families nil) (set kernel-entries nil)
      (let* ((said (append (kernel-said "form" (kernel-members (kernel-sigs pfail-kernel)) 0)
                           (kernel-said "definition"
                                        (kernel-members (kernel-definitions pfail-kernel)) 1)))
             (all (family-lines 0 said)))
        (sorted-strings (if (> (count-families (get kernel-families)) 100)
                            (cons "kernel family: more than 100, not all said" all)
                            all)
                        nil)))))
;; The families found, each once, by text, in the order found.
(define kernel-families (ref families rs) (new nil))
(define families-added! (->* (families) unit)
  (lambda (fs)
    (if (null? fs)
        #u
        (begin
          (if (family-in? (extract (car fs) 1) (get kernel-families))
              #u
              (set kernel-families (append (get kernel-families) (list (car fs)))))
          (families-added! (cdr fs))))))
(define family-in? (->* (string families) bool)
  (lambda (x fs)
    (and (not (null? fs)) (or (string=? x (extract (car fs) 1)) (family-in? x (cdr fs))))))
(define count-families (->* (families) int)
  (lambda (fs) (if (null? fs) 0 (+ 1 (count-families (cdr fs))))))
(define nth-family (->* (families int) (tupleof string sty))
  (lambda (fs i) (if (= i 0) (car fs) (nth-family (cdr fs) (- i 1)))))
;; Each family's members said, from the `i`th on, onto `out`: the families grow as they are.
(define family-lines (->* (int strings) strings)
  (lambda (i out)
    (if (or (>= i (count-families (get kernel-families))) (>= i 100))
        out
        (let* ((f (nth-family (get kernel-families) i))
               (lines (member-lines (extract f 1) (family-choices (extract f 2)) (extract f 2) 0)))
          (family-lines (+ i 1) (append out lines))))))
;; A family's members: its choices, its `mu` unfolded; none, where it is in the scope of what it
;; binds itself (said by `member-lines`).
(define family-top (->* (sty) sty)
  (lambda (t)
    (tagcase t (s-mu (b r p) (family-top (unfold-mu t))) (s-many (s) (family-top s)) (else y t))))
(define family-choices (->* (sty) stys)
  (lambda (f)
    (let ((t (family-top f)))
      (tagcase t (s-import (s b) nil) (s-union (ms) ms) (else y (list t))))))
(define member-lines (->* (string stys sty int) strings)
  (lambda (x ms f j)
    (if (null? ms)
        (if (= j 0)
            (list (string-append "kernel family `" x "` member 0: not translated: a family in the "
                                 "scope of what it binds itself: not yet"))
            nil)
        (cons (string-append "kernel family `" x "` member " (int->string j) ": "
                             (kernel-world (car ms) (if (exports? (words-out (car ms))) 1 0)
                                           (list f) 2 x j))
              (member-lines x (cdr ms) f (+ j 1))))))
(define pfail-kernel (->* (string int int) void)
  (lambda (message a b) (abort-current-continuation parse-tag (p-err message a b))))
(define-type members (listof (tupleof string sty) acyclic))
;; Signatures `ns`, each by its name, as their members, each named.
(define kernel-members (->* (named) members)
  (lambda (ns)
    (if (null? ns)
        nil
        (let ((n (symbol->string (extract (car ns) 1))) (t (extract (car ns) 2)))
          (append (tagcase t (s-union (ms) (members-of n ms 0 nil)) (else y (list (tuple n t))))
                  (kernel-members (cdr ns)))))))
(define members-of (->* (string stys int members) members)
  (lambda (n ms i out)
    (if (null? ms)
        (reverse out)
        (members-of n (cdr ms) (+ i 1)
                    (cons (tuple (string-append n "/" (int->string i)) (car ms)) out)))))
;; Each member said, `kernel W `n`: T`, of what a use makes (`defn`).
(define kernel-said (->* (string members int) strings)
  (lambda (what ms defn)
    (if (null? ms)
        nil
        (cons (string-append "kernel " what " `" (extract (car ms) 1) "`: "
                             (kernel-world (extract (car ms) 2) defn nil defn
                                           (extract (car ms) 1) 0))
              (kernel-said what (cdr ms) defn)))))
(define kernel-out (ref string rs) (new ""))
;; Signature `t` (a kernel form's, or, `f` a family in a list of one, a member of `f`), its words
;; out (`words-out`), aligned with a pattern made from it and said; the families its parts are of
;; added (a member's, if it is said).
;; Each constructor translated, an entry of the library: what it builds, `kind` 0 a form, 1 a
;; definition, 2 a family's member, by `name` (the family's text) and `j` (its place); its
;; signature, words kept; its parameters, its result's type, its worlds, and its families.
(define-type entry (tupleof int string int sty said-params string strings families))
(define kernel-entries (ref (listof entry acyclic) rs) (new nil))
(define kernel-world (->* (sty int stys int string int) string)
  (lambda (t0 defn f kind name j)
    (let ((saved (earlier-saved)) (t (words-out t0)))
      (begin
        (set kernel-count 0)
        (earlier-begin! t)
        (tagcase (prompt parse-tag
                         (let* ((p (kernel-pattern t)) (pv (pattern-vars pfail-kernel t p defn nil))
                                (root (if (syn-symbol? p) (list (syn-symbol p)) nil)))
                           (begin
                             (set kernel-out
                                  (if (null? f)
                                      (clause-worlds (extract pv 1) (extract pv 3) defn
                                                     (extract pv 2) root)
                                      (member-worlds (extract pv 1) (extract pv 3) (car f)
                                                     (extract pv 2) root)))
                             (if (or (null? f) (ok?)) (families-added! (get w-families)) #u)
                             (if (ok?)
                                 (set kernel-entries
                                      (cons (tuple kind name j t0 (get w-params) (get w-result)
                                                   (all-worlds) (get w-families))
                                            (get kernel-entries)))
                                 #u)
                             (p-ok nil)))
                         (lambda ((r presult)) r))
          (p-err (why a b) (begin (earlier-restore! saved) (string-append "not translated: " why)))
          (else y (begin (earlier-restore! saved) (get kernel-out))))))))
;; A pattern for signature `t`, as `worlds.rs`'s `pattern_text` writes one: its pairs and `()` as
;; written, each other part a pattern variable, `p0`, `p1`, … in order.
(define kernel-count (ref int rs) (new 0))
(define kernel-pattern (->* (sty) syn) (lambda (t) (datum->syn (kernel-datum t))))
(define kernel-datum (->* (sty) datum)
  (lambda (t)
    (tagcase t
      (s-pair (a d)
        (let* ((x (kernel-datum a)) (y (kernel-datum d)))
          (datum-dotted (the (listof datum acyclic) (list x)) y)))
      (s-import (s b) (kernel-datum s))
      (s-export (s b) (kernel-datum s))
      (s-nil () (the datum (the (listof datum acyclic) nil)))
      (else y (let ((k (get kernel-count)))
                (begin (set kernel-count (+ k 1))
                       (the datum (string->symbol (string-append "p" (int->string k))))))))))

;;; ------------------------------------------------------------ the library, step 2b

;; The library as FX-26 text, as `worlds.rs`'s `library` writes it, the same text: each sort of
;; syntax and each family a sealed type over what the expansion is made of, each constructor a
;; definition of its translated type that builds what the transcriber builds; families named by
;; their texts' order. First the text, then each constructor it cannot write yet, and why.
(define kernel-library (->* () strings)
  (lambda ()
    (begin
      (kernel-worlds)
      (set lib-texts (sorted-strings (family-texts (get kernel-families)) nil))
      (set lib-not nil)
      (let ((defs (sorted-strings (lib-defs (get kernel-entries) nil) nil)))
        (cons (string-append ";; The library of syntax's types and constructors "
                             "(`macros/worlds.rs`).\n"
                             (lib-sorts-said lib-sorts) lib-same
                             (lib-families-said (get lib-texts)) (joined-lines defs)
                             (lib-tools (get lib-texts)))
              (sorted-strings (get lib-not) nil))))))
(define lib-texts (ref strings rs) (new nil))
(define lib-not (ref strings rs) (new nil))
(define family-texts (->* (families) strings)
  (lambda (fs) (if (null? fs) nil (cons (extract (car fs) 1) (family-texts (cdr fs))))))
(define joined-lines (->* (strings) string)
  (lambda (ss) (if (null? ss) "" (string-append (car ss) (joined-lines (cdr ss))))))
;; The sorts of syntax: each its name, how many worlds it takes, and what it is.
(define lib-sorts (listof (tupleof string int string) acyclic)
  (list (tuple "code" 1 "datum") (tuple "lambda-code" 1 "datum") (tuple "ident" 1 "datum")
        (tuple "desc" 1 "datum") (tuple "binder" 2 "symbol") (tuple "dbinder" 2 "symbol")
        (tuple "form" 2 "datum")))
(define lib-sorts-said (->* ((listof (tupleof string int string) acyclic)) string)
  (lambda (ss)
    (if (null? ss)
        ""
        (let ((n (extract (car ss) 1)))
          (string-append "(define-generative (m-" n (if (= (extract (car ss) 2) 1)
                                                        " (w0 type)"
                                                        " (w0 type) (w1 type)")
                         ") " (extract (car ss) 3) " #:seal up-m-" n " #:unseal down-m-" n ")\n"
                         (lib-sorts-said (cdr ss)))))))
(define sort-named? (->* (string (listof (tupleof string int string) acyclic)) bool)
  (lambda (h ss)
    (and (not (null? ss)) (or (string=? h (extract (car ss) 1)) (sort-named? h (cdr ss))))))
(define lib-families-said (->* (strings) string)
  (lambda (ts)
    (if (null? ts)
        ""
        (let ((n (fam-name (car ts))) (f (family-sty (car ts) (get kernel-families))))
          (string-append ";; " (car ts) "\n(define-generative (" n
                         (if (exports? f) " (h type) (a type) (b type)" " (h type)")
                         ") datum #:seal up-" n " #:unseal down-" n ")\n"
                         (descs-said (car ts) n) (lib-families-said (cdr ts)))))))
;; A list of descriptions is a description (`macros-elaborate.fx`'s `desc-parts`).
(define descs-said (->* (string string) string)
  (lambda (t n)
    (if (string=? t "(mu (oneof () (type . #0)))")
        (string-append "(define* " n "-desc (poly ((h type)) (subr pure ((" n " h)) (m-desc h)))\n"
                       "  (plambda ((h type)) (lambda (v) ((proj up-m-desc h) ((proj down-" n
                       " h) v)))))\n")
        "")))
(define family-sty (->* (string families) sty)
  (lambda (x fs)
    (if (string=? x (extract (car fs) 1)) (extract (car fs) 2) (family-sty x (cdr fs)))))
;; Family of text `x`'s name, by its place among the kernel's families' texts; a macro's own, after
;; them, by its place among those (`worlds.rs`'s `fam_namer`).
(define fam-name (->* (string) string)
  (lambda (x)
    (let ((k (text-index x (get lib-texts) 0)))
      (if (>= k 0)
          (string-append "m-fam" (int->string k))
          (string-append "m-own" (int->string (text-index x (get own-texts) 0)))))))
(define own-texts (ref strings rs) (new nil))

;; A macro's own families (step 2b, `macros.rs`'s `own_families`, `worlds.rs`'s `extension`): of
;; clause families `fs`, those the kernel's are not, and theirs, to a fixed point, added to the
;; kernel's (`own-saved` and `own-restored!` take them off again); and the library's text of them,
;; their constructors, casts and eliminators, and each coercion of a family to one that includes it
;; (`lib-subs`, by texts). The text, and why it cannot be written ("" if it can).
(define-type text-pairs (listof (tupleof string string) acyclic))
(define-type own-state (tupleof families (listof entry acyclic) strings strings text-pairs))
(define own-saved (->* () own-state)
  (lambda () (tuple (get kernel-families) (get kernel-entries) (get own-texts) (get lib-not)
                    (get lib-subs))))
(define own-restored! (->* (own-state) unit)
  (lambda (o)
    (begin (set kernel-families (extract o 1)) (set kernel-entries (extract o 2))
           (set own-texts (extract o 3)) (set lib-not (extract o 4)) (set lib-subs (extract o 5))
           (set uses-not nil))))

;; The constructors of the macros template `t` uses (`macros.rs`'s `use_entries`): each macro
;; named at the head of a list in it, its signature translated as a kernel form's is, entries of
;; kind 3 (`u-m`, `u-m/i` a choice's members), the families their parts are of added; and why each
;; other cannot be, by name (`uses-not`).
(define uses-not (ref text-pairs rs) (new nil))
(define uses-added! (->* (syn) unit)
  (lambda (t) (begin (set uses-not nil) (uses-each! (sorted-strings (macro-heads t nil) nil)))))
(define macro-heads (->* (syn strings) strings)
  (lambda (s out)
    (let ((p (split s)))
      (if (null? p)
          out
          (heads-in s (let ((h (car p)))
                        (if (and (syn-symbol? h) (defined-macro? (syn-symbol h))
                                 (not (text-in? (symbol->string (syn-symbol h)) out)))
                            (cons (symbol->string (syn-symbol h)) out)
                            out)))))))
(define heads-in (->* (syn strings) strings)
  (lambda (s out)
    (let ((p (split s))) (if (null? p) out (heads-in (car (cdr p)) (macro-heads (car p) out))))))
(define defined-macro? (->* (symbol) bool)
  (lambda (n) (not (null? (macro-of n (get defined))))))
(define text-in? (->* (string strings) bool)
  (lambda (x xs) (and (not (null? xs)) (or (string=? x (car xs)) (text-in? x (cdr xs))))))
(define uses-each! (->* (strings) unit)
  (lambda (ns) (if (null? ns) #u (begin (use-added! (car ns)) (uses-each! (cdr ns))))))
(define use-added! (->* (string) unit)
  (lambda (n)
    (let* ((m (car (macro-of (string->symbol n) (get defined)))) (sig (extract m 1))
           (why (cond ((aliased? m) "an alias of a kernel's form: not yet")
                      ;; Procedural, its signature a contract or none: no clauses.
                      ((or (= (extract m 4) 3) (null? (extract m 2))) "a procedural macro: not yet")
                      ((not (null? (extract m 3))) "a macro of a `poly` signature: not yet")
                      ;; Its uses define a macro: a staged check, to design (problem 2).
                      ((binds-macro? sig) "a macro whose uses define a macro: not yet")
                      (else ""))))
      (if (not (string=? why ""))
          (set uses-not (cons (tuple n why) (get uses-not)))
          (let* ((fs (get kernel-families)) (es (get kernel-entries))
                 (ms (tagcase sig
                       (s-union (xs) (members-of n xs 0 nil))
                       (else y (list (tuple n sig)))))
                 (r (use-members ms (extract m 4))))
            (if (string=? r "")
                #u
                (begin (set kernel-families fs) (set kernel-entries es)
                       (set uses-not
                            (cons (tuple n (string-append "its signature not translated: " r))
                                  (get uses-not))))))))))
;; Each member said, an entry; why the first not ("" if each is).
(define use-members (->* (members int) string)
  (lambda (ms made)
    (if (null? ms)
        ""
        (let ((said (kernel-world (extract (car ms) 2) made nil 3 (extract (car ms) 1) 0)))
          (if (and (>= (string-length said) 16) (string=? (substring said 0 16) "not translated: "))
              (substring said 16 (string-length said))
              (use-members (cdr ms) made))))))
;; Whether signature `t` binds a macro anywhere (`macros.rs`'s `binds_macro`).
(define binds-macro? (->* (sty) bool)
  (lambda (t)
    (tagcase t
      (s-import (s b) (or (bind-macro? b) (binds-macro? s)))
      (s-export (s b) (or (bind-macro? b) (binds-macro? s)))
      (s-pair (a d) (or (binds-macro? a) (binds-macro? d)))
      (s-mu (s r p) (binds-macro? s))
      (s-many (s) (binds-macro? s))
      (s-typed (s h) (binds-macro? s))
      (s-union (ms) (any-binds-macro? ms))
      (else y #f))))
(define any-binds-macro? (->* (stys) bool)
  (lambda (ms) (and (not (null? ms)) (or (binds-macro? (car ms)) (any-binds-macro? (cdr ms))))))
(define bind-macro? (->* (bind) bool)
  (lambda (b)
    (tagcase b (bind-rib (es) (rib-macro? es)) (bind-cage (rs) (rings-macro? rs)) (else y #f))))
(define rib-macro? (->* (entries) bool)
  (lambda (es)
    (and (not (null? es)) (or (>= (extract (car es) 2) 100) (rib-macro? (cdr es))))))
(define rings-macro? (->* (rings) bool)
  (lambda (rs)
    (and (not (null? rs))
         (or (tagcase (car rs) (ring-rib (es) (rib-macro? es)) (else y #f))
             (rings-macro? (cdr rs))))))
(define lib-subs (ref text-pairs rs) (new nil))
(define own-library (->* (families syn) (tupleof string string))
  (lambda (fs template)
    (let ((own (count-families (get kernel-families))) (es (entry-count (get kernel-entries))))
      (begin
        (uses-added! template)
        (families-added! fs)
        (let ((why (own-closed own own)))
          (if (not (string=? why ""))
              (tuple "" why)
              (let* ((all (get kernel-families))
                     (u (set own-texts (sorted-strings (family-texts (dropped all own)) nil)))
                     (u (set lib-not nil))
                     (mine (taken (get kernel-entries) (- (entry-count (get kernel-entries)) es)))
                     (defs (sorted-strings (lib-defs mine nil) nil))
                     (u (set lib-subs (subs-of all all 0 own)))
                     (nots (sorted-strings (get lib-not) nil)))
                (if (not (null? nots))
                    (tuple "" (string-append "a constructor of the macro's own families, "
                                             (car nots)))
                    (tuple (string-append (lib-families-said (get own-texts)) (joined-lines defs)
                                          (lib-tools (get own-texts))
                                          (joined-lines (sorted-strings (coercions (get lib-subs))
                                                                        nil)))
                           "")))))))))
(define entry-count (->* ((listof entry acyclic)) int)
  (lambda (es) (if (null? es) 0 (+ 1 (entry-count (cdr es))))))
(define taken (->* ((listof entry acyclic) int) (listof entry acyclic))
  (lambda (es n) (if (or (= n 0) (null? es)) nil (cons (car es) (taken (cdr es) (- n 1))))))
(define dropped (->* (families int) families)
  (lambda (fs n) (if (or (= n 0) (null? fs)) fs (dropped (cdr fs) (- n 1)))))
;; Each family's members from the `i`th on said (its constructors made), `own` the first of the
;; macro's; why one is not ("" if each is).
(define own-closed (->* (int int) string)
  (lambda (i own)
    (cond ((>= i (count-families (get kernel-families))) "")
          ((>= i (+ own 100)) "more than 100 families of the macro's own: not yet")
          (else
            (let* ((f (nth-family (get kernel-families) i)) (x (extract f 1))
                   (ms (family-choices (extract f 2)))
                   (why (if (null? ms)
                            (string-append "not translated: a family in the scope of what it "
                                           "binds itself: not yet")
                            (members-said x ms (extract f 2) 0))))
              (if (string=? why "")
                  (own-closed (+ i 1) own)
                  (string-append "a member of the macro's own family `" x "`, " why)))))))
(define members-said (->* (string stys sty int) string)
  (lambda (x ms f j)
    (if (null? ms)
        ""
        (let ((said (kernel-world (car ms) (if (exports? (words-out (car ms))) 1 0) (list f) 2 x
                                  j)))
          (if (and (>= (string-length said) 14) (string=? (substring said 0 14) "not translated"))
              said
              (members-said x (cdr ms) f (+ j 1)))))))
;; The pairs of families `fs` (all `all`), from the `i`th, one of them a macro's own (from `own`
;; on), of which the first is included in the second (`worlds.rs`'s `coercions`).
(define subs-of (->* (families families int int) text-pairs)
  (lambda (fs all i own)
    (if (null? fs)
        nil
        (append (subs-with (car fs) all (>= i own) 0 own i) (subs-of (cdr fs) all (+ i 1) own)))))
(define subs-with (->* ((tupleof string sty) families bool int int int) text-pairs)
  (lambda (f gs mine j own i)
    (cond ((null? gs) nil)
          ((and (not (= i j)) (or mine (>= j own))
                (eq? (exports? (extract f 2)) (exports? (extract (car gs) 2)))
                (includes? (extract f 2) (extract (car gs) 2)))
           (cons (tuple (extract f 1) (extract (car gs) 1))
                 (subs-with f (cdr gs) mine (+ j 1) own i)))
          (else (subs-with f (cdr gs) mine (+ j 1) own i)))))
;; Each coercion's definition: a value of the one family, unsealed and sealed again as the other.
(define coercions (->* (text-pairs) strings)
  (lambda (ps)
    (if (null? ps)
        nil
        (let* ((a (fam-name (extract (car ps) 1))) (b (fam-name (extract (car ps) 2)))
               (three (exports? (family-sty (extract (car ps) 1) (get kernel-families))))
               (ws (if three "(h type) (a type) (b type)" "(h type)"))
               (args (if three "h a b" "h")))
          (cons (string-append "(define* " a "-as-" b " (poly (" ws ") (subr pure ((" a " " args
                               ")) (" b " " args ")))\n  (plambda (" ws ") (lambda (v) ((proj up-"
                               b " " args ") ((proj down-" a " " args ") v)))))\n")
                (coercions (cdr ps)))))))
(define text-index (->* (string strings int) int)
  (lambda (x ts i)
    (cond ((null? ts) -1) ((string=? x (car ts)) i) (else (text-index x (cdr ts) (+ i 1))))))

;; Text `s`'s words, as split by spaces, onto `out` from the `i`th character, `w` the word begun.
(define words-of (->* (string) strings) (lambda (s) (words-from s 0 0 nil)))
(define words-from (->* (string int int strings) strings)
  (lambda (s i w out)
    (cond ((= i (string-length s))
           (reverse (if (> i w) (cons (substring s w i) out) out)))
          ((char=? (string-ref s i) #\space)
           (words-from s (+ i 1) (+ i 1) (if (> i w) (cons (substring s w i) out) out)))
          (else (words-from s (+ i 1) w out)))))
;; A list's text without its parentheses.
(define inner (->* (string) string)
  (lambda (t) (substring t 1 (- (string-length t) 1))))
;; Head `h`'s family number, `shapeK`'s `K`; -1 if it is none.
(define shape-number (->* (string) int)
  (lambda (h)
    (if (and (> (string-length h) 5) (string=? (substring h 0 5) "shape"))
        (digits-of h 5 0)
        -1)))
(define digits-of (->* (string int int) int)
  (lambda (h i n)
    (cond ((= i (string-length h)) n)
          ((char-numeric? (string-ref h i))
           (digits-of h (+ i 1) (+ (* n 10) (- (char->integer (string-ref h i)) 48))))
          (else -1))))
;; Type `t` of a translation, `fs` its `shapeK`s, as the library writes it; "" and why (`why`, a
;; list of one) if not.
(define lib-type (->* (string families) (tupleof string strings))
  (lambda (t fs)
    (if (not (char=? (string-ref t 0) #\())
        (cond ((or (string=? t "label") (string=? t "kind") (string=? t "datum"))
               (tuple "datum" nil))
              ((string=? t "unit") (tuple "unit" nil))
              (else (tuple "" (list (string-append "a part of type `" t "`: not yet")))))
        (let* ((ws (words-of (inner t))) (h (car ws)) (args (spaced (cdr ws))) (k (shape-number h)))
          (cond ((>= k 0)
                 (if (< k (count-families fs))
                     (tuple (string-append "(" (fam-name (extract (nth-family fs k) 1)) " " args
                                           ")")
                            nil)
                     (tuple "" (list (string-append "`" h "` is no family")))))
                ((sort-named? h lib-sorts) (tuple (string-append "(m-" h " " args ")") nil))
                (else (tuple "" (list (string-append "a part of type `" h "`: not yet")))))))))
;; A list's text split at its first space: its head, and the rest.
(define head-rest (->* (string) (tupleof string string))
  (lambda (t) (split-at-space t 0)))
(define split-at-space (->* (string int) (tupleof string string))
  (lambda (t i)
    (cond ((= i (string-length t)) (tuple t ""))
          ((char=? (string-ref t i) #\space)
           (tuple (substring t 0 i) (substring t (+ i 1) (string-length t))))
          (else (split-at-space t (+ i 1))))))
;; Parameter `x` of type `t`, as what the expansion is made of.
(define unsealed (->* (string string families) string)
  (lambda (x t fs)
    (if (and (> (string-length t) 0) (char=? (string-ref t 0) #\())
        (let* ((lib (extract (lib-type t fs) 1))
               (hr (head-rest (if (> (string-length lib) 1) (inner lib) lib))))
          (string-append "((proj down-" (extract hr 1) " " (extract hr 2) ") " x ")"))
        x)))
(define param-type (->* (string said-params) string)
  (lambda (n ps)
    (cond ((null? ps) "") ((string=? n (extract (car ps) 1)) (extract (car ps) 2))
          (else (param-type n (cdr ps))))))
;; What signature `t` builds of its parts, `p0`, `p1`, … in order (`lib-k`), each of its type in
;; `ps`: pairs, `()` and words as written.
(define lib-k (ref int rs) (new 0))
(define built (->* (sty said-params families) string)
  (lambda (t ps fs)
    (tagcase t
      (s-pair (a d)
        (let* ((x (built a ps fs)) (y (built d ps fs))) (string-append "(cons " x " " y ")")))
      (s-import (s b) (built s ps fs))
      (s-export (s b) (built s ps fs))
      (s-nil () "'()")
      (s-literal (s) (string-append "'" (symbol->string s)))
      (s-mark (s k) (string-append "'" (symbol->string s)))
      (else y (let* ((k (get lib-k)) (n (string-append "p" (int->string k))))
                (begin (set lib-k (+ k 1)) (unsealed n (param-type n ps) fs)))))))
;; Each entry's definition, onto `out`; those it cannot write yet onto `lib-not`.
(define lib-defs (->* ((listof entry acyclic) strings) strings)
  (lambda (es out)
    (if (null? es)
        out
        (let ((d (lib-def (car es)))) (lib-defs (cdr es) (if (null? d) out (cons (car d) out)))))))
(define lib-def (->* (entry) strings)
  (lambda (e)
    (let* ((kind (extract e 1)) (n (extract e 2)) (ps (extract e 5)) (fs (extract e 8))
           (name (cond ((= kind 0) (string-append "k-" n)) ((= kind 1) (string-append "kd-" n))
                       ((= kind 3) (string-append "u-" n))
                       (else (string-append (fam-name n) "-" (int->string (extract e 3))))))
           (libs (lib-types ps fs)) (result (lib-type (extract e 6) fs))
           (why (if (null? (extract libs 2)) (extract result 2) (extract libs 2))))
      (if (not (null? why))
          (begin (set lib-not (cons (string-append name ": " (car why)) (get lib-not))) nil)
          (let* ((body (begin (set lib-k 0) (built (extract e 4) ps fs)))
                 (body (if (= kind 2)
                           body
                           (string-append "(cons '" (head-of n) " " body ")")))
                 (hr (head-rest (inner (extract result 1))))
                 (ws (spaced (typed-worlds (extract e 7)))))
            (list (string-append "(define* " name " (poly (" ws ") (subr pure ("
                                 (spaced (extract libs 1)) ") " (extract result 1) "))\n"
                                 "  (plambda (" ws ") (lambda (" (spaced (param-names ps))
                                 ") ((proj up-" (extract hr 1) " " (extract hr 2) ") " body
                                 "))))\n")))))))
(define lib-types (->* (said-params families) (tupleof strings strings))
  (lambda (ps fs)
    (if (null? ps)
        (tuple nil nil)
        (let ((t (lib-type (extract (car ps) 2) fs)))
          (if (null? (extract t 2))
              (let ((rest (lib-types (cdr ps) fs)))
                (tuple (cons (extract t 1) (extract rest 1)) (extract rest 2)))
              (tuple nil (extract t 2)))))))
(define typed-worlds (->* (strings) strings)
  (lambda (ws)
    (if (null? ws) nil (cons (string-append "(" (car ws) " type)") (typed-worlds (cdr ws))))))
(define param-names (->* (said-params) strings)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 1) (param-names (cdr ps))))))
;;; ------------------------------------------------------------ ellipses: casts and eliminators

;; Worlds said equal, by an eliminator alone, where the datum shows it; and a name the expansion
;; is made of, taken apart (`worlds.rs`'s `library`).
(define lib-same string
  (string-append
    "(define-generative (m-same (a type) (b type)) unit #:seal up-m-same #:unseal down-m-same)\n"
    "(define* m-symbol (subr pure (datum) symbol) (lambda (x) (if (symbol? x) x '|?|)))\n"))
;; Each family's cast and eliminator, families of texts `ts` (`worlds.rs`'s `family_tools`).
(define lib-tools (->* (strings) string)
  (lambda (ts) (if (null? ts) "" (string-append (family-tools (car ts)) (lib-tools (cdr ts))))))
;; Family of text `x`'s cast: a value at worlds said equal (`m-same`) one at the others. Its
;; eliminator: a value taken apart by which member it is, each member's arm given its parts and,
;; where the member's own type repeats a world, that the value's worlds there are one (no
;; refinement in FX-26: said by the library, which alone sees the datum); a world of the member's
;; own a world of the arm's (rank 2).
(define family-tools (->* (string) string)
  (lambda (x)
    (let* ((name (fam-name x)) (three (exports? (family-sty x (get kernel-families))))
           (s (if three (list "s0" "s1" "s2") (list "s0")))
           (t (if three (list "t0" "t1" "t2") (list "t0")))
           (qs (if three (list "q0" "q1" "q2") (list "q0")))
           (bs (string-append (spaced (typed-worlds s)) " " (spaced (typed-worlds t)))))
      (string-append
        "(define* " name "-cast (poly (" bs ") (subr pure (" (spaced (sames-of s t)) " (" name " "
        (spaced s) ")) (" name " " (spaced t) ")))\n  (plambda (" bs ") (lambda (" (spaced qs)
        " v) ((proj up-" name " " (spaced t) ") ((proj down-" name " " (spaced s) ") v)))))\n"
        (family-case name s (by-member (family-entries x (get kernel-entries)) nil))))))
(define sames-of (->* (strings strings) strings)
  (lambda (s t)
    (if (null? s)
        nil
        (cons (string-append "(m-same " (car s) " " (car t) ")") (sames-of (cdr s) (cdr t))))))
(define family-entries (->* (string (listof entry acyclic)) (listof entry acyclic))
  (lambda (x es)
    (cond ((null? es) nil)
          ((and (= (extract (car es) 1) 2) (string=? x (extract (car es) 2)))
           (cons (car es) (family-entries x (cdr es))))
          (else (family-entries x (cdr es))))))
(define by-member (->* ((listof entry acyclic) (listof entry acyclic)) (listof entry acyclic))
  (lambda (es out) (if (null? es) out (by-member (cdr es) (member-into (car es) out)))))
(define member-into (->* (entry (listof entry acyclic)) (listof entry acyclic))
  (lambda (e out)
    (cond ((null? out) (list e))
          ((< (extract e 3) (extract (car out) 3)) (cons e out))
          (else (cons (car out) (member-into e (cdr out)))))))
;; An arm and its call: the arm's type, the test and call of the member it is, and how many tests.
(define-type arm-made (tupleof string string string int))
(define family-case (->* (string strings (listof entry acyclic)) string)
  (lambda (name s ms)
    (let* ((made (arms-made ms s 0)) (arms (arm-types made)) (calls (reverse (by-tests made nil))))
      (if (null? made)
          ""
          (string-append
            "(define* " name "-case\n  (poly (" (spaced (typed-worlds s)) " (t type) (e effect)) "
            "(subr e ((" name " " (spaced s) ") " (spaced arms) ") t))\n  (plambda ("
            (spaced (typed-worlds s)) " (t type) (e effect))\n    (lambda (v "
            (spaced (arm-names made 0)) ") (let ((d ((proj down-" name " " (spaced s) ") v))) "
            (tested (cdr calls) (extract (car calls) 3)) "))))\n")))))
(define arms-made (->* ((listof entry acyclic) strings int) (listof arm-made acyclic))
  (lambda (ms s i) (if (null? ms) nil (cons (arm-of (car ms) s i) (arms-made (cdr ms) s (+ i 1))))))
(define arm-types (->* ((listof arm-made acyclic)) strings)
  (lambda (as) (if (null? as) nil (cons (extract (car as) 1) (arm-types (cdr as))))))
(define arm-names (->* ((listof arm-made acyclic) int) strings)
  (lambda (as i)
    (if (null? as) nil (cons (string-append "a" (int->string i)) (arm-names (cdr as) (+ i 1))))))
;; Arms `as` onto `out`, those of more tests first, else in their order (`worlds.rs`'s
;; `family_tools`): a member told apart further before one it would be taken for.
(define by-tests (->* ((listof arm-made acyclic) (listof arm-made acyclic))
                      (listof arm-made acyclic))
  (lambda (as out) (if (null? as) out (by-tests (cdr as) (arm-into (car as) out)))))
(define arm-into (->* (arm-made (listof arm-made acyclic)) (listof arm-made acyclic))
  (lambda (a out)
    (cond ((null? out) (list a))
          ((> (extract a 4) (extract (car out) 4)) (cons a out))
          (else (cons (car out) (arm-into a (cdr out)))))))
;; The calls but the last's, the last first, each tested before what follows, `acc`.
(define tested (->* ((listof arm-made acyclic) string) string)
  (lambda (cs acc)
    (if (null? cs)
        acc
        (tested (cdr cs) (string-append "(if " (extract (car cs) 2) " " (extract (car cs) 3) " "
                                        acc ")")))))
;; Member `e`'s arm, the `i`th, the value's worlds `s`.
(define arm-of (->* (entry strings int) arm-made)
  (lambda (e s i)
    (let* ((r (cdr (words-of (inner (extract e 6)))))
           (sig (sigma-of r s nil nil)) (sigma (extract sig 1)) (same (extract sig 2))
           (xs (own-worlds (extract e 7) sigma 0))
           (parts (taken-apart (extract e 4) "d" (tuple nil nil)))
           (ps (arm-params (extract e 5) (extract parts 1) sigma xs (car s) (extract e 8)))
           (sub (string-append "(subr e (" (spaced (append (same-types same) (extract ps 1)))
                               ") t)"))
           (a (string-append "a" (int->string i)))
           (args (append (same-values same) (extract ps 2)))
           (f (if (null? xs) a (string-append "(proj " a " " (spaced (copies (car s) xs)) ")")))
           (tests (extract parts 2)))
      (tuple (if (null? xs) sub (string-append "(poly (" (spaced (typed-worlds (seconds xs))) ") "
                                               sub ")"))
             (if (null? tests) "#t" (string-append "(and " (spaced tests) ")"))
             (string-append "(" f (if (null? args) "" " ") (spaced args) ")")
             (count-strings tests)))))
(define count-strings (->* (strings) int)
  (lambda (xs) (if (null? xs) 0 (+ 1 (count-strings (cdr xs))))))
(define-type pairs (listof (tupleof string string) acyclic))
;; The member's result's worlds `r` against the value's `s`: each first seen, its world of `s`;
;; each seen again, a pair of `s` said one.
(define sigma-of (->* (strings strings pairs pairs) (tupleof pairs pairs))
  (lambda (r s sigma same)
    (if (null? r)
        (tuple sigma same)
        (let ((to (looked-up (car r) sigma)))
          (if (null? to)
              (sigma-of (cdr r) (cdr s) (append sigma (list (tuple (car r) (car s)))) same)
              (sigma-of (cdr r) (cdr s) sigma (append same (list (tuple (car s) (car to))))))))))
(define looked-up (->* (string pairs) strings)
  (lambda (w ps)
    (cond ((null? ps) nil)
          ((string=? w (extract (car ps) 1)) (list (extract (car ps) 2)))
          (else (looked-up w (cdr ps))))))
;; The member's worlds `ws` not in `sigma`, each named `xK`.
(define own-worlds (->* (strings pairs int) pairs)
  (lambda (ws sigma k)
    (cond ((null? ws) nil)
          ((null? (looked-up (car ws) sigma))
           (cons (tuple (car ws) (string-append "x" (int->string k)))
                 (own-worlds (cdr ws) sigma (+ k 1))))
          (else (own-worlds (cdr ws) sigma k)))))
(define seconds (->* (pairs) strings)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 2) (seconds (cdr ps))))))
(define copies (->* (string pairs) strings)
  (lambda (x ps) (if (null? ps) nil (cons x (copies x (cdr ps))))))
(define same-types (->* (pairs) strings)
  (lambda (ps)
    (if (null? ps)
        nil
        (cons (string-append "(m-same " (extract (car ps) 1) " " (extract (car ps) 2) ")")
              (same-types (cdr ps))))))
(define same-values (->* (pairs) strings)
  (lambda (ps)
    (if (null? ps)
        nil
        (cons (string-append "((proj up-m-same " (extract (car ps) 1) " " (extract (car ps) 2)
                             ") #u)")
              (same-values (cdr ps))))))
;; World `w` named in the arm: its world of the value, or its own (`inst`: instantiated, the
;; value's first world `s0`).
(define arm-world (->* (string pairs pairs bool string) string)
  (lambda (w sigma xs inst s0)
    (let ((to (looked-up w sigma)))
      (if (not (null? to))
          (car to)
          (let ((x (looked-up w xs))) (cond ((null? x) w) (inst s0) (else (car x))))))))
(define arm-renamed (->* (string pairs pairs bool string) string)
  (lambda (t sigma xs inst s0)
    (if (char=? (string-ref t 0) #\()
        (let ((ws (words-of (inner t))))
          (string-append "(" (car ws) " " (spaced (arm-renamed-each (cdr ws) sigma xs inst s0))
                         ")"))
        (arm-world t sigma xs inst s0))))
(define arm-renamed-each (->* (strings pairs pairs bool string) strings)
  (lambda (ws sigma xs inst s0)
    (if (null? ws)
        nil
        (cons (arm-world (car ws) sigma xs inst s0) (arm-renamed-each (cdr ws) sigma xs inst s0)))))
;; The arm's parameters' types, and the values the eliminator gives them, of its parts at `ats`.
(define arm-params (->* (said-params strings pairs pairs string families) (tupleof strings strings))
  (lambda (ps ats sigma xs s0 fs)
    (if (or (null? ps) (null? ats))
        (tuple nil nil)
        (let* ((ty (extract (car ps) 2))
               (lib (extract (lib-type (arm-renamed ty sigma xs #f s0) fs) 1))
               (inst (extract (lib-type (arm-renamed ty sigma xs #t s0) fs) 1))
               (at (car ats))
               (v (cond ((string=? inst "datum") at)
                        ((string=? inst "unit") "#u")
                        (else (let* ((hr (head-rest (inner inst))) (h (extract hr 1)))
                                (string-append "((proj up-" h " " (extract hr 2) ") "
                                               (if (or (string=? h "m-binder")
                                                       (string=? h "m-dbinder"))
                                                   (string-append "(m-symbol " at ")")
                                                   at)
                                               ")")))))
               (rest (arm-params (cdr ps) (cdr ats) sigma xs s0 fs)))
          (tuple (cons lib (extract rest 1)) (cons v (extract rest 2)))))))
;; Where each part of signature `t` is in the datum at `at`, in order (`built`'s), onto `acc`'s
;; first; and what tells the datum is of it, onto its second: its pairs, `()`, words and binders.
(define-type taken (tupleof strings strings))
(define taken-apart (->* (sty string taken) taken)
  (lambda (t at acc)
    (tagcase t
      (s-pair (a d)
        (taken-apart d (string-append "(cdr " at ")")
                     (taken-apart a (string-append "(car " at ")")
                                  (with-test acc (string-append "(pair? " at ")")))))
      (s-import (u b) (taken-apart u at acc))
      (s-export (u b) (taken-apart u at acc))
      (s-nil () (with-test acc (string-append "(null? " at ")")))
      (s-literal (w) (with-test acc (string-append "(eq? " at " '" (symbol->string w) ")")))
      (s-mark (w k) (with-test acc (string-append "(eq? " at " '" (symbol->string w) ")")))
      (s-bvar () (with-part (with-test acc (string-append "(symbol? " at ")")) at))
      (s-dvar () (with-part (with-test acc (string-append "(symbol? " at ")")) at))
      (else y (with-part acc at)))))
(define with-test (->* (taken string) taken)
  (lambda (acc x) (tuple (extract acc 1) (append (extract acc 2) (list x)))))
(define with-part (->* (taken string) taken)
  (lambda (acc x) (tuple (append (extract acc 1) (list x)) (extract acc 2))))

;; A kernel entry's name before its `/i`.
(define head-of (->* (string) string)
  (lambda (n) (extract (split-at-char n #\/ 0) 1)))
(define split-at-char (->* (string char int) (tupleof string string))
  (lambda (t c i)
    (cond ((= i (string-length t)) (tuple t ""))
          ((char=? (string-ref t i) c)
           (tuple (substring t 0 i) (substring t (+ i 1) (string-length t))))
          (else (split-at-char t c (+ i 1))))))
