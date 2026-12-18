;;; Typed hygienic macros, in FX-26: each typed macro's templates checked
;;; once, where it is defined (`macros.rs`'s `template_checks`;
;;; `typed-macros.md`, "Proposed: typed holes"), each template as a
;;; procedure over its holes, a hidden definition the checker checks as it
;;; checks any. On top of the expander (`macros.fx`), which it loads and
;;; gives on (`macros-module`), so that the parser's instance is one.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define macros-module ((proj (load-module "fx26:macros.fx") rs re rm rc rp)))
(define files-module (with macros-module files-module))
(define align-module (with files-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst (type syn))
(import parser-module syn-start syn-end syn-symbol? syn-symbol syn-name len nth mk-list mk-symbol
        parse-tag p-ok p-err (type syns-a presult) (effect parses))
(import types-module fail-at split datum->syn kernel-sigs kernel-definitions s-pair s-import
        s-export s-nil s-literal s-mark s-union unfold-mu (type fails sty stys named))
(define nodes-module (with align-module nodes-module))
(import nodes-module earlier-saved earlier-begin! earlier-restore! sorted-strings (type strings))
(define worlds-module (with align-module worlds-module))
(import worlds-module clause-worlds member-worlds words-out exports? w-families ok?
        (type families))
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
      (set kernel-families nil)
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
                                           (list f)))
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
                             (kernel-world (extract (car ms) 2) defn nil))
              (kernel-said what (cdr ms) defn)))))
(define kernel-out (ref string rs) (new ""))
;; Signature `t` (a kernel form's, or, `f` a family in a list of one, a member of `f`), its words
;; out (`words-out`), aligned with a pattern made from it and said; the families its parts are of
;; added (a member's, if it is said).
(define kernel-world (->* (sty int stys) string)
  (lambda (t0 defn f)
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
                                      (clause-worlds (extract pv 1) defn (extract pv 2) root)
                                      (member-worlds (extract pv 1) (car f) (extract pv 2) root)))
                             (if (or (null? f) (ok?)) (families-added! (get w-families)) #u)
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
