;;; Typed hygienic macros, in FX-26: a `module`'s macros (`macros.rs`'s
;;; `module_syntax_defined`, `modules_syntax_nested`; `TODO.md` §341, 5, C), defined by the
;;; expander (`macros.fx`), each meaning in the module's items what it means there, and where the
;;; module is opened what it means through the path a use came by. Loaded by `macros-imports.fx`;
;;; loads `macros-elaborate.fx`, which loads `macros-templates.fx`, and gives it on
;;; (`templates-module`), so that the parser's instances of the expander's parts are one.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define templates-module ((proj (load-module "fx26:macros-elaborate.fx") rs re rm rc rp)))
(define macros-module (with templates-module macros-module))
(import macros-module atom define-macro defined fail-at head-name internal-of len macro-of macro?
        mk-list mk-symbol nth proper syn-end syn-start syn-symbol syn-symbol? marks syntax-names
        alias-form? trailmark-form syntax-type-form procedural-form module-internal
        module-macro-names given-around name-in? expand-top evaluate node-kids node-export
        node-syn k-form k-binder k-ref atm-lit lv-rib env-levels
        (type fails macro macro-env names syn syns-a marked found levels atms env))
(define align-module (with macros-module align-module))
(import align-module lv-earlier lv-shape)
(define procedural-module (with macros-module procedural-module))
(import procedural-module def-env-is def-env-now! procedurals
        (type procedural def-env clauses pvars))
(define fresh-module (with macros-module fresh-module))
(import fresh-module form-key)
(define parser-module (with macros-module parser-module))
(import parser-module parse-tag p-ok pfail-at syn-datums (type presult))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted)
(define types-module (with macros-module types-module))
(import types-module s-item)
(define scopes-module (with macros-module scopes-module))
(import scopes-module program-scoped)
(define nodes-module (with align-module nodes-module))
(define words-module (with nodes-module words-module))
(import words-module quoting? module-scopes module-outside def-more-none given-of def-of
        desc-alias-item desc-def-at (type def-more))
(import nodes-module symbols-onto)

(define-type pairs (listof (tupleof symbol symbol) acyclic))
;; The trailmark `n` is in `ms`, defined there, or 0.
(define own-mark (->* (symbol marked) int)
  (lambda (n ms)
    (cond ((null? ms) 0)
          ((symbol=? n (extract (car ms) 1)) (extract (car ms) 2))
          (else (own-mark n (cdr ms))))))
;; Procedural macro `n`'s transformer kept by name `i` too: a file's macro,
;; by the name its importer has it by (`macros-imports.fx`'s
;; `by-internal-each`), so that a use by that name runs it, not taken for a
;; `syntax-rules` macro of no clauses.
(define procedural-as! (->* (symbol symbol) unit)
  (lambda (n i)
    (let ((p (procedural-entry n (get procedurals))))
      (if (null? p)
          #u
          (let ((e (car p)))
            (set procedurals (cons (tuple i (extract e 2) (extract e 3) (extract e 4) (extract e 5)
                                          (extract e 6))
                                   (get procedurals))))))))
(define procedural-entry (->* (symbol (listof procedural acyclic)) (listof procedural acyclic))
  (lambda (n ps)
    (cond ((null? ps) nil)
          ((symbol=? n (extract (car ps) 1)) (list (car ps)))
          (else (procedural-entry n (cdr ps))))))
;;; ------------------------------------------------------------ a top-level module's macros

;; A top-level `(define name (module item …))` whose items define macros (`TODO.md` §341, 5, C;
;; `macros.rs`'s `module_syntax_defined`): each defined twice, `§syntax:mK.in:x` for its items, its
;; names as written there (kind 5), and `§syntax:mK:x` for what opens the module, its values
;; reached through `name` (kind 4). The form, each `define-syntax` made its names' `(§module-syntax
;; name made)`, binding none; the name each has inside; and outside (none of a hidden one's): in a
;; list of one, none if the form is no such definition.
(define-type module-syntax (tupleof syn pairs pairs))
(define-type found-syntax (listof (tupleof syn bool) acyclic))
(define module-syntax-defined! (->* (fails syn) (listof module-syntax acyclic))
  (lambda (fail form)
    (let* ((top (begin (set module-scopes nil) (top-syntax-defined! fail form)))
           (w (if (null? top) form (extract (car top) 1)))
           (nested (nested-syntax-defined! fail w (if (null? top) nil (extract (car top) 2)))))
      (cond ((null? nested) top)
            ((null? top) (list (tuple (car nested) (the pairs nil) (the pairs nil))))
            (else (list (tuple (car nested) (extract (car top) 2) (extract (car top) 3))))))))
(define top-syntax-defined! (->* (fails syn) (listof module-syntax acyclic))
  (lambda (fail form)
    (let ((items (proper form)))
      (if (not (and (= (len items) 3) (string=? (head-name form) "define")
                    (syn-symbol? (nth items 1)) (string=? (head-name (nth items 2)) "module")))
          nil
          (let ((found (syntax-items (cdr (proper (nth items 2))) #f)))
            (cond ((null? found) nil)
                  ((not (= (extract (def-env-is) 1) 0))
                   (begin (fail-at fail (string-append "a `module`'s `define-syntax` in a module "
                                                       "file's item: not yet, only in a program")
                                   (extract (car found) 1))
                          nil))
                  (else (list (module-macros-defined! fail form found)))))))))
(define module-macros-defined! (->* (fails syn found-syntax) module-syntax)
  (lambda (fail form found)
    (let* ((items (proper form)) (m (nth items 2)) (mitems (cdr (proper m)))
           (made (module-defined! fail mitems found (string-append "§syntax:m" (get form-key))
                                  (syn-symbol (nth items 1)) (def-more-none) nil
                                  (tuple nil m form (the syns-a nil))))
           (ins (extract made 1)))
      (tuple (mk-list (list (car items) (nth items 1)
                            (mk-list (cons (car (proper m))
                                           (append (items-marked mitems ins) (extract made 3)))
                                     (syn-start m) (syn-end m)))
                      (syn-start form) (syn-end form))
             ins (extract made 2)))))
;; The macros of a module of items `mitems`, its `define-syntax`es `found`, each defined twice,
;; `key.in:x` and `key:x`, where the module is opened its values reached through the path a use
;; came by, or else the global `name` (kind 4, its tag `key`), the names bound around the module,
;; `more`'s, there through its frame, a value its macros' text names, but those `at`'s first names,
;; the macros of the modules around it, refused (`macros.rs`'s `module_macros_defined`); in its
;; items, the module `at`'s second, in form `at`'s third, a template's use of a macro of a module
;; around it, of `enclosing`, that one's as those items have it. The names its items have them by,
;; those what opens it has its shown ones by, and its frame's item, in a list of one if any. The
;; definitions that say the kinds of the descriptions bound around it, `at`'s fourth
;; (`around-desc-defs`): of each that its macros name, its alias in the frame.
(define-type module-at (tupleof names syn syn syns-a))
(define module-defined!
  (->* (fails syns-a found-syntax string symbol def-more pairs module-at)
       (tupleof pairs pairs syns-a))
  (lambda (fail mitems found key name more enclosing at)
    (let* ((ns (item-names-of mitems #f (tuple (the names nil) (the names nil) (the names nil)
                                               (the names nil) (the syns-a nil))))
           (ins (internal-pairs found (string-append key ".in:")))
           (outs (internal-pairs found (string-append key ":")))
           (m (extract at 2))
           (held (frame-held found ns (extract more 1) (extract at 1)))
           (aliases (frame-aliases found ns more (extract at 4) (extract at 3)))
           (frame (if (and (null? held) (null? aliases))
                      '-
                      (§string->symbol (string-append "§frame:"
                                                     (substring key 8 (string-length key))))))
           (h-in (tuple 5 'module (extract ns 1) (the pairs nil) '- (the names nil)
                        (the names nil)
                        (tuple (the names nil) (the names nil) #f
                               (tuple (syn-start m) (syn-end m) (the names nil)) '-
                               (the names nil) (the names nil) (the names nil))))
           (h-out (tuple 4 name (extract ns 2) (the pairs nil) (§string->symbol key)
                         (names-but (extract ns 1) (extract ns 2)) (extract ns 3)
                         (tuple (extract more 1) (extract more 2) (extract more 3)
                                (extract more 4) frame held (extract ns 4)
                                (alias-names aliases))))
           (before (get defined)) (marks-before (get marks)) (env (def-env-is))
           (made (prompt parse-tag
                         (begin (module-macros-each! fail found ins outs h-in h-out (extract ns 1)
                                                     (append ins (pairs-but enclosing ins)))
                                (p-ok nil))
                         (lambda ((r presult)) r))))
      (begin
        (def-env-now! env) (set module-internal nil)
        ;; The names the expander has them by kept; their own, as before.
        (set defined (append (pairs-defined ins (get defined))
                             (append (pairs-defined outs (get defined)) before)))
        (set marks (append (pairs-marked ins (get marks))
                           (append (pairs-marked outs (get marks)) marks-before)))
        (tagcase made (p-err (msg a b) (fail msg a b)) (else y #u))
        (set module-macro-names (append (pair-names ins) (get module-macro-names)))
        (set module-outside (append (outside-pairs ins (shown-pairs found outs))
                                    (get module-outside)))
        (tuple ins (shown-pairs found outs)
               (if (symbol=? frame '-)
                   nil
                   (list (frame-item frame held aliases (extract at 3)))))))))
;; The values a module's frame holds (`macros.rs`'s `module_frame`), its macros `found`, its items
;; defining `ns` (values, shown, descriptions), `around` bound around it, `macros` of those the
;; macros of modules around it: those its macros' text names that it hides, or that are bound
;; around it, not its own, in name order; none if every macro is hidden.
(define frame-held (->* (found-syntax item-names names names) names)
  (lambda (found ns around macros)
    (if (all-hidden? found)
        nil
        (held-sorted (found-symbols found nil) ns around macros nil))))
(define all-hidden? (->* (found-syntax) bool)
  (lambda (fs) (or (null? fs) (and (extract (car fs) 2) (all-hidden? (cdr fs))))))
(define found-symbols (->* (found-syntax names) names)
  (lambda (fs out)
    (if (null? fs) out (found-symbols (cdr fs) (symbols-onto (list (extract (car fs) 1)) out)))))
(define held-sorted (->* (names item-names names names names) names)
  (lambda (xs ns around macros out)
    (if (null? xs)
        out
        (held-sorted (cdr xs) ns around macros
                     (let ((x (car xs)))
                       (if (if (name-in? x (extract ns 1))
                               (not (name-in? x (extract ns 2)))
                               (and (name-in? x around) (not (name-in? x macros))))
                           (name-inserted x out)
                           out))))))
(define name-inserted (->* (symbol names) names)
  (lambda (x ys)
    (cond ((null? ys) (list x))
          ((symbol=? x (car ys)) ys)
          ((string<? (§symbol->string x) (§symbol->string (car ys))) (cons x ys))
          (else (cons (car ys) (name-inserted x (cdr ys)))))))
;; The descriptions a module's frame holds, by their aliases (`macros.rs`'s `module_frame`): of
;; those its macros `found` name, each it defines, `ns`'s, and does not show, or bound around it,
;; `more`'s, whose definition `defs` has, with its alias's item at form `f`'s place
;; (`desc-alias-item`), in name order; none if every macro is hidden.
(define-type aliases (listof (tupleof symbol syn) acyclic))
(define frame-aliases (->* (found-syntax item-names def-more syns-a syn) aliases)
  (lambda (found ns more defs f)
    (if (all-hidden? found) nil (aliases-sorted (found-symbols found nil) ns more defs f nil))))
(define aliases-sorted (->* (names item-names def-more syns-a syn aliases) aliases)
  (lambda (xs ns more defs f out)
    (if (null? xs)
        out
        (aliases-sorted
          (cdr xs) ns more defs f
          (let* ((x (car xs))
                 (def (cond ((name-in? x (extract ns 4)) nil)
                            ((name-in? x (extract ns 3)) (def-of x (extract ns 5)))
                            ((name-in? x (extract more 2)) (def-of x defs))
                            (else nil)))
                 (item (if (null? def) nil (desc-alias-item (car def) (syn-start f) (syn-end f)))))
            (if (null? item) out (alias-inserted x (car item) out)))))))
(define alias-inserted (->* (symbol syn aliases) aliases)
  (lambda (x i ys)
    (cond ((null? ys) (list (tuple x i)))
          ((symbol=? x (extract (car ys) 1)) ys)
          ((string<? (§symbol->string x) (§symbol->string (extract (car ys) 1)))
           (cons (tuple x i) ys))
          (else (cons (car ys) (alias-inserted x i (cdr ys)))))))
(define alias-names (->* (aliases) names)
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 1) (alias-names (cdr xs))))))
(define alias-items (->* (aliases) syns-a)
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 2) (alias-items (cdr xs))))))
;; A module's frame's item, `(define frame (let ((%fr:x x) …) (module (define x %fr:x) …
;; (define-type %ft:t t) …)))`, of values `held` and descriptions' `aliases`, at form `f`'s place.
(define frame-item (->* (symbol names aliases syn) syn)
  (lambda (frame held aliases f)
    (let* ((a (syn-start f)) (b (syn-end f)) (w (lambda ((n string)) (mk-symbol n a b))))
      (mk-list (list (w "#%fx::define") (w (§symbol->string frame))
                     (mk-list (list (w "#%fx::let") (mk-list (frame-binds held a b) a b)
                                    (mk-list (cons (w "#%fx::module")
                                                   (append (frame-defs held a b)
                                                           (alias-items aliases)))
                                             a b))
                              a b))
               a b))))
(define frame-binds (->* (names int int) syns-a)
  (lambda (xs a b)
    (if (null? xs)
        nil
        (let ((x (§symbol->string (car xs))))
          (cons (mk-list (list (mk-symbol (string-append "§fr:" x) a b) (mk-symbol x a b)) a b)
                (frame-binds (cdr xs) a b))))))
(define frame-defs (->* (names int int) syns-a)
  (lambda (xs a b)
    (if (null? xs)
        nil
        (let ((x (§symbol->string (car xs))))
          (cons (mk-list (list (mk-symbol "#%fx::define" a b) (mk-symbol x a b)
                               (mk-symbol (string-append "§fr:" x) a b))
                         a b)
                (frame-defs (cdr xs) a b))))))
;; Of `ps`, those whose name `qs` has not.
(define pairs-but (->* (pairs pairs) pairs)
  (lambda (ps qs)
    (cond ((null? ps) nil)
          ((null? (internal-of (extract (car ps) 1) qs)) (cons (car ps) (pairs-but (cdr ps) qs)))
          (else (pairs-but (cdr ps) qs)))))
;; Each of `ins`' second, with the name `shown` has its first by, `-` if none.
(define outside-pairs (->* (pairs pairs) pairs)
  (lambda (ins shown)
    (if (null? ins)
        nil
        (let ((o (internal-of (extract (car ins) 1) shown)))
          (cons (tuple (extract (car ins) 2) (if (null? o) '- (car o)))
                (outside-pairs (cdr ins) shown))))))
;; Each item of `found`'s macros defined, both ways, in order; the earlier
;; by their own names too, for the templates after them.
(define module-macros-each!
  (->* (fails found-syntax pairs pairs def-env def-env names pairs) unit)
  (lambda (fail found ins outs h-in h-out values around)
    (if (null? found)
        #u
        (let* ((x (extract (car found) 1)) (ns (syntax-names x)))
          (begin
            (cond ((not (null? (procedural-form x)))
                   (fail-at fail (string-append "`" (§symbol->string (car ns)) "`: a `module`'s "
                                                "procedural macro, not yet")
                            x))
                  ((not (null? (names-in ns values)))
                   (fail-at fail (string-append "`" (§symbol->string (car (names-in ns values)))
                                                "` is defined twice in this module, as a value "
                                                "and as a macro")
                            x))
                  ((alias-form? x) (module-alias-checked fail x (car ns) ins values))
                  (else #u))
            (if (or (alias-form? x) (not (null? (trailmark-form x)))
                    (not (null? (syntax-type-form x))))
                (module-one-defined! fail x (car ns) ins outs h-in)
                (module-rules-defined! fail x ns ins outs h-in h-out around))
            (module-macros-each! fail (cdr found) ins outs h-in h-out values around))))))
;; A `syntax-rules` item's macros, `ns`, defined both ways; inside, a template's use of a macro of
;; `around` that one's.
(define module-rules-defined! (->* (fails syn names pairs pairs def-env def-env pairs) unit)
  (lambda (fail x ns ins outs h-in h-out around)
    (begin
      (def-env-now! h-out) (set module-internal outs)
      (let ((out (begin (define-macro fail x nil) (macros-named ns))))
        (begin
          (def-env-now! h-in) (set module-internal around)
          (define-macro fail x nil)
          (if (typed-holes? (macros-named ns))
              (fail-at fail "a `module`'s macro whose parts are typed, not yet" x)
              #u)
          (set defined (append (internal-defined ns ins (macros-named ns))
                               (append (internal-defined ns outs out) (get defined)))))))))
;; A trailmark, a syntax type or an alias `x` of the module's, `n`: one binding, the same inside
;; and out, but an alias of another of the module's macros, that one's where the module is opened.
(define module-one-defined! (->* (fails syn symbol pairs pairs def-env) unit)
  (lambda (fail x n ins outs h-in)
    (begin
      (def-env-now! h-in) (set module-internal ins)
      (define-macro fail x nil)
      (let ((i (car (internal-of n ins))) (o (car (internal-of n outs)))
            (m (macro-of n (get defined))))
        (if (null? m)
            (let ((k (own-mark n (get marks))))
              (set marks (cons (tuple i k) (cons (tuple o k) (get marks)))))
            (let ((opened (if (alias-form? x) (alias-opened (alias-target x) outs) nil)))
              (begin
                (procedural-as! n i) (procedural-as! n o)
                (set defined (cons (tuple i (car m))
                                   (cons (tuple o (if (null? opened) (car m) (car opened)))
                                         (get defined)))))))))))
(define alias-target (->* (syn) symbol) (lambda (x) (syn-symbol (nth (proper x) 2))))
(define alias-opened (->* (symbol pairs) (listof macro acyclic))
  (lambda (t outs)
    (let ((o (internal-of t outs))) (if (null? o) nil (macro-of (car o) (get defined))))))
;; Alias `x`, `n`, of no value of the module's `values`, nor of a macro of the module's defined
;; after it.
(define module-alias-checked (->* (fails syn symbol pairs names) unit)
  (lambda (fail x n ins values)
    (let* ((o (alias-target x)) (old (§symbol->string o)) (i (internal-of o ins)))
      (cond ((name-in? o values)
             (fail-at fail (string-append "`" old "` is a value of this module, which no macro's "
                                          "name stands for")
                      x))
            ((and (not (null? i)) (null? (macro-of (car i) (get defined)))
                  (= (own-mark (car i) (get marks)) 0))
             (fail-at fail (string-append "`" (§symbol->string n) "`: `" old "` is a macro of this "
                                          "module defined after it, and an alias stands for what "
                                          "its name is bound to where it is defined")
                      x))
            (else #u)))))
;; Each of `ps`' second, its trailmark as `ms` has it.
(define pairs-marked (->* (pairs marked) marked)
  (lambda (ps ms)
    (if (null? ps)
        nil
        (let ((k (own-mark (extract (car ps) 2) ms)))
          (if (= k 0)
              (pairs-marked (cdr ps) ms)
              (cons (tuple (extract (car ps) 2) k) (pairs-marked (cdr ps) ms)))))))
(define macros-named (->* (names) (listof macro acyclic))
  (lambda (ns)
    (if (null? ns) nil (append (macro-of (car ns) (get defined)) (macros-named (cdr ns))))))
;; Each of `ns`, by the name `ps` gives it, its macro of `ms`.
(define internal-defined (->* (names pairs (listof macro acyclic)) macro-env)
  (lambda (ns ps ms)
    (if (or (null? ns) (null? ms))
        nil
        (let ((i (internal-of (car ns) ps)))
          (if (null? i)
              (internal-defined (cdr ns) ps (cdr ms))
              (cons (tuple (car i) (car ms)) (internal-defined (cdr ns) ps (cdr ms))))))))
;; Each of `ps`' second, its macro as `ms` has it under its first.
(define pairs-defined (->* (pairs macro-env) macro-env)
  (lambda (ps ms)
    (if (null? ps)
        nil
        (let ((m (macro-of (extract (car ps) 2) ms)))
          (if (null? m)
              (pairs-defined (cdr ps) ms)
              (cons (tuple (extract (car ps) 2) (car m)) (pairs-defined (cdr ps) ms)))))))
(define typed-holes? (->* ((listof macro acyclic)) bool)
  (lambda (ms)
    (and (not (null? ms))
         (or (clauses-typed? (extract (car ms) 2)) (typed-holes? (cdr ms))))))
(define clauses-typed? (->* (clauses) bool)
  (lambda (cs)
    (and (not (null? cs)) (or (pvars-typed? (extract (car cs) 4)) (clauses-typed? (cdr cs))))))
(define pvars-typed? (->* (pvars) bool)
  (lambda (ps)
    (and (not (null? ps))
         (or (not (null? (extract (extract (car ps) 2) 4))) (pvars-typed? (cdr ps))))))
;; A module's items' `define-syntax`s and `define-syntax-rec`s, a `hide`'s
;; within, each with whether it is hidden.
(define syntax-items (->* (syns-a bool) found-syntax)
  (lambda (xs hidden)
    (if (null? xs)
        nil
        (let ((h (head-name (car xs))) (rest (syntax-items (cdr xs) hidden)))
          (cond ((or (string=? h "define-syntax") (string=? h "define-syntax-rec"))
                 (cons (tuple (car xs) hidden) rest))
                ((string=? h "hide") (append (syntax-items (cdr (proper (car xs))) #t) rest))
                (else rest))))))
;; Each name `found` defines, with its name `prefix` and it make.
(define internal-pairs (->* (found-syntax string) pairs)
  (lambda (found prefix)
    (if (null? found)
        nil
        (append (prefixed (syntax-names (extract (car found) 1)) prefix)
                (internal-pairs (cdr found) prefix)))))
(define prefixed (->* (names string) pairs)
  (lambda (ns prefix)
    (if (null? ns)
        nil
        (cons (tuple (car ns) (§string->symbol (string-append prefix (§symbol->string (car ns)))))
              (prefixed (cdr ns) prefix)))))
(define pair-names (->* (pairs) names)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 1) (pair-names (cdr ps))))))
;; Of `outs`, those not of a hidden item's of `found`.
(define shown-pairs (->* (found-syntax pairs) pairs)
  (lambda (found outs)
    (if (null? found)
        nil
        (append (if (extract (car found) 2)
                    nil
                    (prefixed-of (syntax-names (extract (car found) 1)) outs))
                (shown-pairs (cdr found) outs)))))
(define prefixed-of (->* (names pairs) pairs)
  (lambda (ns ps)
    (if (null? ns)
        nil
        (let ((i (internal-of (car ns) ps)))
          (if (null? i)
              (prefixed-of (cdr ns) ps)
              (cons (tuple (car ns) (car i)) (prefixed-of (cdr ns) ps)))))))
(define names-in (->* (names names) names)
  (lambda (ns xs)
    (cond ((null? ns) nil)
          ((name-in? (car ns) xs) (cons (car ns) (names-in (cdr ns) xs)))
          (else (names-in (cdr ns) xs)))))
(define names-but (->* (names names) names)
  (lambda (ns xs)
    (cond ((null? ns) nil)
          ((name-in? (car ns) xs) (names-but (cdr ns) xs))
          (else (cons (car ns) (names-but (cdr ns) xs))))))
;; Module items `xs`, each `define-syntax` made its names' `(§module-syntax
;; name made)`, `ps` the names they are made, a `hide`'s within.
(define items-marked (->* (syns-a pairs) syns-a)
  (lambda (xs ps)
    (if (null? xs)
        nil
        (let* ((x (car xs)) (h (head-name x)) (rest (items-marked (cdr xs) ps)))
          (cond ((or (string=? h "define-syntax") (string=? h "define-syntax-rec"))
                 (append (marks-made (syntax-names x) ps (syn-start x) (syn-end x)) rest))
                ((string=? h "hide")
                 (cons (mk-list (cons (car (proper x)) (items-marked (cdr (proper x)) ps))
                                (syn-start x) (syn-end x))
                       rest))
                (else (cons x rest)))))))
(define marks-made (->* (names pairs int int) syns-a)
  (lambda (ns ps a b)
    (if (null? ns)
        nil
        (cons (mk-list (list (mk-symbol "§module-syntax" a b)
                             (mk-symbol (§symbol->string (car ns)) a b)
                             (mk-symbol (§symbol->string (car (internal-of (car ns) ps))) a b))
                       a b)
              (marks-made (cdr ns) ps a b)))))
;; `out`, a form `module-syntax-defined!` made, expanded: each `(§module-syntax name inside)` made
;; `(§module-syntax name made)`, `outs` the names what opens the module has them by, which its
;; shape reads; none of a hidden one, nor a `hide` left empty (`module_syntax_written`).
(define module-syntax-written (->* (syn pairs) syn)
  (lambda (out outs)
    (let ((items (proper out)))
      (if (not (= (len items) 3))
          out
          (let ((m (nth items 2)))
            (mk-list (list (car items) (nth items 1)
                           (mk-list (cons (car (proper m)) (items-remarked (cdr (proper m)) outs))
                                    (syn-start m) (syn-end m)))
                     (syn-start out) (syn-end out)))))))
(define items-remarked (->* (syns-a pairs) syns-a)
  (lambda (xs outs)
    (if (null? xs)
        nil
        (let* ((x (car xs)) (h (head-name x)) (rest (items-remarked (cdr xs) outs)))
          (cond ((string=? h "§module-syntax")
                 (let* ((l (proper x)) (o (internal-of (syn-symbol (nth l 1)) outs)))
                   (if (null? o)
                       rest
                       (cons (mk-list (list (car l) (nth l 1)
                                            (mk-symbol (§symbol->string (car o)) (syn-start x)
                                                       (syn-end x)))
                                      (syn-start x) (syn-end x))
                             rest))))
                ((string=? h "hide")
                 (let ((inner (items-remarked (cdr (proper x)) outs)))
                   (if (null? inner)
                       rest
                       (cons (mk-list (cons (car (proper x)) inner) (syn-start x) (syn-end x))
                             rest))))
                (else (cons x rest)))))))
;; The values a module's items `xs` define, those not hidden, and its
;; descriptions, onto `out`'s (`macros.rs`'s `module_item_names`).
;; A module's items' names (`macros.rs`'s `ItemNames`): its values, those it shows, its
;; descriptions, those it shows, and their definitions.
(define-type item-names (tupleof names names names names syns-a))
(define item-names-of (->* (syns-a bool item-names) item-names)
  (lambda (xs hidden out)
    (if (null? xs) out (item-names-of (cdr xs) hidden (item-names-one (car xs) hidden out)))))
(define item-names-one (->* (syn bool item-names) item-names)
  (lambda (x hidden out)
    (let* ((l (proper x)) (rest (if (null? l) nil (cdr l))) (h (plain-word (head-name x)))
           (vals (cond ((or (string=? h "define") (string=? h "define*")
                            (string=? h "define-syscall") (string=? h "define-optional-syscall"))
                        (if (and (not (null? rest)) (syn-symbol? (car rest)))
                            (list (syn-symbol (car rest)))
                            nil))
                       ((string=? h "define-rec") (named-each rest))
                       ;; Its conversions, values of its items the module never gives.
                       ((string=? h "define-generative") (conversions rest))
                       (else nil)))
           (descs (if (and (not (null? rest))
                           (or (string=? h "define-type") (string=? h "define-effect")
                               (string=? h "define-generative") (string=? h "define-convention")))
                      (named-each (list (car rest)))
                      nil)))
      (cond
        ((string=? h "hide") (item-names-of rest #t out))
        ((string=? h "define-datatypes") (group-names-of x rest hidden out))
        ((and (string=? h "define-datatype") (not (null? rest)))
         (datatype-names-of x rest hidden out))
        (else
          (tuple (append vals (extract out 1))
                 (if (or hidden (string=? h "define-generative"))
                     (extract out 2)
                     (append vals (extract out 2)))
                 (append descs (extract out 3))
                 (if hidden (extract out 4) (append descs (extract out 4)))
                 (if (null? descs) (extract out 5) (cons x (extract out 5)))))))))
;; A group's members `ms`, each as its datatype's own definition.
(define group-names-of (->* (syn syns-a bool item-names) item-names)
  (lambda (x ms hidden out)
    (if (null? ms)
        out
        (let ((l (proper (car ms))))
          (group-names-of
           x (cdr ms) hidden
           (if (null? l)
               out
               (datatype-names-of (mk-list (cons (car (proper x)) l) (syn-start x) (syn-end x))
                                  l hidden out)))))))
;; The names a datatype's definition `x`, of head and variants `rest`, defines: its constructors,
;; its type; its conversions, which its module never gives, as a generative type's.
(define datatype-names-of (->* (syn syns-a bool item-names) item-names)
  (lambda (x rest hidden out)
    (let* ((parts (if (null? rest) rest (cdr rest)))
           (vals (named-each (lists-in parts))) (descs (named-each (list (car rest)))))
      (tuple (append vals (append (conversions parts) (extract out 1)))
             (if hidden (extract out 2) (append vals (extract out 2)))
             (append descs (extract out 3))
             (if hidden (extract out 4) (append descs (extract out 4)))
             (if (null? descs) (extract out 5) (cons x (extract out 5)))))))
(define lists-in (->* (syns-a) syns-a)
  (lambda (xs)
    (cond ((null? xs) nil) ((null? (proper (car xs))) (lists-in (cdr xs)))
          (else (cons (car xs) (lists-in (cdr xs)))))))
;; A `define-generative`'s conversions, of its parts `xs`: `#:seal up #:unseal down`'s.
(define conversions (->* (syns-a) names)
  (lambda (xs)
    (cond ((or (null? xs) (null? (cdr xs))) nil)
          ((and (conversion-word? (car xs)) (syn-symbol? (car (cdr xs))))
           (cons (syn-symbol (car (cdr xs))) (conversions (cdr (cdr xs)))))
          (else (conversions (cdr xs))))))
(define conversion-word? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (atom (d a b x)
        (and (keyword? d)
             (or (symbol=? (keyword->symbol d) 'seal) (symbol=? (keyword->symbol d) 'unseal))))
      (else y #f))))
(define plain-word (->* (string) string)
  (lambda (h)
    (if (and (> (string-length h) 6) (string=? (substring h 0 6) "#%fx::"))
        (substring h 6 (string-length h))
        h)))
;; Each of `xs`' name: a name's, or a list's head's.
(define named-each (->* (syns-a) names)
  (lambda (xs)
    (cond ((null? xs) nil)
          ((syn-symbol? (car xs)) (cons (syn-symbol (car xs)) (named-each (cdr xs))))
          ((and (not (null? (proper (car xs)))) (syn-symbol? (car (proper (car xs)))))
           (cons (syn-symbol (car (proper (car xs)))) (named-each (cdr xs))))
          (else (named-each (cdr xs))))))
;; Form `x` expanded (`expand-top`); a top-level module's, of `ms`, its items
;; with its macros, and made as `module-syntax-written` makes it.
(define module-expanded (->* (fails syn (listof module-syntax acyclic)) syns-a)
  (lambda (fail x ms)
    (if (null? ms)
        (expand-top fail x)
        (let* ((around (get given-around))
               (r (prompt parse-tag
                          (begin (set given-around (extract (car ms) 2))
                                 (set module-made (expand-top pfail-at x))
                                 (p-ok nil))
                          (lambda ((r presult)) r))))
          (begin (set given-around around)
                 (tagcase r (p-err (msg a b) (fail msg a b)) (else y #u))
                 (nested-remarked-each
                  (if (null? (extract (car ms) 2))
                      (get module-made)
                      (written-each (get module-made) (extract (car ms) 3)))))))))
(define module-made (ref syns-a rs) (new nil))
(define written-each (->* (syns-a pairs) syns-a)
  (lambda (xs outs)
    (if (null? xs) nil (cons (module-syntax-written (car xs) outs) (written-each (cdr xs) outs)))))
;; Whether a top-level module gives macros (`module-macro-names`).
(define module-macros? (->* () bool) (lambda () (not (null? (get module-macro-names)))))
;;; ------------------------------------------------------------ a `module`'s macros elsewhere

;; Program's top-level form `form`: each `module` in it that defines macros, but a top-level
;; `define`'s own, whose items have its macros by `top`, its macros defined, outermost first,
;; `§syntax:mK.J.in:x` and `§syntax:mK.J:x`, `J` its place among them (`macros.rs`'s
;; `modules_syntax_nested`): in force in its items, by their scope (`module-scopes`), and where the
;; module is opened through the path a use came by (kind 4), a name bound around the module refused
;; there, which its walk says, a probe put last in its items to ask, `(define §module-probe
;; §module-around)`. The form so made, its `define-syntax`es `(§module-syntax x inside)`, in a list
;; of one; none if it has no such `module`.
(define nested-syntax-defined! (->* (fails syn pairs) syns-a)
  (lambda (fail form top)
    (let ((cands (reverse (nested-modules form (top-place form top) nil))))
      (cond ((null? cands) nil)
            ((not (= (extract (def-env-is) 1) 0))
             (begin (fail-at fail (string-append "a `module`'s `define-syntax` in a module file's "
                                                 "item: not yet, only in a program")
                             (car cands))
                    nil))
            (else
             (let* ((w (program-scoped fail (s-item) (modules-made form (placed-none cands) #t) #t
                                       nil))
                    (tops (form-binders fail (extract w 1) form))
                    (made (nested-each fail cands cands (extract w 2) tops top form 0 nil)))
               (list (modules-made form made #f))))))))
(define-type placed-pairs (listof (tupleof int int pairs syns-a) acyclic))
;; Form `form` with each `module` in it that defines macros probed, as `nested-syntax-defined!`
;; walks it, in a list of one; none if it has no such `module`. Its walk shapes what a module
;; opened around one gives (`macros-shapes.fx`'s `probe-given!`).
(define modules-probed (->* (syn) syns-a)
  (lambda (form)
    (let ((cs (nested-modules form (tuple -1 -1) nil)))
      (if (null? cs) nil (list (modules-made form (placed-none cs) #t))))))
;; The place of a top-level `define`'s module, `form`'s, whose macros are `top`; else none.
(define top-place (->* (syn pairs) (tupleof int int))
  (lambda (form top)
    (if (null? top)
        (tuple -1 -1)
        (let ((m (nth (proper form) 2))) (tuple (syn-start m) (syn-end m))))))
;; Each `module` in `s` that defines macros, but the one at `skip`, outside a quoted datum or a
;; macro's definition, onto `out`, the last first.
(define nested-modules (->* (syn (tupleof int int) syns-a) syns-a)
  (lambda (s skip out)
    (tagcase s
      (lst (items d a b x) (nested-in s items skip out))
      (dotted (items t d a b x)
        (if (unread-head? (head-name s)) out (nested-modules t skip (nested-in s items skip out))))
      (else y out))))
(define nested-in (->* (syn syns-a (tupleof int int) syns-a) syns-a)
  (lambda (s items skip out)
    (let ((h (head-name s)))
      (if (unread-head? h)
          out
          (nested-each-syn items skip
                           (if (and (string=? h "module")
                                    (not (and (= (syn-start s) (extract skip 1))
                                              (= (syn-end s) (extract skip 2))))
                                    (not (null? (syntax-items (cdr items) #f))))
                               (cons s out)
                               out))))))
(define unread-head? (->* (string) bool)
  (lambda (h)
    (or (string=? h "quote") (string=? h "quasiquote") (string=? h "§datum")
        (string=? h "define-syntax") (string=? h "define-syntax-rec")
        (string=? h "begin-for-syntax"))))
(define nested-each-syn (->* (syns-a (tupleof int int) syns-a) syns-a)
  (lambda (xs skip out)
    (if (null? xs) out (nested-each-syn (cdr xs) skip (nested-modules (car xs) skip out)))))
(define placed-none (->* (syns-a) placed-pairs)
  (lambda (ms)
    (if (null? ms)
        nil
        (cons (tuple (syn-start (car ms)) (syn-end (car ms)) (the pairs nil) (the syns-a nil))
              (placed-none (cdr ms))))))
;; `s`, each `module` `made` places in it its items made: if `probe`, its `define-syntax`es
;; `(§module-syntax x x)`, which bind no name, and the probe last; else its macros by the names its
;; items have them by, `made`'s, and its frame's item last, if any.
(define modules-made (->* (syn placed-pairs bool) syn)
  (lambda (s made probe)
    (tagcase s
      (lst (items d a b x)
        (if (quoting? items)
            s
            (let ((xs (made-each items made probe)) (ins (placed-of a b made)))
              (if (and (not (null? ins)) (string=? (head-name s) "module"))
                  (let ((ys (cons (car xs)
                                  (if probe
                                      (append (items-marked (cdr xs) (self-pairs (cdr xs)))
                                              (list (probe-item (car xs))))
                                      (append (items-marked (cdr xs) (extract (car ins) 3))
                                              (extract (car ins) 4))))))
                    (lst ys (syn-datums ys) a b x))
                  (lst xs (syn-datums xs) a b x)))))
      (dotted (items t d a b x)
        (if (quoting? items)
            s
            (let ((xs (made-each items made probe)))
              (dotted xs (modules-made t made probe) (syn-datums xs) a b x))))
      (else y s))))
(define made-each (->* (syns-a placed-pairs bool) syns-a)
  (lambda (xs made probe)
    (if (null? xs) nil (cons (modules-made (car xs) made probe) (made-each (cdr xs) made probe)))))
(define placed-of (->* (int int placed-pairs) placed-pairs)
  (lambda (a b made)
    (cond ((null? made) nil)
          ((and (= a (extract (car made) 1)) (= b (extract (car made) 2))) (list (car made)))
          (else (placed-of a b (cdr made))))))
;; Each macro's name module items `xs` define, with itself.
(define self-pairs (->* (syns-a) pairs)
  (lambda (xs) (selves (syntax-items xs #f))))
(define selves (->* (found-syntax) pairs)
  (lambda (fs)
    (if (null? fs) nil (append (self-each (syntax-names (extract (car fs) 1))) (selves (cdr fs))))))
(define self-each (->* (names) pairs)
  (lambda (ns) (if (null? ns) nil (cons (tuple (car ns) (car ns)) (self-each (cdr ns))))))
(define probe-item (->* (syn) syn)
  (lambda (h)
    (let ((a (syn-start h)) (b (syn-end h)))
      (mk-list (list (mk-symbol "define" a b) (mk-symbol "§module-probe" a b)
                     (mk-symbol "§module-around" a b))
               a b))))
;; The binders form `x`'s definitions bind, its root `root`'s export (`hygiene.rs`'s `top`).
(define form-binders (->* (fails int syn) (listof int acyclic))
  (lambda (fail root x)
    (tagcase (node-kids root)
      (k-form (f)
        (let ((e (node-export f)))
          (if (null? e)
              nil
              (levels-binders (evaluate fail (extract (car e) 1) (extract (car e) 2) x)))))
      (else y nil))))
(define levels-binders (->* (levels) (listof int acyclic))
  (lambda (ls)
    (if (null? ls)
        nil
        (append (tagcase (car ls) (lv-rib (as) (atms-binders as)) (else y nil))
                (levels-binders (cdr ls))))))
(define atms-binders (->* (atms) (listof int acyclic))
  (lambda (as)
    (if (null? as)
        nil
        (append (tagcase (car as) (atm-lit (b d) (list b)) (else y nil)) (atms-binders (cdr as))))))
;; Each of `cs`, `all`'s, from the `k`th, its macros defined, onto `made`: what is bound around it
;; its probe's environment in `found` says, but `tops`, the form's own; those of the modules
;; around it, `top`'s too, in force in its items; its frame's item, at form `form`'s place.
(define nested-each
  (->* (fails syns-a syns-a found (listof int acyclic) pairs syn int placed-pairs) placed-pairs)
  (lambda (fail cs all found tops top form k made)
    (if (null? cs)
        made
        (let* ((m (car cs)) (a (syn-start m)) (b (syn-end m))
               (env (probe-env (syn-start (car (proper m))) found))
               (more (if (null? env)
                         (tuple (the names nil) (the names nil) #t (extract (def-more-none) 4) '-
                                (the names nil) (the names nil) (the names nil))
                         (around-levels (env-levels (car env)) m tops (def-more-none))))
               (gms (if (null? env) nil (around-given-macros (env-levels (car env)) m)))
               (macros (append (pair-names top) (append (enclosing-names m all) gms)))
               (more (tuple (append macros (extract more 1)) (extract more 2) (extract more 3)
                            (extract more 4) (extract more 5) (extract more 6) (extract more 7)
                            (extract more 8)))
               (defs (if (null? env) nil (around-desc-defs (env-levels (car env)) m tops form nil)))
               (items (cdr (proper m)))
               (r (module-defined! fail items (syntax-items items #f)
                                   (string-append "§syntax:m" (get form-key) "." (int->string k))
                                   '- more (append (enclosing-pairs a b made) top)
                                   (tuple macros m form defs))))
          (begin (set module-scopes (cons (tuple a b (extract r 1)) (get module-scopes)))
                 (nested-each fail (cdr cs) all found tops top form (+ k 1)
                              (cons (tuple a b (extract r 1) (extract r 3)) made)))))))
;; The environment of the probe of the module whose head starts at `a`, in a list of one.
(define probe-env (->* (int found) (listof env acyclic))
  (lambda (a fs)
    (cond ((null? fs) nil)
          ((let ((at (extract (car fs) 1)))
             (and (= (syn-start (node-syn at)) a)
                  (tagcase (node-kids at)
                    (k-ref (n d free) (symbol=? n '§module-around))
                    (else y #f))))
           (list (extract (car fs) 2)))
          (else (probe-env a (cdr fs))))))
(define within-syn? (->* (syn syn) bool)
  (lambda (s m) (and (<= (syn-start m) (syn-start s)) (<= (syn-end s) (syn-end m)))))
;; What levels `ls` bind around module `m` onto `out`: a binder's name, a value's or a
;; description's, but those of `tops` and those in `m`; whether a module opened there may give any.
(define around-levels (->* (levels syn (listof int acyclic) def-more) def-more)
  (lambda (ls m tops out)
    (if (null? ls)
        out
        (around-levels
          (cdr ls) m tops
          (tagcase (car ls)
            (lv-rib (as) (around-atms as m tops out))
            (lv-earlier (as) (around-atms as m tops out))
            (lv-shape (n)
              (let ((g (given-of (node-syn n))))
                (cond ((within-syn? (node-syn n) m) out)
                      ;; Its shape known: what it gives, as a binder there.
                      ((not (null? g))
                       (tuple (append (extract (car g) 3) (extract out 1))
                              (append (extract (car g) 5) (extract out 2)) (extract out 3)
                              (extract out 4) (extract out 5) (extract out 6) (extract out 7)
                              (extract out 8)))
                      (else (tuple (extract out 1) (extract out 2) #t (extract out 4)
                                   (extract out 5) (extract out 6) (extract out 7)
                                   (extract out 8))))))
            (else y out))))))
;; The macros' names the modules opened around module `m` give, by levels `ls`, their shapes known.
(define around-given-macros (->* (levels syn) names)
  (lambda (ls m)
    (if (null? ls)
        nil
        (append (tagcase (car ls)
                  (lv-shape (n)
                    (let ((g (given-of (node-syn n))))
                      (if (or (null? g) (within-syn? (node-syn n) m))
                          nil
                          (pair-names (extract (car g) 4)))))
                  (else y nil))
                (around-given-macros (cdr ls) m)))))
(define around-atms (->* (atms syn (listof int acyclic) def-more) def-more)
  (lambda (as m tops out)
    (if (null? as)
        out
        (around-atms
          (cdr as) m tops
          (tagcase (car as)
            (atm-lit (b d)
              (tagcase (node-kids b)
                (k-binder (n e)
                  (cond ((or (within-syn? (node-syn b) m) (int-member? b tops)) out)
                        (d (tuple (extract out 1) (cons n (extract out 2)) (extract out 3)
                                  (extract out 4) (extract out 5) (extract out 6) (extract out 7)
                                  (extract out 8)))
                        (else (tuple (cons n (extract out 1)) (extract out 2) (extract out 3)
                                     (extract out 4) (extract out 5) (extract out 6)
                                     (extract out 7) (extract out 8)))))
                (else y out)))
            (else y out))))))
;; The definitions that say the kinds of the descriptions levels `ls` bind around module `m`,
;; but those of `tops`, the innermost of each name, in form `form` (`desc-def-at`), onto `out`
;; (`macros.rs`'s `around_desc_def`); `-` for a name whose innermost binder has none.
(define around-desc-defs (->* (levels syn (listof int acyclic) syn syns-a) syns-a)
  (lambda (ls m tops form out)
    (if (null? ls)
        out
        (around-desc-defs
          (cdr ls) m tops form
          (tagcase (car ls)
            (lv-rib (as) (desc-defs-atms as m tops form out))
            (lv-earlier (as) (desc-defs-atms as m tops form out))
            ;; A module opened there, its shape known: each description it gives, of the kind
            ;; the shape carries (`given-of`); `(n)` of one whose kind it has not.
            (lv-shape (k)
              (let ((g (given-of (node-syn k))))
                (if (or (null? g) (within-syn? (node-syn k) m))
                    out
                    (desc-defs-given (extract (car g) 5) (extract (car g) 6) out))))
            (else y out))))))
(define desc-defs-given (->* (names syns-a syns-a) syns-a)
  (lambda (ns kinds out)
    (cond ((null? ns) out)
          ((not (null? (def-of (car ns) out))) (desc-defs-given (cdr ns) kinds out))
          (else (desc-defs-given
                  (cdr ns) kinds
                  (cons (let ((k (def-of (car ns) kinds)))
                          (if (null? k)
                              (mk-list (list (mk-symbol (§symbol->string (car ns)) 0 0)) 0 0)
                              (car k)))
                        out))))))
(define desc-defs-atms (->* (atms syn (listof int acyclic) syn syns-a) syns-a)
  (lambda (as m tops form out)
    (if (null? as)
        out
        (desc-defs-atms
          (cdr as) m tops form
          (tagcase (car as)
            (atm-lit (b d)
              (tagcase (node-kids b)
                (k-binder (n e)
                  (if (or (not d) (within-syn? (node-syn b) m) (int-member? b tops)
                          (not (null? (def-of n out))))
                      out
                      (let ((f (desc-def-at form (syn-start (node-syn b)) n)))
                        (cons (if (null? f) (mk-list (list (node-syn b)) 0 0) (car f)) out))))
                (else y out)))
            (else y out))))))
(define int-member? (->* (int (listof int acyclic)) bool)
  (lambda (k ks) (and (not (null? ks)) (or (= k (car ks)) (int-member? k (cdr ks))))))
;; The macros' names of the modules of `all` around `m`.
(define enclosing-names (->* (syn syns-a) names)
  (lambda (m all)
    (cond ((null? all) nil)
          ((and (not (eq? (car all) m)) (within-syn? m (car all)))
           (append (pair-names (self-pairs (cdr (proper (car all)))))
                   (enclosing-names m (cdr all))))
          (else (enclosing-names m (cdr all))))))
;; Of `made`, the innermost first, the macros of those around `a`..`b`, as their items have them.
(define enclosing-pairs (->* (int int placed-pairs) pairs)
  (lambda (a b made)
    (cond ((null? made) nil)
          ((and (<= (extract (car made) 1) a) (<= b (extract (car made) 2)))
           (append (extract (car made) 3) (enclosing-pairs a b (cdr made))))
          (else (enclosing-pairs a b (cdr made))))))
;; Forms `xs`, a form's expansion: each `module`'s `(§module-syntax x inside)` made `(§module-syntax
;; x made)`, `made` the name what opens it has the macro by, none of a hidden one
;; (`modules_syntax_remarked`), where the form has such a `module`.
(define nested-remarked-each (->* (syns-a) syns-a)
  (lambda (xs) (if (null? (get module-scopes)) xs (remarked-each xs))))
(define remarked-each (->* (syns-a) syns-a)
  (lambda (xs) (if (null? xs) nil (cons (nested-remarked (car xs)) (remarked-each (cdr xs))))))
(define nested-remarked (->* (syn) syn)
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (if (quoting? items)
            s
            (let ((xs (remarked-each items)))
              (if (string=? (head-name s) "module")
                  (let ((ys (cons (car xs) (outside-remarked (cdr xs)))))
                    (lst ys (syn-datums ys) a b x))
                  (lst xs (syn-datums xs) a b x)))))
      (dotted (items t d a b x)
        (if (quoting? items)
            s
            (let ((xs (remarked-each items)))
              (dotted xs (nested-remarked t) (syn-datums xs) a b x))))
      (else y s))))
(define outside-remarked (->* (syns-a) syns-a)
  (lambda (xs)
    (if (null? xs)
        nil
        (let* ((x (car xs)) (h (head-name x)) (rest (outside-remarked (cdr xs))))
          (cond ((string=? h "§module-syntax")
                 (let* ((l (proper x))
                        (o (if (and (= (len l) 3) (syn-symbol? (nth l 2)))
                               (internal-of (syn-symbol (nth l 2)) (get module-outside))
                               nil)))
                   (cond ((null? o) (cons x rest))
                         ((symbol=? (car o) '-) rest)
                         (else (cons (mk-list (list (car l) (nth l 1)
                                                    (mk-symbol (§symbol->string (car o))
                                                               (syn-start x) (syn-end x)))
                                              (syn-start x) (syn-end x))
                                     rest)))))
                ((string=? h "hide")
                 (let ((inner (outside-remarked (cdr (proper x)))))
                   (if (null? inner)
                       rest
                       (cons (mk-list (cons (car (proper x)) inner) (syn-start x) (syn-end x))
                             rest))))
                (else (cons x rest)))))))
