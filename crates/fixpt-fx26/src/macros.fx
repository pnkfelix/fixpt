;;; Typed hygienic macros, in FX-26: the expander of the front end written in FX-26, as the Rust one
;;; is (`macros.rs`, `docs/research/typed-macros.md`): a `define-syntax` checked against its
;;; signature (Herman's rules) and defined, and each use of a macro expanded by transcription, the
;;; template's binders made fresh, its free names the top level's, through `#%toplevel`. Its parts:
;;; `macros-types.fx`, the syntax types; `macros-align.fx`, syntax aligned with them and the macros
;;; defined; `macros-files.fx`, what it reads of files and the forms ahead. The parser runs it on
;;; each top-level form before anything else sees it (`parse-tops`); how it fails is the parser's
;;; (`fails`).

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
;; Signatures inferred (`macros-solve.fx`, on `macros-infer.fx`), which loads the rest.
(define defines-module ((proj (load-module "fx26:macros-defines.fx") rs re rm rc rp)))
(define procedural-module (with defines-module procedural-module))
(import defines-module inner-fit! syn-names syntax-kept!)
(define solve-module (with procedural-module solve-module))
(define infer-module (with solve-module infer-module))
(define files-module (with infer-module files-module))
(define exports-module (with files-module exports-module))
(define match-module (with exports-module match-module))
(define groups-module (with match-module groups-module))
(import groups-module groups-of aligned-heads)
(define scopes-module (with exports-module scopes-module))
(define align-module (with files-module align-module))
(define nodes-module (with align-module nodes-module))
(define worlds-module (with align-module worlds-module))
(import worlds-module worlds-report! worlds-begin! worlds-refused! pending-count (type groups))
(import nodes-module earlier-on! clause-aligned earlier-saved earlier-begin! earlier-restore!
        use-bound with-kernel-heads? given-places given-on given-around kernel-heads-fixed
        module-internal module-macro-names use-given opened-by openings opened-around
        opened-filled opening-pushed! (type given openeds))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type syn))
(import parser-module syn-start syn-end syn-symbol? syn-name syn-symbol syn-datums syn-expansion
        syn->datum len nth mk-list mk-symbol datatype? expand-datatype in-loaded-as load-base
        parse-tag p-ok p-err pfail-at (type syns-a names loaded-file) (effect parses))
;; The module files' forms (`parser-forms.fx`): whether a file takes modules.
(define forms-module ((proj (load-module "fx26:parser-forms.fx") rs re rm rc rp)))
(import types-module fail-at split syn-nil? reserved? reserved-syn? read-sty s-expr s-defn s-type
        s-item pure-hole? affine-kind? ellipsis? ellipsis-of proper-items marks kind-of
        (type fails addr sty marked))
(import match-module bound-of matched pattern-names list-items odd-length nth-name nth-list marks-of
        len-ints addr-under? ints=? all-ints? ints-prefix name-pvars holed? (type binds))
(import scopes-module walk placed evaluate levels-of binder-of uses-found names-macro?
        uses-in uses-past list-at rebuilt at-place at-places part-here pt-use pt-path pt-app
        macro-tag (type uses))
(import align-module defined macro-of macro? makes-defns? makes-top-defns? makes-desc? nodes-reset!
        align node-export node-imports node-syn node-path node-core node-kids pvar-of pvar? nnodes
        act-rename act-alias seq-depths def-env-top env-empty env-levels
        act-module-type act-instance-type act-frame-type act-standard-type under
        act-macro-head act-mark atm-lit lv-rib k-pvar k-binder k-ref k-form k-other
        node-hole s-typed name-kind? heads heads-on uses-syntax-macro? pvars-of
        (type action actions clause clauses macro macro-env scope scopes pinfo pvars
              found levels env def-env def-envs
              atms kids contracts holes))
(import exports-module exports-of exports=? shown-exports nested-binders unsaid-nested
        drivers-of renames-under with-uses with-uses-given note-projection note-uses path-written
        uses-unnoted!
        binder-depths depth-of repeated-ref heads-done (type exported nested depths))
(import solve-module infer sig-shown by-clauses)
(import procedural-module procedural-of procedural-form define-procedural expand-procedural
        phase1-state-now phase1-state! phase1-none? for-syntax! key-dir
        def-env-of-file def-env! def-envs-given file-scope-begin! file-scope-end!
        source-key source-of sources-made alias alias-base respanned in-expansion use-entered?
        use-left! frame-selected (type phase1-state)
        chain-begun! checked-uses trust-if! use-aligned! procedural-expanded made-syntax-reset!
        made-syntax-add! made-syntax-count made-syntax-taken! syntax-held alias-defined!
        rib-repeated?)
(import infer-module (type unsigned unsigneds))
(import files-module written-of signature-of written-names literals-said binder-names names-any?
        said-fail signed-each syntax-names trailmark-form define-trailmark hide-marks!
        syntax-type-form define-syntax-type alias-form? aliased? alias-use macros-but
        (type written writtens signed signed-opt))
(import files-module proper name-in? defines-syntax? for-syntax? head-name load-path without-load
        load-of internal-of env-names
        imports-syntax? import-usage name-filter all-names listed? not-macros loaded-path
        file-syntax hidden-syntax hide-form? file-items names-shown defined-name rec-names
        generative-values macro-names internal-names taken? shown-names macro-sites load-noted
        frame-of brings? shown-syntax lenient-filter names-only macro-relevant relevant-after
        (type load-defs filter files mades file-macro places))

;;; ------------------------------------------------------------ clauses

(define clause-usage string "a clause is `((_ . pattern) template)`")
;; Clause `c` checked against signature `sig` (Herman's rules), in a file's scope if `file` has one:
;; its pattern fits the signature, each of the pattern's variables is placed in the template where
;; the signature says what is in scope there, and a reference to a pattern's binder is where no
;; other pattern binder may shadow it. `lits`, its `syntax-rules`' literals.
(define check-clause (->* (fails syn sty int syns-a names scopes symbol) clause)
  (lambda (fail c sig defn poly lits file name)
    (let ((two (proper c)))
      (if (not (= (len two) 2))
          (begin (fail-at fail clause-usage c) (stub c))
          (let ((whole (split (car two))))
            (if (null? whole)
                (begin (fail-at fail clause-usage (car two)) (stub c))
                (let* ((pattern (nth whole 1))
                       (pv (pattern-vars fail sig pattern defn lits)) (ps (extract pv 1))
                       ;; One checker for macros, step 2a: `ps` as FX-26 types over worlds.
                       (root (if (syn-symbol? pattern) (list (syn-symbol pattern)) nil))
                       (template (nth two 1))
                       (u (worlds-report! name pv defn root template sig pattern))
                       (acts (template-actions fail ps template defn (extract pv 2) file))
                       (kept (syntax-kept! fail sig pattern))
                       (r (tuple pattern template acts ps (contracts-of ps (binder-names poly) file)
                                 (clause-def-env fail c ps poly file) (marks-of lits)
                                 (checked-uses name sig ps))))
                  ;; Step 2f, B: each macro its template defines held to its signature.
                  (begin (inner-fit! fail template pattern sig (syn-names pattern nil)
                                     (lambda (f s p d l) (begin (pattern-vars f s p d l) #u)))
                         r))))))))
;; Where clause `c`'s macro is defined (`def-env-of-file`): refused where a module file uses its own
;; macro with a typed hole, whose contract is read by a qualifier, which names no file's own items.
(define clause-def-env (->* (fails syn pvars syns-a scopes) def-env)
  (lambda (fail c ps poly file)
    (let ((e (def-env-of-file file)) (cs (contracts-of ps (binder-names poly) file)))
      (begin
        (if (and (= (extract e 1) 2) (not (null? cs)))
            (fail-at fail (string-append "`" (§symbol->string (extract (car cs) 1)) "`: a typed "
                                         "hole in a macro a file uses itself, not yet")
                     c)
            #u)
        e))))
(define stub (->* (syn) clause)
  (lambda (c)
    (tuple c c (the actions nil) (the pvars nil) (the contracts nil) (def-env-top)
           (the marked nil) (the (listof int acyclic) nil))))
;; Each typed hole's contract, its type read as a use reads the template's types;
;; none where it names the macro's own binders, which no use can write.
(define contracts-of (->* (pvars names scopes) contracts)
  (lambda (ps binders file)
    (if (null? ps)
        nil
        (let* ((n (extract (car ps) 1)) (info (extract (car ps) 2)) (h (extract info 4))
               (rest (contracts-of (cdr ps) binders file)))
          (if (or (null? h) (null? (extract (car h) 1)) (not (expr-kind? (extract info 1)))
                  (names-any? (car (extract (car h) 1)) binders))
              rest
              (let* ((ty (car (extract (car h) 1))) (a (syn-start ty)) (b (syn-end ty))
                     (m (cond ((null? file) "#%toplevel")
                              ((and (syn-symbol? ty)
                                    (not (name-in? (syn-symbol ty) (extract (car file) 3))))
                               "#%fx")
                              (else (§symbol->string (extract (car file) 1))))))
                (cons (tuple n (mk-list (list (mk-symbol "select" a b) (module-named m a b) ty)
                                        a b))
                      rest)))))))
(define expr-kind? (->* (sty) bool)
  (lambda (t) (= ((with types-module kind-of) t) 0)))
;; The pattern, aligned with the signature: each variable's type and declared environment. A macro
;; that makes definitions (`defn`) has no typed parts: what each use defines is checked where it is.
;; And what such a macro's uses define, if its signature says (`(macro (export σ β) defn)`), in a
;; list of one: what a template using it sees, and what its own template is held to.
(define pattern-vars
  (->* (fails sty syn int names) (tupleof pvars (listof exported acyclic) groups))
  (lambda (fail sig pattern defn lits)
    (begin
      (nodes-reset!)
      (let* ((root (begin (earlier-on!)
                          (clause-aligned (align fail 0 (the pvars nil) sig pattern -1 nil)
                                          pattern)))
             (said (literals-said fail lits 0))
             (found (walk fail root env-empty #f 0))
             (e (node-export root))
             (declared (if (and (= defn 1) (not (null? e)))
                           (the (listof exported acyclic)
                                (list (exports-of (evaluate fail (extract (car e) 1)
                                                            (extract (car e) 2) pattern))))
                           nil)))
        (let ((ps (pvars-of fail found nil defn)))
          (tuple ps declared (groups-of fail root ps)))))))
;; What pattern variable `at` is, as the walk found it (`f`). The template, an expression or
;; definitions (`defn`), aligned with the kernel's forms' signatures and the macros', its pattern
;; variables placed by the rules, and what is done to each of its names where it is transcribed.
(define template-actions
  (->* (fails pvars syn int (listof exported acyclic) scopes) actions)
  (lambda (fail ps template defn declared file)
    (begin
      (set heads nil)
      (set heads-on (uses-syntax-macro? template))
      (let* ((made (cond ((= defn 1) (s-defn)) ((= defn 2) (s-type)) (else (s-expr))))
             (r (aligned-heads fail ps made template)) (root (extract r 1)) (found (extract r 2))
             (done (begin (set heads-on #f) (heads-done fail (extract r 3) (binder-depths found))))
             (nested (nested-binders 0 (get nnodes) ps))
             (named (append done (name-actions fail ps found file nil nil nested
                                               (binder-depths found)))))
        (begin
          ;; Each part a template repeats says how many times: a pattern
          ;; variable in it that the pattern has under as many ellipses, or
          ;; a reference to a binder of the template's repeated as deep.
          (repeats-said fail (the (listof (tupleof int int) acyclic) (reverse (get seq-depths)))
                        ps named)
          ;; What the template defines of what its uses give, what its signature says.
          (if (null? declared)
              #u
              (let ((made (exports-of (levels-of fail root template))))
                (if (exports=? made (car declared))
                    #u
                    (fail-at fail (string-append "this template defines " (shown-exports made)
                                                 ", and its signature says its uses define "
                                                 (shown-exports (car declared)))
                             template))))
          (type-actions fail 0 (get nnodes) file named))))))
;; Each part a template repeats, `rs`, with how many ellipses it is under: refused if nothing in it
;; says how many times (`actions`, what is done to its names).
(define repeats-said (->* (fails (listof (tupleof int int) acyclic) pvars actions) unit)
  (lambda (fail rs ps acts)
    (cond ((null? rs) #u)
          ((says-times? (under (extract (car rs) 1)) (extract (car rs) 2) ps acts)
           (repeats-said fail (cdr rs) ps acts))
          (else (fail-at fail (string-append "`...` follows a part with no pattern variable in "
                                             "it under as many ellipses in the pattern, nor a "
                                             "binder repeated as deep, to say how many times")
                         (node-syn (extract (car rs) 1)))))))
(define says-times? (->* ((listof int acyclic) int pvars actions) bool)
  (lambda (ks depth ps acts)
    (and (not (null? ks))
         (or (tagcase (node-kids (car ks))
               (k-pvar (n) (>= (extract (car (pvar-of n ps)) 5) depth))
               (k-ref (n d free)
                 (let ((a (action-at (node-path (car ks)) acts)))
                   (and (not (null? a)) (tagcase (car a) (act-rename (p e) (>= e depth))
                                                 (else z #f)))))
               (else y #f))
             (says-times? (cdr ks) depth ps acts)))))
;; The actions for what the walk found, onto `out`; `uses`, the affine
;; pattern variables placed so far; `bd`, the binders' depths.
(define name-actions (->* (fails pvars found scopes actions names nested depths) actions)
  (lambda (fail ps fs file out uses nested bd)
    (if (null? fs)
        out
        (let* ((at (extract (car fs) 1)) (env (env-levels (extract (car fs) 2)))
               (many (extract (car fs) 3))
               (depth (extract (car fs) 4)) (s (node-syn at)) (path (node-path at)))
          (tagcase (node-kids at)
            (k-pvar (n)
              (let* ((info (car (pvar-of n ps))) (name (§symbol->string n))
                     ;; Anything with an expression in it, placed twice, runs
                     ;; twice: placed once, unless its signature says `many`,
                     ;; or it is a typed hole of no effect, `pure`.
                     (affine (and (not (extract info 3)) (not (pure-hole? (extract info 4)))
                                  (affine-kind? (extract info 1)))))
                (begin
                  (placed fail n info (node-core at) env s ps)
                  (if (< depth (extract info 5))
                      (fail-at fail (string-append "`" name "` is placed under " (int->string depth)
                                                   " ellipses, and the pattern has it under "
                                                   (int->string (extract info 5)))
                               s)
                      #u)
                  (if (and affine (> depth (extract info 5)))
                      (fail-at fail (string-append "`" name "` is placed under more ellipses than "
                                                   "the pattern has it, so in each repetition, and "
                                                   "an expression in it may do something each "
                                                   "time it runs: its signature says `(many …)` "
                                                   "if it may")
                               s)
                      #u)
                  (if (and affine many)
                      (fail-at fail (string-append "`" name "` is placed where it may be placed "
                                                   "more than once (a `many` part), and an "
                                                   "expression in it may do something each time "
                                                   "it runs: its signature says `(many …)` if it "
                                                   "may")
                               s)
                      #u)
                  (if (and affine (name-in? n uses))
                      (fail-at fail (string-append "`" name "` is placed twice, and an expression "
                                                   "in it may do something each time it runs: its "
                                                   "signature says `(many …)` if it may")
                               s)
                      #u)
                  (name-actions fail ps (cdr fs) file out
                                (if affine (the names (cons n uses)) uses) nested bd))))
            (k-binder (n d)
              (name-actions fail ps (cdr fs) file (cons (tuple path (act-rename path depth)) out)
                            uses nested bd))
            (k-ref (n d free)
              (let ((b (binder-of fail n d env s)))
                (begin
                  (if d #u (unsaid-nested fail n b nested s))
                  (repeated-ref fail n b depth bd s)
                  (let ((act (ref-action fail n b free file s bd)))
                    (name-actions fail ps (cdr fs) file
                                  (if (null? act) out (cons (tuple path (car act)) out)) uses
                                  nested bd)))))
            (else y (name-actions fail ps (cdr fs) file out uses nested bd)))))))
;; A reference to `n`: the template's binder of it, if one binds it in `env` (its node, in a list of
;; one), made fresh with it; else, as `free` says (`k-ref`'s), the top level's, a file's own or a
;; standard name, the top level's qualified, or none (written as it is). In a list of one.
(define ref-action
  (->* (fails symbol (listof int acyclic) int scopes syn depths) (listof action acyclic))
  (lambda (fail n b free file s bd)
    (cond ((not (null? b)) (list (act-rename (node-path (car b)) (depth-of (car b) bd))))
          ((= free 2) nil)
          ;; An alias already: kept (but where `FIXPT_MACRO_TEST_REALIAS=1`, `macros.rs`'s).
          ((and (not (= free 3)) (not (string=? (alias-base (§symbol->string n)) ""))
                (not (string=? (%macros:limit "TEST_REALIAS") "=1"))) nil)
          ;; A name in a macro the template defines (`s-rules`): its alias.
          ((= free 4) (list (act-alias)))
          ((= free 3)
           (begin
             (fail-at fail (string-append "`" (§symbol->string n) "`, the module a template's "
                                          "`(with module name)` takes from, is bound by the "
                                          "template or given by a use: a top level's, not yet")
                      s)
             nil))
          ;; A file's macro's description names each type it writes free as
          ;; the file has it, one name at a time: through the file's module,
          ;; of a type it shows, or the standard environment (`macros.rs`'s).
          ((= free 1) (cond ((null? file) (list (act-alias)))
                            ((name-in? n (extract (car file) 3))
                             (list (if (= (extract (def-env-of-file file) 1) 3)
                                       (act-instance-type (extract (car file) 1))
                                       (act-module-type (extract (car file) 1)))))
                            ((name-in? n (extract (car file) 8))
                             (list (act-frame-type (extract (car file) 1) (extract (car file) 6)
                                                   (= (extract (def-env-of-file file) 1) 3))))
                            (else (list (act-standard-type)))))
          ((or (null? file) (name-in? n (extract (car file) 2)) (name-in? n (extract (car file) 7))
               (name-in? n (extract (car file) 5)))
           (list (act-alias)))
          (else
           (begin
             (fail-at fail (string-append "`" (§symbol->string n) "` is neither a value the file "
                                          "defines nor a standard binding: a file's macro "
                                          "names only those, as they are where it is imported")
                      s)
             (list (act-alias)))))))
;; From node `i` to `n`, a file's macro's use of another of its own: that
;; macro, by the name the importer has it by.
(define type-actions (->* (fails int int scopes actions) actions)
  (lambda (fail i n file out)
    (if (= i n)
        out
        (let* ((path (node-path i)) (kids (node-kids i)) (head (form-head-of i))
               (s (node-syn i))
               ;; Of a top-level module's, by the name where it is used has it by.
               (ins (if (null? file) (get module-internal) (extract (car file) 4)))
               ;; A trailmark of the file's: by the name the importer has it by.
               (out2 (if (and (syn-symbol? s)
                              (or (= (kind-of (node-core i)) 15) (= (kind-of (node-core i)) 16))
                              (not (null? (internal-of (syn-symbol s) ins))))
                         (cons (tuple path (act-mark (car (internal-of (syn-symbol s) ins)))) out)
                         out))
               (h (if (or (null? head) (not (tagcase kids (k-form (x) #t) (else y #f))))
                      nil (internal-of (car head) ins)))
               (made (if (null? h) out2 (cons (tuple path (act-macro-head (car h))) out2))))
          (type-actions fail (+ i 1) n file made)))))
(define form-head-of (->* (int) (listof symbol acyclic))
  (lambda (i)
    (let ((items (proper (node-syn i))))
      (if (and (not (null? items)) (syn-symbol? (car items)))
          (list (syn-symbol (car items)))
          nil))))

;;; ------------------------------------------------------------ defining

;; `(define-syntax name [σ] (syntax-rules (literal …) ((_ . pattern) template) …))`, its signature
;; written or inferred, or a `define-syntax-rec` of them, checked, in a file's scope if `file` has
;; one, and defined: their names. A template's free name is the top level's where the macro is used
;; (`act-toplevel`). Each defined first, with its signature, so that a template may use it or
;; another of its `define-syntax-rec`; what was defined before put back if one fails.
(define define-macro (->* (fails syn scopes) names)
  (lambda (fail form file)
    (let* ((before (get defined)) (waited (pending-count))
           (undo (lambda ((m string) (a int) (b int))
                   (begin (set defined before) (worlds-refused! waited) (fail m a b)))))
      (cond ((alias-form? form) (alias-defined! fail form))
            ((not (null? (trailmark-form form))) (define-trailmark fail form))
            ((not (null? (syntax-type-form form))) (define-syntax-type fail form))
            ((null? (procedural-form form))
             (define-written undo (written-of undo form) file before))
            ;; A macro of a trailmark's or a syntax type's name hides it.
            (else (let ((ns (define-procedural fail form (def-env-of-file file))))
                    (begin (hide-marks! ns) ns)))))))
;; Each signature, written, or inferred together for those not written,
;; each defined first; then each macro's clauses checked, and defined.
(define define-written (->* (fails writtens scopes macro-env) names)
  (lambda (fail ws file before)
    (let* ((written (signed-each fail ws))
           (us (unsigned-of ws))
           (inferred (if (null? us) nil (infer fail us)))
           (sigs (inferred-each fail ws written inferred))
           (made (checked-each fail ws sigs file)))
      (begin
        (set defined (append made before))
        (hide-marks! (written-names ws))
        (written-names ws)))))
(define-type said (tupleof signed-opt (listof string acyclic)))
(define unsigned-of (->* (writtens) unsigneds)
  (lambda (ws)
    (cond ((null? ws) nil)
          ((null? (extract (car ws) 2))
           (cons (tuple (extract (car ws) 1) (extract (car ws) 3) (extract (car ws) 4)
                        (extract (car ws) 5))
                 (unsigned-of (cdr ws))))
          (else (unsigned-of (cdr ws))))))
;; Each signature, the written one's, or the inferred one read, with how
;; it is said where its macro is refused.
(define inferred-each
  (->* (fails writtens (listof signed-opt acyclic) syns-a) (listof said acyclic))
  (lambda (fail ws written inferred)
    (cond
      ((null? ws) nil)
      ((not (null? (car written)))
       (cons (tuple (car written) (the (listof string acyclic) nil))
             (inferred-each fail (cdr ws) (cdr written) inferred)))
      (else
       (let* ((n (§symbol->string (extract (car ws) 1))) (cs (extract (car ws) 4))
              ;; Not a signature: the union of its clauses' shapes whole,
              ;; if that is one (`macros.rs`'s).
              (alt (if (null? (tried-sig (car inferred))) (alt-sig (car ws)) nil))
              (sig (if (null? alt) (car inferred) (car alt)))
              (shown (sig-shown cs sig))
              (s (signature-of (said-fail fail n (sig-shown cs (car inferred))) sig)))
         (begin
           (set defined (cons (tuple (extract (car ws) 1) (tuple (extract s 2) (the clauses nil)
                                                                  (the syns-a nil) (extract s 3)))
                              (get defined)))
           (cons (tuple (the signed-opt (list s)) (the (listof string acyclic) (list shown)))
                 (inferred-each fail (cdr ws) (cdr written) (cdr inferred)))))))))
;; `w`'s clauses checked against signature `s`, none if one does not fit.
(define tried-checks (ref (listof clauses acyclic) rs) (new nil))
(define tried-check (->* (written signed scopes) (listof clauses acyclic))
  (lambda (w s file)
    (let ((r (prompt parse-tag
                     (begin (set tried-checks (list (check-each pfail-at (extract w 4) (extract s 2)
                                                               (extract s 3) (extract s 1)
                                                               (extract w 3) file (extract w 1))))
                            (p-ok nil))
                     (lambda (r) r))))
      (tagcase r (p-err (m x y) (the (listof clauses acyclic) nil))
        (p-ok (ts) (get tried-checks))))))
;; Unsigned `w` defined anew by its clauses' shapes whole, if its clauses
;; fit that signature; none, and as it was, if not.
(define refit (->* (written scopes) (listof signed acyclic))
  (lambda (w file)
    (let* ((alt (alt-sig w)) (s (if (null? alt) nil (tried-sig (car alt)))) (was (get defined)))
      (if (null? s)
          nil
          (begin
            (set defined (cons (tuple (extract w 1) (tuple (extract (car s) 2) (the clauses nil)
                                                           (the syns-a nil) (extract (car s) 3)))
                               (get defined)))
            (if (null? (tried-check w (car s) file)) (begin (set defined was) nil) s))))))
;; `s` read as a signature, none if it is not one.
(define tried-sigs (ref (listof signed acyclic) rs) (new nil))
(define tried-sig (->* (syn) (listof signed acyclic))
  (lambda (s)
    (let ((r (prompt parse-tag (begin (set tried-sigs (list (signature-of pfail-at s))) (p-ok nil))
                     (lambda (r) r))))
      (tagcase r (p-err (m x y) (the (listof signed acyclic) nil)) (p-ok (ts) (get tried-sigs))))))
;; Unsigned macro `w`'s clauses' shapes whole, as a signature that is one
;; (`by-clauses`); none if not.
(define alt-sig (->* (written) syns-a)
  (lambda (w)
    (let ((alt (by-clauses (tuple (extract w 1) (extract w 3) (extract w 4) (extract w 5)))))
      (if (or (null? alt) (null? (tried-sig (car alt)))) nil alt))))
(define checked-each (->* (fails writtens (listof said acyclic) scopes) macro-env)
  (lambda (fail ws sigs file)
    (if (null? ws)
        nil
        (let* ((w (car ws)) (s0 (car (extract (car sigs) 1))) (shown (extract (car sigs) 2))
               (f (if (null? shown) fail (said-fail fail (§symbol->string (extract w 1))
                                                    (car shown))))
               (empty (if (null? (extract w 4))
                          (fail-at fail "a macro has at least one clause" (extract w 5))
                          #u))
               ;; Inferred, and its clauses not fitting it: the union of
               ;; their shapes whole, if they fit that (`macros.rs`'s).
               (alt (if (or (null? shown) (not (null? (tried-check w s0 file)))) nil
                        (refit w file)))
               (s (if (null? alt) s0 (car alt)))
               (cs (check-each f (extract w 4) (extract s 2) (extract s 3) (extract s 1)
                               (extract w 3) file (extract w 1))))
          (cons (tuple (extract w 1) (tuple (extract s 2) cs (extract s 1) (extract s 3)))
                (checked-each fail (cdr ws) (cdr sigs) file))))))
(define check-each (->* (fails syns-a sty int syns-a names scopes symbol) clauses)
  (lambda (fail cs sig defn poly lits file name)
    ;; Each clause's pattern variables narrowed by the clauses before it
    ;; (`pvar-fit`), of this macro's alone.
    (let ((saved (earlier-saved)))
      (begin (earlier-begin! sig)
             (let ((r (check-from fail cs sig defn poly lits file name)))
               (begin (earlier-restore! saved) r))))))
(define check-from (->* (fails syns-a sty int syns-a names scopes symbol) clauses)
  (lambda (fail cs sig defn poly lits file name)
    (if (null? cs)
        nil
        (let ((c (check-clause fail (car cs) sig defn poly lits file name)))
          (cons c (check-from fail (cdr cs) sig defn poly lits file name))))))

;;; ------------------------------------------------------------ the session

(define loads (ref load-defs rs) (new nil))
;; The macros defined after each form, and the load definitions, by the session's state the form
;; left (`form-reading`), which folds in every form before it: so what a form is read with is what
;; its state says, for a program begun in the standard environment's (none), an entry in a
;; session's, or anything read again (`typed-macros.md`, the port's decision 3). Only where there
;; are some. And the globals defined, which no macro may be named (`globals`). And the forms' keys'
;; hashes, so that a program begun in the standard environment's state names as the Rust expander,
;; begun anew, does.
(define fresh-module (with procedural-module fresh-module))
(import fresh-module fresh-tag expansion-begun! seen-now seen! module-named (type seen-keys))
(define-type by-states
  (listof (tupleof int macro-env load-defs names seen-keys marked phase1-state) acyclic))
(define by-state (ref by-states rs) (new nil))
;; The globals the forms read so far define, and those the forms before this parse did
;; (`Checker::global_type` as a program is expanded, before any of its own is checked).
(define globals (ref names rs) (new nil))
(define globals-before (ref names rs) (new nil))
(define macros-at! (->* (int) unit)
  (lambda (s)
    (let ((at (state-at s (get by-state))))
      (begin
        (set with-uses nil) (worlds-begin!)
        (if (null? at)
            (begin (set defined nil) (set loads nil) (set globals nil) (seen! nil)
                   (set marks nil) (phase1-state! (tuple nil nil)))
            (begin (set defined (extract (car at) 2)) (set loads (extract (car at) 3))
                   (set globals (extract (car at) 4)) (seen! (extract (car at) 5))
                   (set marks (extract (car at) 6)) (phase1-state! (extract (car at) 7))))
        (set globals-before (get globals))))))
(define state-at (->* (int by-states) by-states)
  (lambda (s xs)
    (cond ((null? xs) nil)
          ((= s (extract (car xs) 1)) (the by-states (list (car xs))))
          (else (state-at s (cdr xs))))))
(define macros-after! (->* (int) unit)
  (lambda (s)
    (if (and (null? (get defined)) (null? (get loads)) (null? (get globals))
             (null? (seen-now)) (null? (get marks)) (phase1-none?))
        #u
        (set by-state (cons (tuple s (get defined) (get loads) (get globals) (seen-now)
                                   (get marks) (phase1-state-now))
                            (get by-state))))))
;; Names `ns` defined as globals.
(define globals! (->* (names) unit) (lambda (ns) (set globals (append ns (get globals)))))
;; Whether `n` was a global before this parse; or is one, of those so far.
(define global-before? (->* (symbol) bool) (lambda (n) (name-in? n (get globals-before))))
(define global-now? (->* (symbol) bool)
  (lambda (n) (or (global-before? n) (name-in? n (get globals)))))

;;; ------------------------------------------------------------ expanding

;; What the modules the form being expanded opens give, its reader's
;; (`macros-shapes.fx`'s `modules-given!`), read where a use's head is.
(define given-taken! (->* (given bool) unit)
  (lambda (g on) (begin (set given-places g) (set given-on on))))

;; Each expansion made, the last first: its number, its macro's name, where its use is, and whether
;; its clause was checked once (`Expansion::typed`); `syn-expansion` says which made a part.
(define-type expansions-made (listof (tupleof int symbol int int bool) acyclic))
(define expansions (ref expansions-made rs) (new nil))
(define nexpansions (ref int rs) (new 0))
(define record-expansion (->* (symbol syn bool) int)
  (lambda (name s typed)
    (let ((n (+ (get nexpansions) 1)))
      (begin
        (set nexpansions n)
        (set expansions (cons (tuple n name (syn-start s) (syn-end s) typed) (get expansions)))
        (expansion-begun! n)
        n))))
;; For the driver, which says an error in an expansion at each use.
(define expansions-given (->* () expansions-made) (lambda () (get expansions)))

;; The expansions left before one does not end.
(define budget (ref int rs) (new 0))

;; `form` with each use of a macro in it expanded, as each expands, until none is left; quoted data
;; left as it is. A form of the program's is at the place written for it, whatever a use made of it.
(define expand (->* (fails syn) syn)
  (lambda (fail form)
    (if (and (null? (get defined)) (not (names-macro? form)) (not (with-kernel-heads? form #f)))
        form
        (let ((n (chain-begun! fail form)))
          (if (< n 0)
              form
              (begin (set budget n)
                     (at-place (expand-in fail form nil) (syn-start form) (syn-end form) 0)))))))
;; Top-level form `form` expanded: a use of a macro that makes definitions,
;; the definitions it makes, in order, a `begin` of them spliced (as R7RS's
;; at the top level); each at `form`'s place, as `expand`'s, as a top-level
;; `include`'s forms are (`Macros::expand_top`). Else `expand`'s, alone.
(define expand-top (->* (fails syn) syns-a)
  (lambda (fail form)
    (let ((items (list-items form)))
      (if (and (not (null? items)) (syn-symbol? (car items))
               (makes-top-defns? (syn-symbol (car items))))
          (let ((n (begin (made-syntax-reset!) (chain-begun! fail form))))
            (if (< n 0)
                (list form)
                (begin (set budget n)
                       (at-places (expand-defn fail form) (syn-start form) (syn-end form)))))
          (list (expand fail form))))))
;; `s`, where a definition is: a use of a macro that makes definitions, what
;; it makes; a `begin`, each of its; a definition, as `expand-in` expands it.
(define expand-defn (->* (fails syn) syns-a)
  (lambda (fail s)
    (let* ((items (list-items s)) (hd (if (null? items) s (car items)))
           (head (if (syn-symbol? hd) (syn-name hd) "")))
      (cond
        ((and (syn-symbol? hd) (macro? (syn-symbol hd)))
         (if (use-entered? fail (syn-symbol hd) s (get budget))
             (begin
               (set budget (- (get budget) 1))
               (let* ((from (made-syntax-count))
                      (made (expand-defn fail (expand-use fail (syn-symbol hd) s))))
                 (begin (syntax-held fail (syn-symbol hd) s from) (use-left!) made)))
             nil))
        ((string=? head "begin") (expand-defns fail (cdr items)))
        ;; A macro an expansion defines: defined now, for what comes after;
        ;; its names noted for the parser (`made-syntax-taken!`).
        ((or (string=? head "define-syntax") (string=? head "define-syntax-rec"))
         (begin (made-syntax-add! (define-macro fail s nil)) nil))
        (else (list (expand-in fail s nil)))))))
(define expand-defns (->* (fails syns-a) syns-a)
  (lambda (fail xs)
    (if (null? xs) nil (append (expand-defn fail (car xs)) (expand-defns fail (cdr xs))))))
(define expand-in (->* (fails syn places) syn)
  (lambda (fail s withs) (expand-region fail s (s-item) nil withs)))
;; `s`, of syntax type `core`, expanded: each use of a macro in it, as its walk finds them,
;; expanded, and what that makes in its turn, each where it is, in what is bound around it
;; (`macros.rs`'s `expand_region`, `TODO.md` §295): a list a macro's name heads is no use where the
;; program wrote the head and a binder around it binds the name. `bound`: the macros' names bound
;; around `s`; `withs`, the `with`s it is in.
(define expand-region (->* (fails syn sty names places) syn)
  (lambda (fail s core bound withs)
    (expand-at fail s (if (names-macro? s) (uses-found fail core s bound) nil) withs)))
;; `s`, where uses `us` are found from (`uses-found`): each use expanded,
;; each path written (`path-written`).
(define expand-at (->* (fails syn uses places) syn)
  (lambda (fail s us withs)
    (let* ((items (list-items s)) (hd (if (null? items) s (car items)))
           (head (if (syn-symbol? hd) (syn-name hd) ""))
           (noted (if (string=? head "with") (note-projection s items hd) #u)))
      (cond
        ((not (null? (part-here us)))
         (tagcase (car (part-here us))
           (pt-use (bound by g ops)
             (expand-one fail s (if (null? by) (syn-symbol hd) (car by)) bound withs by g ops))
           (pt-path (d) (path-written fail s d))
           ;; A macro's name read as an application (`macros.rs`'s `Part::App`).
           (pt-app ()
             (rebuilt s (cons (mk-symbol "%app" (syn-start hd) (syn-end hd))
                              (expand-items fail items 0 us #f s withs))
                      (expand-tail fail s (len items) us withs)))))
        ((null? items) s)
        ((string=? head "quote") s)
        ;; A definition of a macro's name: refused, as a form's is.
        ((and (or (string=? head "define") (string=? head "define*"))
              (not (null? (cdr items))) (syn-symbol? (nth items 1))
              (macro? (syn-symbol (nth items 1))))
         (begin (fail-at fail (string-append "`" (syn-name (nth items 1)) "` is a macro's name, "
                                             "which is not defined again")
                         (nth items 1))
                s))
        ;; A list a kernel's word heads, the program's, in a `with`'s body:
        ;; noted, for the checkers to refuse where the module gives a value
        ;; of that name (`macros.rs`'s `expand_at`, `TODO.md` §341, 4).
        (else
         (begin (if (and (syn-symbol? hd) (reserved-syn? hd) (= (syn-expansion hd) 0)
                         (< (syn-start hd) 1125899906842624))
                    (note-uses (syn-symbol hd) hd withs)
                    #u)
                (rebuilt s (expand-items fail items 0 us (string=? head "with") s withs)
                         (expand-tail fail s (len items) us withs))))))))
;; Use `s` of macro `h` expanded, and what it makes in its turn, `bound` the macros' names bound
;; around it, `g` the macros modules opened around it give, `ops` the expressions of those opened;
;; `by`, `h` if a module gives it, the path it came by noted (`openings`; `TODO.md` §341, 5, C).
(define expand-one
  (->* (fails syn symbol names places names (listof (tupleof symbol symbol) acyclic) openeds) syn)
  (lambda (fail s h bound withs by g ops)
    (let ((hd (car (list-items s))))
      (cond
        ((makes-defns? h)
         (begin (fail-at fail (string-append "`" (syn-name hd) "` makes definitions, which are "
                                             "made at the top level, not where an expression is")
                         s)
                s))
        ((use-entered? fail h s (get budget))
         (begin
           (set budget (- (get budget) 1))
           ;; A name the program wrote (a template's is the macro, by hygiene), in a `with`'s body.
           (if (and (= (syn-expansion hd) 0) (null? by)) (note-uses h hd withs) #u)
           ;; A name bound around the use a variable in it, no trailmark.
           (let* ((was (get use-bound)) (was-g (get use-given)) (was-o (get openings))
                  (was-oa (get opened-around))
                  (used (begin (set use-bound bound) (set use-given g)
                               (opening-pushed! (macro-tag h)
                                                (if (null? by) nil (opened-by (syn-symbol hd) ops)))
                               (expand-use fail h s)))
                  (around (get given-around))
                  (made (begin (set use-bound was) (set use-given was-g) (set given-around g)
                               (set opened-around ops)
                               (expand-region fail used (if (makes-desc? h) (s-type) (s-expr))
                                              bound withs))))
             (begin (set given-around around) (set opened-around was-oa) (set openings was-o)
                    (use-left!) made))))
        (else s)))))
;; Items from the `k`th, each expanded, `us` the uses in them; in a `with`'s
;; body (from the third) noted as in it.
(define expand-items (->* (fails syns-a int uses bool syn places) syns-a)
  (lambda (fail xs k us with s withs)
    (if (null? xs)
        nil
        (let ((x (expand-at fail (car xs) (uses-in k us)
                            (if (and with (>= k 2))
                                (cons (tuple (syn-start s) (syn-end s)) withs)
                                withs))))
          (cons x (expand-items fail (cdr xs) (+ k 1) (uses-past k us) with s withs))))))
(define expand-tail (->* (fails syn int uses places) syns-a)
  (lambda (fail s k us withs)
    (tagcase s
      (dotted (items t d a b x) (list (expand-at fail t (uses-in (- -1 k) us) withs)))
      (else y nil))))

;; A use of macro `name`, `s`, parsed by its signature, then the first
;; clause whose pattern matches it transcribed.
(define expand-use (->* (fails symbol syn) syn)
  (lambda (fail name s)
    (let* ((m (car (macro-of name (get defined))))
           (operands (nth (split s) 1))
           (shown (§symbol->string name))
           (in-use (lambda ((msg string) (a int) (b int))
                     (fail (string-append "a use of `" shown "`: " msg) a b))))
      (cond
        ((aliased? m) (alias-use s m))
        ((rib-repeated? fail name s) s)
        ((not (null? (procedural-of name)))
          (let ((made (record-expansion name s #f)))
            (begin (def-env! made (extract (car (procedural-of name)) 3))
                   (procedural-expanded fail name s made))))
        (else
          (begin
            (nodes-reset!)
            (use-aligned! in-use s (extract m 1) operands)
            (first-match fail name s operands (extract m 2))))))))
(define first-match (->* (fails symbol syn syn clauses) syn)
  (lambda (fail name s operands cs)
    (if (null? cs)
        (begin (fail-at fail (string-append "a use of `" (§symbol->string name) "` that no clause "
                                            "of it matches")
                        s)
               s)
        (let ((binds (matched (extract (car cs) 1) operands (name-pvars (extract (car cs) 4))
                              (extract (car cs) 7) nil)))
          (if (null? binds)
              (first-match fail name s operands (cdr cs))
              (let* ((made (record-expansion name s (holed? (extract (car cs) 4))))
                     (shown (§symbol->string name))
                     (noted (def-env! made (opened-filled (extract (car cs) 6))))
                     (in-use (lambda ((msg string) (a int) (b int))
                               (fail (string-append "a use of `" shown "`: " msg)
                                     (syn-start s) (syn-end s)))))
                ;; A file's macro's: each kernel's word its template writes at a list's head,
                ;; the form, `#%fx::w`, by hygiene (`macros.rs`'s `kernel_heads_fixed`).
                (let ((out (transcribe in-use (car cs) (extract (car cs) 2) nil (car binds) made))
                      (k (extract (extract (car cs) 6) 1)) (ns (env-names (get defined))))
                  (if (or (= k 1) (= k 3)) (kernel-heads-fixed fail out made ns) out))))))))


;; Each binder's fresh name, by its path and the repetitions it is in; how many times each repeated
;; binder was repeated, by its path and the repetitions around that; and the repetition of each
;; ellipsis transcription is under, outermost first (`macros.rs`'s `Made`).
(define-type freshes (listof (tupleof addr (listof int acyclic) symbol) acyclic))
(define fresh (ref freshes rs) (new nil))
(define-type counts (listof (tupleof addr (listof int acyclic) int) acyclic))
(define counts (ref counts rs) (new nil))
(define iters (ref (listof int acyclic) rs) (new nil))
(define action-at (->* (addr actions) (listof action acyclic))
  (lambda (path as)
    (cond ((null? as) nil)
          (((with types-module addr=?) path (extract (car as) 1)) (list (extract (car as) 2)))
          (else (action-at path (cdr as))))))
;; Template `t` of clause `c`, at `path` in it, transcribed by expansion `made`: each part the
;; template makes at its own place in the `define-syntax`, of that expansion, each pattern
;; variable's what the use gave.
(define transcribe (->* (fails clause syn addr binds int) syn)
  (lambda (fail c t path bs made)
    (begin
      (if (null? path) (begin (set fresh nil) (set counts nil) (set iters nil)) #u)
      (transcribe-at fail c t path bs made))))
(define transcribe-at (->* (fails clause syn addr binds int) syn)
  (lambda (fail c t path bs made)
    (let* ((ta (syn-start t)) (tb (syn-end t)) (act (action-at path (extract c 3)))
           (typed (if (null? act)
                      ""
                      (tagcase (car act)
                        (act-standard-type () "#%fx")
                        (act-module-type (m) (§symbol->string m))
                        (act-instance-type (m) (alias (§symbol->string m) made))
                        (else y ""))))
           (framed (frame-selected act t made)))
      (cond
        ((not (string=? typed "")) (selected (§string->symbol typed) t made))
        ((not (null? framed)) (car framed))
        ((syn-symbol? t)
         (let* ((a (source-key ta made)) (b (source-key tb made)))
           (transcribe-name c t (syn-symbol t) a b act bs made)))
        ;; `(... ...)`, the ellipsis of a macro the template defines.
        ((tagcase t
           (lst (xs d a b x) (and (= (len xs) 2) (ellipsis? (car xs)) (ellipsis? (nth xs 1))))
           (else y #f))
         (atom (§string->symbol "...") (source-key ta made) (source-key tb made) made))
        ((not (null? (list-items t)))
         (let* ((a (source-key ta made)) (tr (trust-if! c ta a made))
                (xs (transcribe-items fail c (list-items t) path bs made))
                (rest (tagcase t
                        (dotted (items tail d c2 e x)
                          (let ((at (append path (falses (len items) nil))))
                            (list (transcribe-at fail c tail at bs made))))
                        (else y nil)))
                (head (if (null? act)
                          nil
                          (tagcase (car act) (act-macro-head (h) (list h)) (else y nil))))
                (xs2 (if (null? head)
                         xs
                         (cons (atom (car head) (syn-start (car xs)) (syn-end (car xs))
                                     (syn-expansion (car xs)))
                               (cdr xs))))
                (b (source-key tb made)))
           (list-at a b made xs2 rest)))
        (else (let* ((a (source-key ta made)) (b (source-key tb made))) (at-place t a b made)))))))
;; The `r`th to the `n`th repetitions of `x`, `drivers` bound to each's
;; element of `lists`, onto `out` (the last made first).
(define repeat-each
  (->* (fails clause syn addr binds int names (listof syns-a acyclic) int int syns-a) syns-a)
  (lambda (fail c x p bs made drivers lists r n out)
    (if (= r n)
        (the syns-a (reverse out))
        (let* ((each (bind-nth drivers lists r bs))
               (was (get iters))
               (one (begin (set iters (append was (the (listof int acyclic) (list r))))
                           (transcribe-at fail c x p each made))))
          (begin (set iters was)
                 (repeat-each fail c x p bs made drivers lists (+ r 1) n (cons one out)))))))
(define bind-nth (->* (names (listof syns-a acyclic) int binds) binds)
  (lambda (ns ls r bs)
    (if (null? ns)
        bs
        (bind-nth (cdr ns) (cdr ls) r (cons (tuple (car ns) (nth (car ls) r)) bs)))))
(define driver-lists (->* (names binds) (listof syns-a acyclic))
  (lambda (ns bs)
    (if (null? ns)
        nil
        (let ((b (car (bound-of (car ns) bs))))
          (cons (if (syn-nil? b) (the syns-a nil) (proper-items b)) (driver-lists (cdr ns) bs))))))
;; The counts known of the binders `under`, as repeated in `is`.
(define known-counts (->* ((listof (tupleof addr bool) acyclic) (listof int acyclic))
                          (listof int acyclic))
  (lambda (under is)
    (if (null? under)
        nil
        (let ((k (count-of (extract (car under) 1) is (get counts))))
          (if (< k 0) (known-counts (cdr under) is) (cons k (known-counts (cdr under) is)))))))
(define count-of (->* (addr (listof int acyclic) counts) int)
  (lambda (b is cs)
    (cond ((null? cs) -1)
          ((and ((with types-module addr=?) b (extract (car cs) 1))
                (ints=? is (extract (car cs) 2)))
           (extract (car cs) 3))
          (else (count-of b is (cdr cs))))))
;; Each binder of `under` that is the binder itself repeated `n` times here.
(define note-counts (->* ((listof (tupleof addr bool) acyclic) int) unit)
  (lambda (under n)
    (if (null? under)
        #u
        (begin
          (if (extract (car under) 2)
              (set counts (cons (tuple (extract (car under) 1) (get iters) n) (get counts)))
              #u)
          (note-counts (cdr under) n)))))
;; Type `t`, which a template writes, read in module `m` (`#%toplevel`, `#%fx` or a file's), in
;; expansion `made`: `(select m t)`; of a definition's `(->* (param …) result)`, which is no type,
;; each of its types so (`macros.rs`'s `selected`).
(define selected (->* (symbol syn int) syn)
  (lambda (m t made)
    (let ((items (proper t)) (a (source-key (syn-start t) made)))
      (if (and (= (len items) 3) (syn-symbol? (car items)) (string=? (syn-name (car items)) "->*")
               (or (syn-nil? (nth items 1)) (not (null? (proper (nth items 1))))))
          (let* ((h (in-expansion (car items) made)) (params (nth items 1))
                 (pa (source-key (syn-start params) made))
                 (ps (selected-each m (proper params) made))
                 (pb (source-key (syn-end params) made))
                 (r (selected m (nth items 2) made)) (b (source-key (syn-end t) made)))
            (list-at a b made (list h (list-at pa pb made ps nil) r) nil))
          (let* ((ty (in-expansion t made)) (b (source-key (syn-end t) made)))
            (list-at a b made (list (atom 'select a b made) (atom m a b made) ty) nil))))))
(define selected-each (->* (symbol syns-a int) syns-a)
  (lambda (m ts made)
    (if (null? ts) nil (cons (selected m (car ts) made) (selected-each m (cdr ts) made)))))
;; `n` `#f`s, onto `out`.
(define falses (->* (int addr) addr)
  (lambda (n out) (if (= n 0) out (falses (- n 1) (cons #f out)))))
;; The items of a template's list, the `k`th at `path`, `k` `#f`s and a `#t` past it.
(define transcribe-items (->* (fails clause syns-a addr binds int) syns-a)
  (lambda (fail c xs path bs made)
    (cond
      ((null? xs) nil)
      ;; `p ...`: `p` once for each element of what the use gave of the
      ;; pattern variables in it under more ellipses than this, together.
      ((and (not (null? (cdr xs))) (ellipsis? (car (cdr xs))))
       (let ((reps (repeated fail c (car xs) (append path (the addr (list #t))) bs made)))
         (append reps (transcribe-items fail c (cdr (cdr xs)) (append path (the addr (list #f #f)))
                                        bs made))))
      (else
       (let ((first (transcribe-at fail c (car xs) (append path (the addr (list #t))) bs made)))
         (cons first (transcribe-items fail c (cdr xs) (append path (the addr (list #f))) bs
                                       made)))))))
;; `x`, at `p`, repeated: as many times as every count it is repeated by
;; says, the pattern variables' and the repeated binders' it refers to.
(define repeated (->* (fails clause syn addr binds int) syns-a)
  (lambda (fail c x p bs made)
    (let* ((level (len-ints (get iters)))
           (drivers (drivers-of (extract c 4) x level))
           (lists (driver-lists drivers bs))
           (odd (odd-length lists 0))
           (under (renames-under (extract c 3) p level))
           (known (append (known-counts under (get iters))
                          (if (null? lists) (the (listof int acyclic) nil)
                              (list (len (car lists)))))))
      (cond
        ((>= odd 0)
         (begin (fail-at fail (string-append "`" (§symbol->string (car drivers)) "` and `"
                                             (§symbol->string (nth-name drivers odd))
                                             "`, repeated together, are given "
                                             (int->string (len (car lists))) " and "
                                             (int->string (len (nth-list lists odd))) " times")
                         x)
                nil))
        ((null? known)
         (begin (fail-at fail (string-append "this part is repeated before the repetition that "
                                             "binds what it refers to")
                         x)
                nil))
        ((not (all-ints? known (car known)))
         (begin (fail-at fail (string-append "this part repeats binders and parts that were "
                                             "repeated, or given, different numbers of times")
                         x)
                nil))
        (else
         (begin (note-counts under (car known))
                (repeat-each fail c x p bs made drivers lists 0 (car known) nil)))))))
(define transcribe-name
  (->* (clause syn symbol int int (listof action acyclic) binds int) syn)
  (lambda (c t n a b act bs made)
    (let ((given (bound-of n bs)) (contract (contract-of n (extract c 5))))
      (if (not (null? given))
          ;; A typed hole's expression, held to its type; in a template's
          ;; check, its call, where the template has it.
          (cond ((get checking) (respanned (car given) a b made))
                ((null? contract) (car given))
                (else
                 (let* ((g (car given)) (ga (syn-start g)) (gb (syn-end g)) (gx (syn-expansion g)))
                   (list-at ga gb gx
                            (list (atom 'the ga gb gx) (in-expansion (car contract) made) g) nil))))
          (if (null? act)
              (atom n a b made)
              (tagcase (car act)
                (act-rename (binder d) (atom (fresh-name n binder d) a b made))
                (act-alias ()
                  (atom (§string->symbol (alias (§symbol->string n) made)) a b made))
                (act-mark (i) (atom i a b made))
                (else y (atom n a b made))))))))
;; The fresh name of the binder at `binder`, under `d` ellipses, in the
;; repetitions it is in, made the first time.
(define fresh-name (->* (symbol addr int) symbol)
  (lambda (n binder d)
    (let* ((is (ints-prefix (get iters) d)) (known (fresh-of binder is (get fresh))))
      (if (null? known)
          (let ((f (§string->symbol (string-append "%" (§symbol->string n) ":" (fresh-tag)))))
            (begin (set fresh (cons (tuple binder is f) (get fresh))) f))
          (car known)))))
(define fresh-of (->* (addr (listof int acyclic) freshes) (listof symbol acyclic))
  (lambda (p is fs)
    (cond ((null? fs) nil)
          ((and ((with types-module addr=?) p (extract (car fs) 1))
                (ints=? is (extract (car fs) 2)))
           (list (extract (car fs) 3)))
          (else (fresh-of p is (cdr fs))))))
;; Each typed hole's contract, by its pattern variable, in a list of one.
(define contract-of (->* (symbol contracts) syns-a)
  (lambda (n cs)
    (cond ((null? cs) nil)
          ((symbol=? n (extract (car cs) 1)) (list (extract (car cs) 2)))
          (else (contract-of n (cdr cs))))))
;; Whether a template is being transcribed for its check, its holes' calls
;; in place of a use's expressions (`template-checks`).
(define checking (ref bool rs) (new #f))

;;; ------------------------------------------------------------ macros' names

;; Where the last of forms `xs` after this one makes `n` a macro, by `define-syntax` or
;; `import-with-syntax`, in a list of one: as the Rust checker sees it, every macro of the program
;; defined before any definition is checked (`Macros::defined_before`). `fs`, the files read.
(define later-macro-site (->* (symbol syns-a files) places)
  (lambda (n xs fs) (macro-sites n xs fs (get loads) nil)))
