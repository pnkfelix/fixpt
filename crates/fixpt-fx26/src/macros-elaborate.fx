;;; One checker for macros, step 2b (`docs/research/macros-one-checker.md`): a `syntax-rules`
;;; clause's template elaborated into the library's constructors, a definition of the type step 2a
;;; gives the clause, for FX-26's checker to check; as the Rust expander's `macros/elaborate.rs`
;;; has it, which says how, the same text. Each clause the expander translated where
;;; `FIXPT_MACRO_WORLDS=1` (`macros-worlds.fx`'s `w-pending`) is said once its macro is defined,
;;; before its templates' checks. On top of `macros-templates.fx`, which it loads and gives on
;;; (`templates-module`'s names the parser takes), so that the parser's instances are one.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define lib-module ((proj (load-module "fx26:macros-elaborate-lib.fx") rs re rm rc rp)))
(define inner-module (with lib-module inner-module))
(define terms-module (with inner-module terms-module))
(define templates-module (with terms-module templates-module))
(define macros-module (with templates-module macros-module))
(define files-module (with macros-module files-module))
(define align-module (with files-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted vec (type syn))
(import parser-module syn-symbol? syn-symbol len nth (type syns-a))
(import types-module split show-syn syn-keyword? syn-nil? reserved? s-pair s-import s-export s-nil
        s-literal s-mark s-bvar s-dvar s-label literal-word-syn? (type sty fails))
(import macros-module macro?)
(define worlds-module (with align-module worlds-module))
(import worlds-module w-pending w-refused spaced (type families said-params pending group groups))
(import templates-module kernel-library kernel-entries lib-texts fam-name words-of inner
        shape-number lib-type head-of nth-family count-families lib-subs (type entry))
(define own-module (with terms-module own-module))
(import own-module own-library own-saved own-restored! uses-not use-aliases macro-binders mac-typed)
(import templates-module mac-word? mref-word?)
(define kernel-worlds (with templates-module kernel-worlds))
(import lib-module use-under-own? own-world? own-pre-unified! binder-part-of use-no! scope-replaced
        own-mac-ref desc-moved own-ref own-dref param all-maps maps-text fam-weakened weaken-maps
        el-weakens candidates ctor members-ending recursive? arm-types firsts seconds rest-unified!
        found-each ends-at fits first-why families-why last-ty fresh-each instanced-each use-why
        of-sort instanced instance loop-no! names-unrepeated loop-named all-same? refs-var?
        loop-at-named? loop-at-armed loop-at-owned hole-fit binder-part positions-of ends-where
        nth-world ends-of first-with end-known? each-unified! at-each ended-each holes-unified!
        refs-family own-loops-made terms-count take-apart dotted-tail? only-desc-parts? named-in?
        label-desc ident-written el-quoted maps-beside (type pairs taken))
;; What the front end's entry `elaborator-said` gives (`conductor.fx`): of `text` "library", the
;; library and each constructor it cannot write yet; "refused", the clauses of each definition
;; Herman's checker refused, elaborated, as `each-said!` says them, for shadow mode (`syn.rs`'s
;; `check_with_fx26_checker`); else the kernel's forms over worlds.
(define elaborator-said (->* (string) strs) (lambda (text)
    (cond ((string=? text "library") (kernel-library))
          ((not (string=? text "refused")) (kernel-worlds))
          ((null? (get w-refused)) nil)
          (else (let ((ps (get w-refused))) (begin (set w-refused nil) (library-ready!)
                                                   (clauses-said ps)))))))
(import terms-module fresh! var? world-found unify! unify-all! type-world ty-of sort-ty? lib-ty
        type-worlds t-var t-quote t-app t-fresh t-loop t-case t-cast t-moved settled! el-binds
        el-count el-open rendered str-in? el-result-lib el-eff bound-to t-own-loop t-use-loop
        el-loops-at el-loop-names el-looped el-pending (type ty term terms strs loop-at))
(import inner-module inner-collect! inner-at el-params el-name el-why el-own-names el-own el-finding
        el-own-dnames
        el-not-yet el-ok? el-groups el-loops el-depth el-clause el-outside el-defined el-todo
        el-in-sum el-label no! param-of head-name listish? has-dots? names-in group-var?
        mentions-param? str-index outside-worlds outside-types template-name? names-clashing
        said-named? outside-of sub-pair? sym-names ungrouped group-named? scoped desc-binds
        descs-key item-names label-part? length length-onto any-of? ones-of others-of scope-at
        scopes-but el-lifted el-rib-of own-named? own-count own-at-world scope-of evidence
        reaches? within-rib? weakened mref-weakened binder-lifted inner-found past-use? mac-head?
        mac-param-ref mac-misbound? mac-marked mac-of mac-entry-of binder-mac
        ribbed! clause-deltas clause-params lib-tys names-of typed worlds-all tys-of not-in
        own-in-types? freshes params-why drivers-of same-names last-param member-car dref
        mentions-dref? el-affine el-in-many affine-in? placed-once many-flags why-said
        labels-written! labels-in-desc! last-syn but-last loop-under-own? entry-count ty-count
        only-in
        (type inner-clauses scope scopes witness typed-params own owns steps))

;; The parser's check of macro `n`'s templates (`macros-templates.fx`'s), each of its clauses
;; waiting first said elaborated.
(define template-checks (->* (fails symbol) syns-a) (lambda (fail n)
    (begin
      (elaborations-said! n)
      ((with templates-module template-checks) fail n))))
(define elaborations-said! (->* (symbol) unit) (lambda (n)
    (let ((ps (get w-pending)))
      (if (any-of? n ps)
          (begin (library-ready!)
                 (set w-pending (others-of n ps))
                 (each-said! (ones-of n ps)))
          #u))))
(define each-said! (->* ((listof pending acyclic)) unit)
  (lambda (ps) (lines-said! (clauses-said ps))))
(define lines-said! (->* (strs) unit)
  (lambda (ls) (if (null? ls) #u (begin (%macros:worlds (car ls)) (lines-said! (cdr ls))))))
(define clauses-said (->* ((listof pending acyclic)) strs) (lambda (ps)
    (if (null? ps)
        nil
        (cons (string-append "elaborated: `" (symbol->string (extract (car ps) 1)) "`: "
                             (clause-elaborated (car ps)))
              (clauses-said (cdr ps))))))
;; The library made, once: its entries and families' names (`kernel-library`).
(define library-made (ref bool rs) (new #f))
(define library-ready! (->* () unit)
  (lambda () (if (get library-made) #u (begin (kernel-library) (set library-made #t)))))

;;; ------------------------------------------------------------ elaborating

(define el-macro? (->* (string) bool)
  (lambda (h) (or (string=? h (symbol->string (get el-name))) (macro? (string->symbol h)))))

;; Template part `s`, where a `want` is wanted.
(define elab (->* (syn ty) term) (lambda (s want)
    (let* ((name (if (syn-symbol? s) (list (symbol->string (syn-symbol s))) nil))
           (p (if (null? name) nil (param-of (car name) (get el-params)))))
      (cond ((not (el-ok?)) (t-var ""))
            ((and (not (null? name)) (string=? (car name) "...")) (no! "an ellipsis: not yet"))
            ((and (not (null? name)) (> (get el-in-many) 0) (affine-in? (car name) (get el-affine)))
             (no! (string-append "refused: `" (car name) "` is placed where it may be placed more "
                                 "than once (a `many` part), and an expression in it may do "
                                 "something each time it runs: its signature says `(many …)` if "
                                 "it may")))
            ((and (not (null? p)) (= (extract (car p) 1) 2) (sort-ty? want "desc"))
             (label-desc (car name) want))
            ((and (not (null? p)) (mac-head? (car p) want)) (mac-param-ref (car name) (car p) want))
            ((and (not (null? p)) (mac-misbound? (car p) want))
             (no! (string-append "`" (car name) "`, a use's binder of a macro, bound where its "
                                 "signature's rib does not have it: not yet")))
            ;; A part of a sort where a family is wanted: the member it is, as an own binder's.
            ((and (not (null? p)) (= (extract (car p) 1) 0) (= (extract want 1) 1)
                  (not (null? (candidates 2 (extract want 2)))))
             (family-member s (extract want 2) (extract want 3)))
            ((not (null? p)) (param (car name) (car p) want))
            ((and (not (null? name)) (str-in? (car name) (get el-outside)))
             (outside-ref (car name) want))
            ((and (not (null? name)) (refs-var? (car name) (get el-groups)))
             (no! (string-append "refused: `" (car name) "` is bound in each repetition of a part, "
                                 "and referred to under fewer ellipses than it is bound: which "
                                 "repetition's it is is not said")))
            ((and (not (null? name)) (group-var? (car name) (get el-groups)))
             (no! (string-append "`" (car name) "`, a part of a list by ellipsis, placed under "
                                 "fewer ellipses than the pattern has it: not yet")))
            ((and (not (null? name)) (sort-ty? want "binder"))
             (own-bound (car name) (extract want 3) "binder"))
            ;; A template's own description or place binder (step 3).
            ((and (not (null? name)) (or (sort-ty? want "dbinder") (sort-ty? want "pbinder")))
             (own-bound (car name) (extract want 3) (extract want 2)))
            ((and (not (null? name)) (= (extract want 1) 0) (mac-word? (extract want 2)))
             (own-mac-bound (car name) want))
            ((and (not (null? name)) (= (extract want 1) 0) (mref-word? (extract want 2)))
             (own-mac-ref (car name) want))
            ((and (not (null? name)) (str-in? (car name) (get el-own-names)) (sort-ty? want "code"))
             (own-ref (car name) (car (extract want 3))))
            ((and (not (null? name)) (str-in? (car name) (get el-own-dnames))
                  (sort-ty? want "desc"))
             (own-dref (car name) (car (extract want 3))))
            (else (elab-as s want))))))
;; Own binder `n` bound, where a binder of sort `sort` from `ws`' first world to its second is
;; wanted: a world of its own after it.
(define own-bound (->* (string strs string) term) (lambda (n ws sort)
    (let ((looped (> (get el-depth) 0)) (ls (get el-loops-at)))
      (cond
        ;; A description's or a place's in each repetition: not yet.
        ((and looped (not (string=? sort "binder")))
         (no! (string-append "a template's own "
                             (if (string=? sort "dbinder") "description" "place")
                             " binder under an ellipsis: not yet")))
        ((get el-finding)
         (begin (if (str-in? n (get el-own-names))
                    #u
                    (set el-own-names (append (get el-own-names) (list n))))
                (if (or (string=? sort "binder") (str-in? n (get el-own-dnames)))
                    #u
                    (set el-own-dnames (append (get el-own-dnames) (list n))))
                (if (and looped (not (str-in? n (get el-loop-names))))
                    (set el-loop-names (append (get el-loop-names) (list n)))
                    #u)
                (t-var n)))
        ;; One in each repetition, each its own world: the repetition's of the loop around it
        ;; (`own-loop`), one binder in each, as yet.
        ((and looped (not (and (not (null? ls)) (extract (car ls) 7)
                               (string=? (extract (car ls) 2) n)
                               (= (extract (car ls) 6) (get el-depth))
                               (string=? (extract (car ls) 8) ""))))
         ;; One the first pass did not reach: found now, for the next.
         (begin (if (str-in? n (get el-loop-names)) #u
                    (set el-loop-names (append (get el-loop-names) (list n))))
                (no! (string-append "a template's own binder, `" n "`, under an ellipsis: "
                                    "not yet"))))
        ((reserved? n) (no! (string-append "a template's own binder, `" n "`, is a form's name")))
        (else
          (let* ((from (fresh!)) (own (string-append "f" (int->string (own-count (get el-own)))))
                 ;; Bound again, shadowing: a parameter of its own.
                 (var (if (own-named? n (get el-own)) (string-append n "/" own) n)))
            (begin
              (unify! from (car ws))
              (unify! own (car (cdr ws)))
              (set el-own (append (get el-own) (list (tuple n var from own "" sort))))
              (if looped
                  (begin (set el-looped (cons own (get el-looped)))
                         (set el-loops-at (cons (loop-at-owned (car ls) own) (cdr ls))))
                  #u)
              (t-app (string-append "m-own-" sort) (list from own) (list (t-var var))))))))))
(define elab-as (->* (syn ty) term) (lambda (s want)
    (let ((k (extract want 1)) (h (extract want 2)) (ws (extract want 3)))
      (cond
        ((sort-ty? want "code") (code s (car ws)))
        ((sort-ty? want "lambda-code")
         (if (and (not (null? (head-name s))) (string=? (car (head-name s)) "lambda"))
             (let ((c (code s (car ws)))) (t-app "m-as-lambda" (list (car ws)) (list c)))
             (no! "a part where a `lambda` is wanted, not one: not yet")))
        ((sort-ty? want "form") (form s ws))
        ((and (sort-ty? want "desc") (not (null? (head-name s))) (el-macro? (car (head-name s))))
         (use-applied (car (head-name s)) "desc" (car (cdr (split s))) want))
        ((and (sort-ty? want "desc") (not (syn-symbol? s))
              (or (has-dots? s) (mentions-param? s) (mentions-dref? s)))
         (desc-parts s (car ws)))
        ;; Written as it is, an ellipsis in it is the transcriber's.
        ((and (= k 2) (has-dots? s)) (no! "an ellipsis in a part written as it is: not yet"))
        ((sort-ty? want "desc")
         (begin (labels-in-desc! s)
                (t-app "m-free-desc" (list (car ws)) (list (t-quote (show-syn s))))))
        ((sort-ty? want "dbinder") (no! "a template's own description binder not a name: not yet"))
        ((sort-ty? want "pbinder") (no! "a template's own place binder not a name: not yet"))
        ((sort-ty? want "binder") (no! "a template's own binder not a name: not yet"))
        ((and (sort-ty? want "ident") (syn-symbol? s)) (ident-written s (car ws)))
        ((= k 0) (no! (string-append "a part of sort `" h "` written: not yet")))
        ((= k 1) (family-member s h ws))
        ((= k 2) (t-quote (show-syn s)))
        (else (no! (string-append "a part of type `" h "`: not yet")))))))
;; A description `s` the template writes, of world `w`, with parts or an ellipsis (step 2e): a
;; member of the library's family of lists of descriptions, made one (`elaborate.rs`'s
;; `desc_parts`). A form that binds, or names values, around a part binds the template's own
;; names alone there, where every part it mentions is a description part; else not yet.
(define desc-parts (->* (syn string) term)
  (lambda (s w)
    (begin
      (labels-in-desc! s)
      (tagcase s
        (lst (items d a b x) (desc-items s items w))
        (else y (no! "a dotted description with parts: not yet"))))))
(define desc-items (->* (syn syns-a string) term)
  (lambda (s items w)
    (let ((h (if (and (syn-symbol? (car items)) (not (mentions-param? (car items))))
                 (list (symbol->string (syn-symbol (car items))))
                 nil)))
      (cond
        ;; A form of descriptions the kernel says the scopes of (`description-forms`): its parts
        ;; placed by them, whatever they are; of a world of its own, moved, but where it refers to
        ;; a use's description or place binder.
        ((and (not (null? h)) (not (null? (candidates 5 (car h)))))
         (let ((v (if (mentions-dref? s) w (fresh!))))
           (desc-moved (apply-first (candidates 5 (car h)) (car (cdr (split s)))
                                    (tuple 0 "desc" (list v)) (string-append "`(" (car h) " …)`"))
                       v w)))
        ((and (not (null? h)) (str-in? (car h) desc-binds) (not (only-desc-parts? s)))
         (no! (string-append "`" (car h) "`, a description that binds or names values, around a "
                             "part not a description: not yet")))
        ((and (str-in? ":" (item-names items)) (not (only-desc-parts? s)))
         (no! (string-append "a procedure type's parameter named, `(x : T)`, around a part not a "
                             "description: not yet")))
        (else (desc-made s items w h))))))
(define desc-made (->* (syn syns-a string strs) term)
  (lambda (s items w h)
    (let ((labelled (get el-in-sum)) (outer (get el-label)))
      (begin
        (set el-in-sum (and (not (null? h)) (or (string=? (car h) "sumof")
                                                 (string=? (car h) "productof"))))
        (set el-label (if (and labelled (= (len items) 2) (label-part? (car items)))
                          (list (symbol->string (syn-symbol (car items))))
                          nil))
        ;; Of a world of its own, its parts' (each moved to the first's); or, where it refers to
        ;; a use's description or place binder, of the world it is wanted at, not moved.
        (let* ((v (if (mentions-dref? s) w (fresh!))) (made (family-member s descs-key (list v))))
          (begin
            (set el-in-sum labelled)
            (set el-label outer)
            (desc-moved (t-app (string-append (fam-name descs-key) "-desc") (list v) (list made))
                        v w)))))))
;;; ------------------------------------------------------------ macros a template defines

;; A name from outside the macro a template defines (step 2f): code of the world where it is
;; defined, which its uses' code may hold whatever their world (`m-from-def`).
(define outside-ref (->* (string ty) term)
  (lambda (n want)
    (if (sort-ty? want "code")
        (t-app "m-from-def" (list (string-append "o" (int->string (str-index n (get el-outside) 0)))
                                  (car (extract want 3)))
               (list (t-var n)))
        (no! (string-append "`" n "`, from outside the macro a template defines, where no "
                            "expression is wanted: not yet")))))
;; `(define-syntax n [σ] transformer)`, `s`, a definition from `ws`' first world to its second
;; (`elaborate.rs`'s `define_syntax`): the binder, and the transformer as the expansion writes it;
;; each clause of the macro it defines a witness, elaborated after this clause (`witnessed`).
(define define-syntax-made (->* (syn strs) term)
  (lambda (s ws)
    (let* ((items (tagcase s (lst (items d a b x) items) (else y nil))) (k (len items))
           (found (inner-at s)))
      (cond
        ((not (or (= k 3) (= k 4)))
         (no! (string-append "a `define-syntax` a template writes, not of a name and a "
                             "transformer: not yet")))
        ((null? found) (no! "a macro a template defines: not yet"))
        ((not (string=? (extract (car found) 3) "")) (no! (extract (car found) 3)))
        (else
          (let* ((a (car ws)) (b (car (cdr ws)))
                 ;; A use's binder of a macro of a signature (step 2g): defined as one.
                 (mac (binder-mac (nth items 1)))
                 (binder (elab (nth items 1) (tuple 0 (if (null? mac) "binder" (car mac))
                                                    (list a b))))
                 ;; A use's part in its transformer, placed where it may be placed more than once.
                 (made (begin (set el-in-many (+ (get el-in-many) 1))
                              (let ((r (rules-of (nth items (- k 1)) a)))
                                (begin (set el-in-many (- (get el-in-many) 1)) r))))
                 (n (get el-defined)) (u (set el-defined (+ n 1)))
                 (u (witnesses-added! (extract (car found) 4) n 0)))
            (let ((ctor (if (null? mac)
                            "m-define-syntax"
                            (string-append "m-" (car mac) "-define"))))
              (if (= k 4)
                  (t-app (string-append ctor "/sig") (list a b)
                         (list binder (t-quote (show-syn (nth items 2))) made))
                  (t-app ctor (list a b) (list binder made))))))))))
;; Each of clauses `cs`, the `i`th on, of the `n`th `define-syntax`, a witness waiting, its names
;; from outside those of this clause it writes; refused, a pattern variable of it the template's.
(define witnesses-added! (->* (inner-clauses int int) unit)
  (lambda (cs n i)
    (if (null? cs)
        #u
        (let ((clash (names-clashing (extract (car cs) 4))))
          (if (not (null? clash))
              (begin (no! (string-append "`" (car clash) "`, a pattern variable of the macro a "
                                         "template defines, a name of the template too: not yet"))
                     #u)
              (begin
                (set el-todo
                     (append (get el-todo)
                             (list (tuple (string-append (get el-clause) "-" (int->string n) "-"
                                                         (int->string i))
                                          (car cs)
                                          (outside-of (names-in (extract (car cs) 2) nil)
                                                      (extract (car cs) 4) nil)))))
                (witnesses-added! (cdr cs) n (+ i 1))))))))
;;; ------------------------------------------------------------ binders of macros (step 2g)

;; A template's own binder `n` of a macro, bound.
(define own-mac-bound (->* (string ty) term)
  (lambda (n want)
    (let ((t (own-bound n (extract want 3) "binder")) (h (extract want 2)))
      (begin
        (if (get el-finding) #u (set el-own (mac-marked n h (get el-own))))
        (tagcase t (t-app (c ws args) (t-app (string-append "m-own-" h) ws args)) (else y t))))))
;; `s`, a use of a macro a binder of sort `m` binds, where a `want` is wanted: its constructor,
;; `m-macI-use`, its binder at its head.
(define mac-use (->* (syn string ty) term)
  (lambda (s m want)
    (let ((e (mac-entry-of (substring m 3 (string-length m)) (get kernel-entries))))
      (if (null? e)
          (no! (string-append "a use of a macro a binder binds, `" m "`: not yet"))
          (let ((made (ty-of (extract (car e) 6) (extract (car e) 8))))
            (if (and (= (extract made 1) 0) (= (extract want 1) 0)
                     (string=? (extract made 2) (extract want 2)))
                (apply-first e s want "a use of a macro a binder binds")
                (no! (string-append "`" (show-syn s) "`, a use of a macro a binder binds, where it "
                                    "makes no " (if (= (extract want 1) 0)
                                                    (extract want 2)
                                                    "such part")))))))))
;; Transformer `s` as the expansion writes it, of world `w` (`elaborate.rs`'s `rules`).
(define rules-word (->* (syn string) term)
  (lambda (s w) (t-app "m-rules-word" (list w) (list (t-quote (show-syn s))))))
(define rules-of (->* (syn string) term)
  (lambda (s w)
    (if (syn-symbol? s)
        (let ((n (symbol->string (syn-symbol s))))
          (cond
            ((string=? n "...")
             (no! "`...` in a macro a template defines, the template's: not yet"))
            ((group-var? n (get el-groups))
             (no! (string-append "`" n "`, a part of a list by ellipsis, in a macro a template "
                                 "defines: not yet")))
            ((template-name? n)
             (t-app "m-code-rules" (list w) (list (elab s (tuple 0 "code" (list w))))))
            (else (rules-word s w))))
        (tagcase s
          (lst (items d a b x) (rules-list s items nil w))
          (dotted (items t d a b x) (rules-list s items (list t) w))
          (else y (rules-word s w))))))
(define rules-list (->* (syn syns-a syns-a string) term)
  (lambda (s items tail w)
    (cond
      ((and (= (len items) 2) (null? tail) (rules-dots? (car items)) (rules-dots? (nth items 1)))
       (t-app "m-rules-word" (list w) (list (t-quote "..."))))
      ((not (rules-found? (names-in s nil))) (rules-word s w))
      (else (rules-pairs items (if (null? tail)
                                   (t-app "m-rules-word" (list w) (list (t-quote "()")))
                                   (rules-of (car tail) w))
                         w)))))
(define rules-pairs (->* (syns-a term string) term)
  (lambda (items out w)
    (if (null? items)
        out
        (let ((r (rules-pairs (cdr items) out w)))
          (t-app "m-rules-pair" (list w) (list (rules-of (car items) w) r))))))
(define rules-dots? (->* (syn) bool)
  (lambda (x) (and (syn-symbol? x) (string=? (symbol->string (syn-symbol x)) "..."))))
(define rules-found? (->* (strs) bool)
  (lambda (xs)
    (and (not (null? xs))
         (or (string=? (car xs) "...") (template-name? (car xs))
             (group-var? (car xs) (get el-groups)) (rules-found? (cdr xs))))))
;; An expression the template writes, code of `w`.
(define code (->* (syn string) term)
  (lambda (s w)
    (let ((want (tuple 0 "code" (list w))))
      (cond
        ((tagcase s (vec (i d a b x) #t) (else y #f))
         (no! "an expression of `()` or a vector: not yet"))
        ((syn-nil? s) (no! "an expression of `()` or a vector: not yet"))
        ((not (listish? s))
         (t-app "m-free" (list w) (list (t-quote (show-syn s)))))
        ((let ((h (head-name s))) (and (not (null? h)) (not (null? (mac-of (car h) w)))))
         (mac-use s (car (mac-of (car (head-name s)) w)) want))
        (else
          (let ((h (head-name s)))
            (if (and (not (null? h)) (null? (param-of (car h) (get el-params))))
                (let ((cs (candidates 0 (car h))))
                  (cond ((and (str-in? (car h) (get el-own-names))
                              (or (el-macro? (car h)) (not (null? cs))))
                         (no! (own-head (car h))))
                        ;; A use of a macro, before a kernel form of its name.
                        ((el-macro? (car h))
                         (use-applied (car h) "code" (car (cdr (split s))) want))
                        ((not (null? cs))
                         (apply-first cs (car (cdr (split s))) want
                                      (string-append "`(" (car h) " …)`")))
                        ((reserved? (car h))
                         (no! (string-append "a form the kernel has no signature for, `" (car h)
                                             "`: not yet")))
                        (else (construct-or-app s h want))))
                (construct-or-app s h want))))))))
;; A keyword's construction, its tag written or a label part; else an application.
(define construct-or-app (->* (syn strs ty) term)
  (lambda (s h want)
    (let ((label (or (syn-keyword? (car (split s)))
                     (and (not (null? h)) (let ((p (param-of (car h) (get el-params))))
                                            (and (not (null? p)) (= (extract (car p) 1) 2)))))))
      (if (and label (not (null? (candidates 0 "%construct"))))
          (apply-first (candidates 0 "%construct") s want "a construction")
          (apply-first (candidates 0 "%app") s want "an application")))))
;; Definitions the template writes, a form from `ws`'s first world to its second.
(define form (->* (syn strs) term)
  (lambda (s ws)
    (let* ((h (head-name s)) (cs (if (null? h) nil (candidates 1 (car h))))
           (m (if (null? h) nil (mac-of (car h) (car ws)))))
      (cond ((not (null? m)) (mac-use s (car m) (tuple 0 "form" ws)))
            ((and (not (null? h)) (str-in? (car h) (get el-own-names))
                  (or (el-macro? (car h)) (not (null? cs))))
             (no! (own-head (car h))))
            ((and (not (null? h)) (null? (param-of (car h) (get el-params))) (el-macro? (car h)))
             (use-applied (car h) "form" (car (cdr (split s))) (tuple 0 "form" ws)))
            ((and (not (null? h)) (string=? (car h) "define-syntax")) (define-syntax-made s ws))
            ((null? cs)
             (no! (string-append "`" (show-syn s) "` where a definition is wanted: not yet")))
            (else (apply-first cs (car (cdr (split s))) (tuple 0 "form" ws) "a definition"))))))
(define own-head (->* (string) string)
  (lambda (h)
    (string-append "the template's own binder `" h "` written where a form or a macro reads its "
                   "name: not yet")))
;; A use of macro `h`, its operands `s`, where a `sort` is wanted (`want`): its constructor applied
;; (`Lib::uses_of`), or why not.
(define use-applied (->* (string string syn ty) term)
  (lambda (h sort s want)
    (let* ((w (use-why h (get use-aliases)))
           (aliased (named-in? h (get use-aliases)))
           (all (if aliased (append (candidates 0 w) (candidates 1 w)) (candidates 3 h))))
      (if (null? all)
          (no! (string-append "a use of a macro, `" h "`: "
                              (if aliased
                                  (string-append "an alias of a form the kernel has no signature "
                                                 "for, `" w "`: not yet")
                                  (use-why h (get uses-not)))))
          (let ((is (of-sort all sort)))
            (if (null? is)
                (no! (string-append "a use of a macro, `" h "`, where it makes no " sort))
                (apply-first is s want (string-append "a use of `" h "`"))))))))
;; `s` as a member of family `f`, of worlds `ws`.
(define family-member (->* (syn string strs) term)
  (lambda (s f ws)
    (let ((cs (candidates 2 f)))
      (cond
        ((null? cs) (no! (string-append "a family the kernel has not, `" f "`: not yet")))
        ((dotted-tail? s) (ellipsis cs s (car (split s)) (car (cdr (split s))) f ws))
        (else (begin (if (= (length ws) 3) (ribbed! (fitting cs s) (car ws)) #u)
                     (apply-first cs s (tuple 1 f ws) "a part")))))))
;; A member of a family that binds: each use's binder written in it, `parts`, one of its rib, whose
;; scope is world `h`.
(define fitting (->* ((listof entry acyclic) syn) syns-a)
  (lambda (cs s)
    (if (null? cs)
        nil
        (let ((fit (fits (extract (car cs) 4) s)))
          (if (extract fit 1) (extract fit 2) (fitting (cdr cs) s))))))
;;; ------------------------------------------------------------ ellipses

;; `(t ... . rest)`, `s`, as family `f` of worlds `ws`, its members `cs`, `d` its `(... . rest)`
;; (`elaborate.rs`'s `ellipsis`, which says how): a loop over the group `t`'s pattern variables are
;; of; or the group itself, where `t` is its elements' pattern and `f` its family.
(define ellipsis (->* ((listof entry acyclic) syn syn syn string strs) term)
  (lambda (cs s t d f ws)
    (let* ((rest (car (cdr (split d))))
           (names (names-in t nil)) (drivers (drivers-of (get el-groups) names 0)))
      (cond
        ((null? drivers) (no! "an ellipsis over no pattern variable under one: not yet"))
        ((not (null? (cdr drivers)))
         (no! "a part repeated over two of the pattern's lists by ellipsis together: not yet"))
        (else
          (let* ((gk (car drivers)) (g (scope-at (get el-groups) gk)) (gt (extract g 2))
                 (gf (extract gt 2)) (gws (extract gt 3)))
            (cond
              ((not (= (extract gt 1) 1)) (no! "a group not of a family"))
              ((and (syn-nil? rest) (string=? gf f)
                    (string=? (show-syn t) (show-syn (extract g 3))))
               ;; Under the template's own binders, of one world, weakened by its family's map, as
               ;; a parameter's (`param`); else not yet.
               (let ((r (if (and (= (length gws) 1) (= (length ws) 1)
                                 (not (string=? (world-found (car gws)) (world-found (car ws)))))
                            (fam-weakened (t-var (extract g 1)) gf (car gws) (car ws))
                            (tuple "" (the terms nil)))))
                 (cond
                   ((not (string=? (extract r 1) ""))
                    (no! (string-append "`" (extract g 1) "`, a list by ellipsis passed whole, "
                                        "under the template's own binder: " (extract r 1))))
                   ((not (null? (extract r 2))) (car (extract r 2)))
                   ((and (not (null? gws)) (not (null? ws))
                         (not (string=? (world-found (car gws)) (world-found (car ws))))
                         (not (var? (world-found (car ws))))
                         (not (null? (own-at-world (world-found (car ws))))))
                    (no! (string-append "`" (extract g 1) "`, a list by ellipsis passed "
                                        "whole, under the template's own binder: not yet")))
                   (else (begin (unify-all! gws ws) (t-var (extract g 1)))))))
              (else
                ;; A template's own binder in each repetition, under no ellipsis within it: its
                ;; own loop.
                (let ((lp (loop-named (names-unrepeated t nil) (extract g 4))))
                  (cond
                    ((null? lp) (if (use-under-own? ws gws) (use-loop cs s t d rest f ws gk g)
                                    (looped cs s t d rest f ws gk g)))
                    ((not (all-same? lp (car lp)))
                     (no! (string-append "two of a template's own binders, `" (car lp)
                                         "` and another, in each repetition: not yet")))
                    (else (own-loop cs s d rest f ws gk g (car lp)))))))))))))
(define looped (->* ((listof entry acyclic) syn syn syn syn string strs int scope) term)
  (lambda (cs s t d rest f ws gk g)
    (let* ((n (get el-loops)) (u (set el-loops (+ n 1)))
           (gt (extract g 2)) (gws (extract gt 3))
           (chain (= (length gws) 3))
           (at (string-append "i" (int->string n))) (next (string-append "j" (int->string n)))
           (scrut-ws (if chain (list (car gws) at (car (cdr (cdr gws)))) gws))
           (tws (fresh-each ws)) (u (own-pre-unified! ws tws gws chain 0)) (built (tuple 1 f tws))
           (saved-ps (get el-params)) (saved-gs (get el-groups))
           (u (set el-groups (scopes-but saved-gs gk)))
           (ta (take-apart g n scrut-ws next)))
      (if (null? ta)
          (t-var "")
          (let ((x (car ta)))
            (one-arm cs s d rest f ws gws g n chain at next tws built (extract x 5) (extract x 1)
                     (extract x 2) (extract x 3)
                     (append (extract x 4) (list (string-append "%r" (int->string n))))
                     saved-ps saved-gs))))))
;; `(t ... . rest)`, `s`, as family `f` of worlds `ws`, each `t` binding the template's own binder
;; `name` (`elaborate.rs`'s `own_loop`, which says how), over group `g`, the `gk`th: the loop,
;; pending till the form whose part it is is made (`apply-first`); this part, that list, `%clN`.
(define own-loop (->* ((listof entry acyclic) syn syn syn string strs int scope string) term)
  (lambda (cs s d rest f ws gk g name)
    (let ((gws (extract (extract g 2) 3)) (one (hole-fit cs s d)))
      (cond
        ((= (length gws) 3) (loop-no! name "over a list that binds"))
        ((not (syn-nil? rest)) (loop-no! name "a part after the repetitions"))
        ((null? one) (loop-no! name "the family's members not fitting"))
        (else
          (let* ((inst (instance (extract (car one) 1))) (result (extract inst 2))
                 (b (if (= (extract result 1) 1) (binder-part (extract (car one) 2) (extract inst 1)
                                                              name)
                        nil))
                 (cur (if (null? b) nil (positions-of (extract result 3)
                                                      (world-found (extract (car b) 2)) 0)))
                 (ends (ends-of cs)))
            (cond
              ((not (= (extract result 1) 1)) (loop-no! name "not a family's member"))
              ((null? b) (loop-no! name "not a binder of the repeated member"))
              ((null? cur) (loop-no! name "its world not one of the list's"))
              ((not (and (not (null? ends)) (null? (cdr ends))))
               (loop-no! name "of a family of no one end"))
              (else
                (own-loop-at cs s d rest f ws gk g name (extract (car b) 1) cur (car ends))))))))))
;; `(t ... . rest)`, `s`, as family `f` of worlds `ws`, over group `g`, the `gk`th, of a use's
;; binders, the list placed under the template's own binders (`elaborate.rs`'s `use_loop`, which
;; says how): pending till the form whose part it is is made; this part, that list, `%clN`.
(define use-loop (->* ((listof entry acyclic) syn syn syn syn string strs int scope) term)
  (lambda (cs s t d rest f ws gk g)
    (let ((one (hole-fit cs s d)))
      (if (null? one)
          (use-no! g "the family's members not fitting")
          (let* ((inst (instance (extract (car one) 1))) (result (extract inst 2))
                 (b (if (= (extract result 1) 1)
                        (binder-part-of (extract (car one) 2) (extract inst 1) (extract g 4))
                        nil))
                 (cur (if (null? b) nil (positions-of (extract result 3) (world-found (car b)) 0)))
                 (ends (ends-of cs)))
            (cond
              ((not (= (extract result 1) 1)) (use-no! g "not a family's member"))
              ((null? b) (use-no! g "its binder not the group's"))
              ((null? cur) (use-no! g "its binder's world not one of the list's"))
              ((not (and (not (null? ends)) (null? (cdr ends))))
               (use-no! g "of a family of no one end"))
              (else (use-loop-at cs s t d rest f ws gk g cur (car ends)))))))))
(define use-loop-at
  (->* ((listof entry acyclic) syn syn syn syn string strs int scope (listof int acyclic) entry)
       term)
  (lambda (cs s t d rest f ws gk g cur end)
    (let ((et (extract (instance end) 2)))
      (if (not (= (extract et 1) 1))
          (use-no! g "not a family's member")
          (let ((es (ends-where (extract et 3) (extract et 3) cur 0))
                (start (nth-world ws (car cur))))
            (if (not (own-world? start))
                (use-no! g "where it starts not the template's own world")
                (let* ((n (get el-loops)) (u (set el-loops (+ n 1))) (k (int->string n))
                       (en (string-append "e" k)))
                  (if (end-known? ws es en)
                      (use-no! g "where it ends a world known")
                      (let* ((u (each-unified! ws es en)) (u (each-unified! ws (cdr cur) start))
                             (saved (tuple (get el-params) (get el-groups) (get el-lifted)))
                             (u (set el-groups (scopes-but (get el-groups) gk)))
                             (ta (take-apart g n (extract (extract g 2) 3) (string-append "j" k))))
                        (if (null? ta)
                            (t-var "")
                            (use-loop-arm cs s t d rest f ws gk g es k en start (car ta)
                                          saved)))))))))))
;; The first element of a use's binders' loop, the `k`th, before the rest, an ordinary loop over
;; the group's rest; the loop pending (`elaborate.rs`'s `use_loop`).
(define use-loop-arm
  (->* ((listof entry acyclic) syn syn syn syn string strs int scope (listof int acyclic) string
        string string taken
        (tupleof (listof (tupleof string ty) acyclic) scopes (listof (tupleof string string term)
                                                                     acyclic)))
       term)
  (lambda (cs s t d rest f ws gk g es k en start x saved)
    (let* ((gws (extract (extract g 2) 3)) (b (car (cdr (cdr gws))))
           (rest-ty (last-ty (extract (arm-types (extract x 2) gws (string-append "j" k)) 3)))
           (ps (append (extract x 4) (list (string-append "%r" k))))
           (u (set el-depth (+ (get el-depth) 1)))
           (made (apply-hole cs s d (tuple 1 f (at-each ws es b 0))
                             (t-var (string-append "%rest" k))))
           (u (set el-depth (- (get el-depth) 1))))
      (if (not (el-ok?))
          (t-var "")
          (let* ((u (begin (set el-params (extract saved 1)) (set el-lifted (extract saved 3))
                           (set el-groups (scope-replaced (extract saved 2) gk
                                                          (tuple (string-append "%r" k) rest-ty
                                                                 (extract g 3) (extract g 4))))))
                 (rest-term (ellipsis cs s t d f (extract made 1)))
                 (u (begin (set el-params (extract saved 1)) (set el-groups (extract saved 2))
                           (set el-lifted (extract saved 3)))))
            (if (not (el-ok?))
                (t-var "")
                ;; No element: where the list ends, where it starts.
                (let* ((end-term (elab rest (tuple 1 f (at-each ws es start 0))))
                       (cast (t-app "m-code-cast" (list b (car (cdr gws)))
                                    (list (t-var (string-append "q" k)) (t-var "%c"))))
                       (le (weakened cast (car (cdr gws)) start))
                       (lp (t-use-loop k en start b (extract g 2) (tuple 1 f ws) (tuple 2 "" nil)
                                       (t-var (extract g 1)) (eq? (car (extract x 5)) (extract x 1))
                                       (extract x 3) ps end-term le (extract made 2) rest-term
                                       (t-var ""))))
                  (begin
                    (set el-loops-at (cons (tuple k "" "" en b (get el-depth) #f "")
                                           (get el-loops-at)))
                    (set el-pending (cons lp (get el-pending)))
                    (t-var (string-append "%cl" k))))))))))
(define own-loop-at
  (->* ((listof entry acyclic) syn syn syn string strs int scope string syn (listof int acyclic)
        entry)
       term)
  (lambda (cs s d rest f ws gk g name binder cur end)
    (let ((et (extract (instance end) 2)))
      (if (not (= (extract et 1) 1))
          (loop-no! name "not a family's member")
          (let* ((es (ends-where (extract et 3) (extract et 3) cur 0))
                 (n (get el-loops)) (u (set el-loops (+ n 1))) (k (int->string n))
                 (at (string-append "i" k)) (en (string-append "e" k)))
            ;; Where the list ends, as the form has it, the world its `k` is told.
            (if (end-known? ws es en)
                (loop-no! name "where its list ends a world known")
                (let* ((u (each-unified! ws es en)) (start (nth-world ws (car cur)))
                       (u (each-unified! ws (cdr cur) start))
                       (tws (at-each ws cur at 0)) (built (tuple 1 f tws))
                       (saved-ps (get el-params)) (saved-gs (get el-groups))
                       (u (set el-groups (scopes-but saved-gs gk)))
                       (ta (take-apart g n (extract (extract g 2) 3) (string-append "j" k))))
                  (cond
                    ((null? ta) (t-var ""))
                    ((not (string=? (extract (car ta) 3) ""))
                     (loop-no! name "over a list whose member has a world of its own"))
                    (else
                      (own-loop-arm cs s d rest f g name binder cur k at en start tws built
                                    (car ta) saved-ps saved-gs))))))))))
;; The repetition of an own binder's loop, the `k`th, elaborated, the rest of the list `%clK`; the
;; loop pending, the references to its binders the group of `name` where the list ends.
(define own-loop-arm
  (->* ((listof entry acyclic) syn syn syn string scope string syn (listof int acyclic) string
        string string string strs ty taken (listof (tupleof string ty) acyclic) scopes)
       term)
  (lambda (cs s d rest f g name binder cur k at en start tws built x saved-ps saved-gs)
    (let* ((ps (append (extract x 4) (list (string-append "%r" k))))
           (u (set el-loops-at (cons (tuple k name at en start (+ (get el-depth) 1) #t "")
                                     (get el-loops-at))))
           (u (set el-depth (+ (get el-depth) 1)))
           (made (apply-hole cs s d built (t-var (string-append "%cl" k))))
           (u (set el-depth (- (get el-depth) 1))))
      (if (not (el-ok?))
          (t-var "")
          (let* ((l (car (get el-loops-at))) (fk (extract l 8))
                 (u (set el-loops-at (cons (loop-at-armed l) (cdr (get el-loops-at))))))
            (if (string=? fk "")
                (loop-no! name "its binder not made")
                (let* ((o (car (own-at-world fk)))
                       (u (holes-unified! (extract made 1) tws cur fk 0))
                       ;; The list's end, where the last repetition's binder is.
                       (end-term (elab rest (tuple 1 f (ended-each tws at en))))
                       (u (begin (set el-params saved-ps) (set el-groups saved-gs)))
                       (rf (refs-family))
                       (rms (if (null? rf) nil (candidates 2 (car rf))))
                       (r-end (first-with rms #t)) (r-one (first-with rms #f)))
                  (if (or (null? r-end) (null? r-one))
                      (loop-no! name "no list of code known")
                      (let ((refs (tuple (string-append "%refs" k) (tuple 1 (car rf) (list en))
                                         binder (list name)))
                            (lp (t-own-loop k at en start (extract g 2) built (tuple 2 "" nil)
                                            (t-var (extract g 1))
                                            (eq? (car (extract x 5)) (extract x 1))
                                            ps end-term (extract made 2) (extract o 2) fk (car rf)
                                            (ctor (car r-end)) (ctor (car r-one))
                                            (null? (extract (car rms) 5)) (t-var ""))))
                        (begin (set el-groups (append (get el-groups) (list refs)))
                               (set el-pending (cons lp (get el-pending)))
                               (t-var (string-append "%cl" k))))))))))))
(define one-arm
  (->* ((listof entry acyclic) syn syn syn string strs strs scope int bool string string strs ty
        (listof entry acyclic) entry entry string strs (listof (tupleof string ty) acyclic) scopes)
       term)
  (lambda (cs s d rest f ws gws g n chain at next tws built gms end one poly ps saved-ps saved-gs)
    (let* ((name (string-append "%loop" (int->string n)))
           (r (t-var (string-append "%r" (int->string n))))
           (u (set el-depth (+ (get el-depth) 1)))
           (made (apply-hole cs s d built (t-app name (if chain (list next) nil) (list r))))
           (u (set el-depth (- (get el-depth) 1)))
           ;; What the rest of the group makes is of the worlds one element on.
           (u (if (el-ok?) (rest-unified! (extract made 1) tws chain at next) #u))
           (own (str-in? next (found-each tws)))
           (u (begin (set el-params saved-ps) (set el-groups saved-gs))))
      (cond
        ((not (el-ok?)) (t-var ""))
        (own (no! "a part repeated whose worlds are an element's own: not yet"))
        ;; A list that binds made of one the signature says binds nothing.
        ((and (= (length ws) 3) (not chain))
         (no! (string-append "a list by ellipsis that binds, made of one whose signature binds "
                             "nothing: not yet")))
        (else (loop-made name rest f ws gws g n chain at tws built gms end
                         (tuple poly ps (extract made 2))))))))
;; The loop: at the end, `rest`, at the worlds where the group's binders end, made those of the
;; loop, by the eliminator's word that they are one; from where the group starts.
(define loop-made
  (->* (string syn string strs strs scope int bool string strs ty (listof entry acyclic) entry
        (tupleof string strs term))
       term)
  (lambda (name rest f ws gws g n chain at tws built gms end one-arm)
    (let* ((end-w (if chain (car (cdr (cdr gws))) ""))
           (q (string-append "q" (int->string n)))
           (end-arm (if chain
                        (let ((r (elab rest (tuple 1 f (ends-at tws at end-w)))))
                          (tuple "" (list q) (t-cast (tuple 1 f tws) end-w q at r)))
                        (tuple "" (the strs nil) (elab rest built))))
           (arms (if (eq? (car gms) end) (list end-arm one-arm) (list one-arm end-arm)))
           (u (if (loop-under-own? ws tws chain at (if chain (car (cdr gws)) ""))
                  (begin (no! (string-append "`" (extract g 1) "`, a list by ellipsis repeated "
                                             "under the template's own binder, its worlds from "
                                             "outside it: not yet"))
                         #u)
                  (rest-unified! ws tws chain at (if chain (car (cdr gws)) ""))))
           (scrut (tuple 1 (extract (extract g 2) 2) (if chain (list (car gws) at end-w) gws))))
      (t-loop name (if chain at "") scrut built (if chain (car (cdr gws)) "") (t-var (extract g 1))
              (t-case scrut built "%g" arms)))))
;; `apply-first`, the part `d` the rest's, `hole`: the worlds of what the rest makes, and the term.
(define apply-hole (->* ((listof entry acyclic) syn syn ty term) (tupleof strs term))
  (lambda (es s d want hole)
    (if (null? es)
        (begin (no! (string-append "a part repeated the family's members do not fit: `"
                                   (show-syn s) "`"))
               (tuple nil (t-var "")))
        (let ((fit (fits (extract (car es) 4) s)))
          (if (not (and (extract fit 1) (not (null? (extract fit 2)))
                        (string=? (show-syn (last-syn (extract fit 2))) (show-syn d))))
              (apply-hole (cdr es) s d want hole)
              (let* ((inst (instance (car es))) (params (extract inst 1)) (result (extract inst 2)))
                (begin
                  (if (and (= (extract result 1) 1) (= (extract want 1) 1))
                      (unify-all! (extract result 3) (extract want 3))
                      #u)
                  (let ((last (last-ty params)))
                    (if (not (= (extract last 1) 1))
                        (apply-hole (cdr es) s d want hole)
                        (let ((args (entry-parts (car es) (but-last (extract fit 2)) params)))
                          (tuple (extract last 3)
                                 (t-app (ctor (car es)) (extract inst 3)
                                        (append args (list hole))))))))))))))
;; The first of entries `es` whose signature `s` fits, applied to its parts, its result `want`.
(define apply-first (->* ((listof entry acyclic) syn ty string) term)
  (lambda (es s want what)
    (if (null? es)
        (no! (string-append what " the kernel's signatures do not fit: `" (show-syn s) "`"))
        (let ((fit (fits (extract (car es) 4) s)))
          (if (not (extract fit 1))
              (apply-first (cdr es) s want what)
              (let* ((inst (instance (car es))) (params (extract inst 1)) (result (extract inst 2)))
                (begin
                  (if (or (and (= (extract result 1) 0) (= (extract want 1) 0))
                          (and (= (extract result 1) 1) (= (extract want 1) 1)))
                      (unify-all! (extract result 3) (extract want 3))
                      #u)
                  ;; A member whose last part is the family's rest: the worlds its constructors say
                  ;; first (`elaborate.rs`'s `apply_first`).
                  (if (or (null? params) (null? (extract fit 2))) #u
                      (let ((l (last-ty params)))
                        (if (and (= (extract want 1) 1) (= (extract l 1) 1)
                                 (string=? (extract l 2) (extract want 2)))
                            (tail-worlds! (last-syn (extract fit 2)) l)
                            #u)))
                  (let ((before (terms-count (get el-pending) 0)))
                    (own-loops-made (t-app (ctor (car es)) (extract inst 3)
                                           (entry-parts (car es) (extract fit 2) params))
                                    result before)))))))))
;; The worlds of family part `s`, where `want` is wanted, as the constructors that fit it say, and
;; those of its family parts, none elaborated, none of a repetition's (`elaborate.rs`'s
;; `tail_worlds`).
(define tail-worlds! (->* (syn ty) unit)
  (lambda (s want)
    (if (or (not (= (extract want 1) 1)) (dotted-tail? s)) #u
        (tail-fit! (candidates 2 (extract want 2)) s want))))
(define tail-fit! (->* ((listof entry acyclic) syn ty) unit)
  (lambda (es s want)
    (if (null? es) #u
        (let ((fit (fits (extract (car es) 4) s)))
          (if (not (extract fit 1)) (tail-fit! (cdr es) s want)
              (let* ((inst (instance (car es))) (r (extract inst 2)))
                (begin (if (= (extract r 1) 1) (unify-all! (extract r 3) (extract want 3)) #u)
                       (tail-parts! (extract fit 2) (extract inst 1)))))))))
(define tail-parts! (->* (syns-a (listof ty acyclic)) unit)
  (lambda (ps ts)
    (if (or (null? ps) (null? ts)) #u
        (begin (if (= (extract (car ts) 1) 1) (tail-worlds! (car ps) (car ts)) #u)
               (tail-parts! (cdr ps) (cdr ts))))))
;; Entry `e`'s parts `ps`, each where its `ts` is wanted: its labels written as keywords or pattern
;; variables, and each inside a `many` part where its signature says so.
(define entry-parts (->* (entry syns-a (listof ty acyclic)) terms)
  (lambda (e ps ts)
    (begin (labels-written! (extract e 4) ps) (elab-parts ps ts (many-flags (extract e 4))))))
;; Parts `ps`, each where its `ts` is wanted, inside a `many` part where its `ms` says so.
(define elab-parts (->* (syns-a (listof ty acyclic) (listof bool acyclic)) terms)
  (lambda (ps ts ms)
    (if (or (null? ps) (null? ts) (not (el-ok?)))
        nil
        (let* ((m (if (null? ms) 0 (if (car ms) 1 0)))
               (x (begin (set el-in-many (+ (get el-in-many) m)) (elab (car ps) (car ts))))
               (u (set el-in-many (- (get el-in-many) m))))
          (cons x (elab-parts (cdr ps) (cdr ts) (if (null? ms) nil (cdr ms))))))))
;;; ------------------------------------------------------------ a clause

;; Clause `p` waiting (`pending`: its macro, its template, its worlds, parameters, result,
;; families, whether its result is open, its loose binders) elaborated: a definition `m-clause` of
;; the clause's type, for FX-26's checker, after the macro's own families (`own-library`); or
;; `not elaborated: ` and why. The library as it was after.
(define clause-elaborated (->* (pending) string)
  (lambda (p)
    (let* ((saved (own-saved)) (r (with-own p)))
      (begin (own-restored! saved) r))))
(define with-own (->* (pending) string)
  (lambda (p)
    (let ((ext (begin (set el-clause "m-clause") (set el-outside nil)
                      (let ((fs (inner-collect! p)))
                        (own-library fs (extract p 2) (clause-deltas p))))))
      (if (not (string=? (extract ext 2) ""))
          (string-append "not elaborated: " (extract ext 2))
          (let ((r (clause-made p)))
            (if (not-elaborated? r) r (string-append (extract ext 1) r)))))))
(define clause-made (->* (pending) string)
  (lambda (p)
    (let ((ps (extract p 4)) (fs (extract p 6)))
      (begin
        (set el-name (extract p 1))
        (let ((pre (first-why ps fs))
              (once (extract (placed-once (extract p 2) 0 (extract p 12) nil) 1)))
          (if (not (string=? once ""))
              once
              (if (not (string=? pre ""))
                  (string-append "not elaborated: " pre)
                  ;; The first pass finds the template's own binders; the second, them known,
                  ;; elaborates.
                  (let ((said (elaborated-said p (passes p nil))))
                    (if (not-elaborated? said) said (witnessed (get el-todo) said))))))))))
;; Clause text `said`, after the witnesses `ws` of the macros its template defines, each elaborated
;; (step 2f); or why one is not.
(define witnessed (->* ((listof witness acyclic) string) string)
  (lambda (ws said)
    (if (null? ws)
        said
        (let ((w (begin (set el-clause (extract (car ws) 1)) (set el-outside (extract (car ws) 3))
                        (clause-made (extract (car ws) 2)))))
          (if (not-elaborated? w) w (string-append w (witnessed (cdr ws) said)))))))
(define not-elaborated? (->* (string) bool)
  (lambda (r) (or (and (>= (string-length r) 15) (string=? (substring r 0 15) "not elaborated:"))
                  (and (>= (string-length r) 9) (string=? (substring r 0 9) "refused: ")))))
;; Passes over clause `p`'s template, from its own binders' names `names`: the first finds them;
;; one that binds one not found (the first stops where it fails) is made again, until none is new,
;; so that no name of one is read as free before it.
(define passes (->* (pending strs) pass)
  (lambda (p names)
    (let* ((lb (length (get el-loop-names))) (db (length (get el-own-dnames)))
           (r (elaborated-pass p names))
           ;; Those binding descriptions, found by the passes after the first.
           (u (if (null? names) #u
                  (set el-own-dnames (dnames-onto (get el-own) (get el-own-dnames)))))
           ;; And one bound under an ellipsis, which the loop around it is to make.
           (grown (or (and (not (null? names)) (> (length (get el-loop-names)) lb))
                      (and (not (null? names)) (> (length (get el-own-dnames)) db))))
           (more (if (null? names) (get el-own-names) (names-onto (get el-own) names)))
           (more (if grown (append more (not-in (get el-loop-names) more)) more)))
      (if (or grown (> (length more) (length names))) (passes p more) r))))
(define dnames-onto (->* (owns strs) strs)
  (lambda (os out)
    (cond ((null? os) out)
          ((or (string=? (extract (car os) 6) "binder") (str-in? (extract (car os) 1) out))
           (dnames-onto (cdr os) out))
          (else (dnames-onto (cdr os) (append out (list (extract (car os) 1))))))))
(define names-onto (->* (owns strs) strs)
  (lambda (os out)
    (cond ((null? os) out)
          ((str-in? (extract (car os) 1) out) (names-onto (cdr os) out))
          (else (names-onto (cdr os) (append out (list (extract (car os) 1))))))))
;; One pass over clause `p`'s template, its own binders' names `names` (none: the first pass,
;; which finds them): its result's type and its term.
(define-type pass (tupleof ty term (listof (tupleof string ty) acyclic)))
(define elaborated-pass (->* (pending strs) pass)
  (lambda (p names)
    (let ((ps (extract p 4)) (fs (extract p 6)))
      (begin
        (set el-binds nil) (set el-count 0) (set el-open nil) (set el-why "") (set el-not-yet "")
        (set el-own-names names) (set el-own nil) (set el-finding (null? names))
        (set el-lifted nil) (set el-rib-of nil)
        (set el-loops-at nil) (set el-looped nil) (set el-pending nil) (set el-weakens nil)
        (set el-quoted nil) (set el-groups nil) (set el-loops 0) (set el-depth 0) (set el-defined 0)
        (if (null? names) (begin (set el-loop-names nil) (set el-own-dnames nil)) #u)
        (set el-todo nil) (set el-affine (extract p 12)) (set el-in-many 0)
        (let* ((params (clause-params (mac-typed ps (macro-binders (extract p 10) (extract p 11)))
                                      fs (extract p 8)))
               (u (set el-params (ungrouped params (extract p 9))))
               (u (set el-groups (scoped params (extract p 9) 0)))
               (r0 (ty-of (extract p 5) fs))
               (result (if (and (extract p 7) (sort-ty? r0 "form"))
                           (tuple 0 "form" (list (car (extract r0 3)) (fresh!)))
                           r0))
               (term (elab (extract p 2) result)))
          (tuple result term params))))))
;; The pass `r` said: the definition, or `not elaborated: ` and why.
(define elaborated-said (->* (pending pass) string)
  (lambda (p r)
    (let ((result (extract r 1)) (params (extract r 3)))
      (cond
        ((not (el-ok?)) (why-said (get el-why)))
        ((not (string=? (get el-not-yet) "")) (string-append "not elaborated: " (get el-not-yet)))
        ((not (null? (get el-pending)))
         "not elaborated: a list of a template's own binders, by ellipsis, in no form: not yet")
        (else
          (let* ((u (settled! (extract r 2)))
                 (rlib (begin (set el-result-lib (lib-ty result)) (get el-result-lib)))
                 ;; A clause with loops reads them, and may not end, as the checker sees it.
                 (u (set el-eff (if (null? (get el-own)) "(maxeff (read @globals) spin)"
                                    "(maxeff (read @globals) gensym spin)")))
                 (body (rendered (freshes (reverse (get el-own)) (extract r 2))))
                 (libs (append (outside-types (get el-outside) 0) (lib-tys params)))
                 (all (worlds-all (append (extract p 3) nil) params result))
                 (all (append (outside-worlds (get el-outside) 0)
                              (append all (not-in (get el-open) all))))
                 (ws (spaced (typed all))))
            (if (own-in-types? (cons result (tys-of params)))
                "not elaborated: a template's own binder in what its uses define: not yet"
                (string-append (maps-beside)
                               "(define* " (get el-clause) " (poly (" ws ") (subr "
                               (cond ((> (get el-loops) 0) (get el-eff))
                                     ((not (null? (get el-weakens))) (get el-eff))
                                     ((null? (get el-own)) "pure")
                                     (else "(maxeff gensym spin)"))
                               " ("
                               (spaced libs) ") " rlib "))\n  (plambda (" ws ") (lambda ("
                               (spaced (append (get el-outside) (names-of params))) ") " body
                               ")))\n"))))))))
