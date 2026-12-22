;;; One checker for macros, step 2b (`docs/research/macros-one-checker.md`): a `syntax-rules`
;;; clause's template elaborated into the library's constructors, a definition of the type step 2a
;;; gives the clause, for FX-26's checker to check; as the Rust expander's `macros/elaborate.rs`
;;; has it, which says how, the same text. Each clause the expander translated where
;;; `FIXPT_MACRO_WORLDS=1` (`macros-worlds.fx`'s `w-pending`) is said once its macro is defined,
;;; before its templates' checks. On top of `macros-templates.fx`, which it loads and gives on
;;; (`templates-module`'s names the parser takes), so that the parser's instances are one.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define inner-module ((proj (load-module "fx26:macros-inner.fx") rs re rm rc rp)))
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
(import own-module own-library own-saved own-restored! uses-not macro-binders mac-typed)
(import templates-module mac-word? mref-word?)
(define kernel-worlds (with templates-module kernel-worlds))
;; What the front end's entry `elaborator-said` gives (`conductor.fx`): of `text` "library", the
;; library and each constructor it cannot write yet; "refused", the clauses of each definition
;; Herman's checker refused, elaborated, as `each-said!` says them, for shadow mode (`syn.rs`'s
;; `check_with_fx26_checker`); else the kernel's forms over worlds.
(define elaborator-said (->* (string) strs)
  (lambda (text)
    (cond ((string=? text "library") (kernel-library))
          ((not (string=? text "refused")) (kernel-worlds))
          ((null? (get w-refused)) nil)
          (else (let ((ps (get w-refused))) (begin (set w-refused nil) (library-ready!)
                                                   (clauses-said ps)))))))
(import terms-module fresh! var? world-found unify! unify-all! type-world ty-of sort-ty? lib-ty
        type-worlds t-var t-quote t-app t-fresh t-loop t-case t-cast t-moved settled! el-binds
        el-count el-open rendered str-in? el-result-lib el-eff bound-to (type ty term terms strs))
(import inner-module inner-collect! inner-at el-params el-name el-why el-own-names el-own el-finding
        el-not-yet el-ok? el-groups el-loops el-depth el-clause el-outside el-defined el-todo
        el-in-sum el-label no! param-of head-name listish? has-dots? names-in group-var?
        mentions-param? str-index outside-worlds outside-types template-name? names-clashing
        said-named? outside-of sub-pair? sym-names ungrouped group-named? scoped desc-binds
        descs-key item-names label-part? length length-onto any-of? ones-of others-of scope-at
        scopes-but el-lifted el-rib-of own-named? own-count own-at-world scope-of evidence
        reaches? within-rib? weakened mref-weakened binder-lifted inner-found past-use? mac-head?
        mac-param-ref mac-misbound? lifted mac-marked own-mac-ref mac-of mac-entry-of binder-mac
        ribbed! clause-deltas clause-params lib-tys names-of typed worlds-all tys-of not-in
        own-in-types? freshes params-why drivers-of same-names last-param member-car dref
        mentions-dref? el-affine el-in-many affine-in? placed-once many-flags why-said
        labels-written! labels-in-desc! last-syn but-last last-ty fresh-each instanced-each use-why
        loop-under-own? entry-count ty-count only-in
        of-sort instanced instance
        (type inner-clauses scope scopes witness typed-params own owns steps))

;; The parser's check of macro `n`'s templates (`macros-templates.fx`'s), each of its clauses
;; waiting first said elaborated.
(define template-checks (->* (fails symbol) syns-a)
  (lambda (fail n)
    (begin
      (elaborations-said! n)
      ((with templates-module template-checks) fail n))))
(define elaborations-said! (->* (symbol) unit)
  (lambda (n)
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
(define clauses-said (->* ((listof pending acyclic)) strs)
  (lambda (ps)
    (if (null? ps)
        nil
        (cons (string-append "elaborated: `" (symbol->string (extract (car ps) 1)) "`: "
                             (clause-elaborated (car ps)))
              (clauses-said (cdr ps))))))
;; The library made, once: its entries and families' names (`kernel-library`).
(define library-made (ref bool rs) (new #f))
(define library-ready! (->* () unit)
  (lambda () (if (get library-made) #u (begin (kernel-library) (set library-made #t)))))

;;; ------------------------------------------------------------ the library, indexed

;; The library's entries (`kernel-entries`): a kernel form's (0) or definition's (1) members, by
;; the name before their `/i`, in their names' order; a family's (2), by its text, in order.
(define candidates (->* (int string) (listof entry acyclic))
  (lambda (kind h) (by-name (entries-of kind h (get kernel-entries)) nil)))
(define entries-of (->* (int string (listof entry acyclic)) (listof entry acyclic))
  (lambda (kind h es)
    (cond ((null? es) nil)
          ((and (= (extract (car es) 1) kind)
                (string=? h (if (= kind 2) (extract (car es) 2) (head-of (extract (car es) 2)))))
           (cons (car es) (entries-of kind h (cdr es))))
          (else (entries-of kind h (cdr es))))))
(define entry-key (->* (entry) string)
  (lambda (e)
    (if (= (extract e 1) 2)
        (string-append (padded (int->string (extract e 3))) (extract e 2))
        (extract e 2))))
(define padded (->* (string) string)
  (lambda (s) (if (>= (string-length s) 6) s (padded (string-append "0" s)))))
(define by-name (->* ((listof entry acyclic) (listof entry acyclic)) (listof entry acyclic))
  (lambda (es out) (if (null? es) out (by-name (cdr es) (entry-into (car es) out)))))
(define entry-into (->* (entry (listof entry acyclic)) (listof entry acyclic))
  (lambda (e out)
    (cond ((null? out) (list e))
          ((string<? (entry-key e) (entry-key (car out))) (cons e out))
          (else (cons (car out) (entry-into e (cdr out)))))))
;; Entry `e`'s constructor's name in the library.
(define ctor (->* (entry) string)
  (lambda (e)
    (cond ((= (extract e 1) 0) (string-append "k-" (extract e 2)))
          ((= (extract e 1) 1) (string-append "kd-" (extract e 2)))
          ((= (extract e 1) 3) (string-append "u-" (extract e 2)))
          ((= (extract e 1) 4) (string-append "m-mac" (int->string (extract e 3)) "-use"))
          (else (string-append (fam-name (extract e 2)) "-" (int->string (extract e 3)))))))

;;; ------------------------------------------------------------ elaborating

(define el-macro? (->* (string) bool)
  (lambda (h) (or (string=? h (symbol->string (get el-name))) (macro? (string->symbol h)))))

;; Template part `s`, where a `want` is wanted.
(define elab (->* (syn ty) term)
  (lambda (s want)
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
            ((not (null? p)) (param (car name) (car p) want))
            ((and (not (null? name)) (str-in? (car name) (get el-outside)))
             (outside-ref (car name) want))
            ((and (not (null? name)) (group-var? (car name) (get el-groups)))
             (no! (string-append "`" (car name) "`, a part of a list by ellipsis, placed under "
                                 "fewer ellipses than the pattern has it: not yet")))
            ((and (not (null? name)) (sort-ty? want "binder"))
             (own-bound (car name) (extract want 3)))
            ((and (not (null? name)) (= (extract want 1) 0) (mac-word? (extract want 2)))
             (own-mac-bound (car name) want))
            ((and (not (null? name)) (= (extract want 1) 0) (mref-word? (extract want 2)))
             (own-mac-ref (car name) want))
            ((and (not (null? name)) (str-in? (car name) (get el-own-names)) (sort-ty? want "code"))
             (own-ref (car name) (car (extract want 3))))
            (else (elab-as s want))))))
;; Own binder `n` bound, where a binder from `ws`' first world to its second is wanted: a world of
;; its own after it.
(define own-bound (->* (string strs) term)
  (lambda (n ws)
    (cond
      ;; One in each repetition, each its own world.
      ((> (get el-depth) 0)
       (no! (string-append "a template's own binder, `" n "`, under an ellipsis: not yet")))
      ((get el-finding)
       (begin (if (str-in? n (get el-own-names))
                  #u
                  (set el-own-names (append (get el-own-names) (list n))))
              (t-var n)))
      ((reserved? n) (no! (string-append "a template's own binder, `" n "`, is a form's name")))
      (else
        (let* ((from (fresh!)) (own (string-append "f" (int->string (own-count (get el-own)))))
               ;; Bound again, shadowing: a parameter of its own.
               (var (if (own-named? n (get el-own)) (string-append n "/" own) n)))
          (begin
            (unify! from (car ws))
            (unify! own (car (cdr ws)))
            (set el-own (append (get el-own) (list (tuple n var from own ""))))
            (t-app "m-own-binder" (list from own) (list (t-var var)))))))))
;; Own binder `n` referred to, code of `w` wanted: the innermost of its name where `w` is. Through
;; own binders alone, weakened (`m-weaken`); past a use's binder, by its scope (`m-own-ref`).
(define own-ref (->* (string string) term)
  (lambda (n w)
    (let* ((f (scope-of n w)) (o (extract f 2)))
      (cond
        ((= (extract f 1) 2)
         (no! (string-append "a template's own binder, `" n "`, bound twice, referred to where "
                             "its scope is not known: not yet")))
        ((= (extract f 1) 0)
         (no! (string-append "a template's own binder, `" n "`, referred to where it is not "
                             "bound: not yet")))
        ((and (extract f 3) (past-use? (extract f 4)))
         (t-app "m-own-ref" (list (extract o 3) (extract o 4) w)
                (list (t-var (extract o 2)) (evidence o #t (extract f 4)))))
        (else
          (let ((ws (list (extract o 3) (extract o 4))))
            (weakened (t-app "m-ref" ws
                             (list (t-app "m-own-binder" ws (list (t-var (extract o 2))))))
                      (extract o 4) w)))))))
(define elab-as (->* (syn ty) term)
  (lambda (s want)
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
        ((and (sort-ty? want "desc") (not (syn-symbol? s)) (or (has-dots? s) (mentions-param? s)))
         (desc-parts s (car ws)))
        ;; Written as it is, an ellipsis in it is the transcriber's.
        ((and (= k 2) (has-dots? s)) (no! "an ellipsis in a part written as it is: not yet"))
        ((sort-ty? want "desc")
         (begin (labels-in-desc! s)
                (t-app "m-free-desc" (list (car ws)) (list (t-quote (show-syn s))))))
        ((sort-ty? want "dbinder") (no! "a template's own description binder: not yet"))
        ((sort-ty? want "pbinder") (no! "a template's own place binder: not yet"))
        ((sort-ty? want "binder") (no! "a template's own binder not a name: not yet"))
        ((= k 0) (no! (string-append "a part of sort `" h "` written: not yet")))
        ((= k 1) (family-member s h ws))
        ((= k 2) (t-quote (show-syn s)))
        (else (no! (string-append "a part of type `" h "`: not yet")))))))
;; A label part, where a description is wanted: where a `sumof`'s or `productof`'s item has it,
;; written as it is.
(define label-desc (->* (string ty) term)
  (lambda (n want)
    (if (and (not (null? (get el-label))) (string=? n (car (get el-label))))
        (begin (set el-label nil)
               (t-app "m-free-desc" (list (car (extract want 3))) (list (t-var n))))
        (no! (string-append "`" n "`, a part not a description, where a description is wanted: "
                            "not yet")))))
;; A description `s` the template writes, of world `w`, with parts or an ellipsis (step 2e): a
;; member of the library's family of lists of descriptions, made one (`elaborate.rs`'s
;; `desc_parts`). A form that binds, or names values, around a part is not yet.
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
        ((and (not (null? h)) (str-in? (car h) desc-binds))
         (no! (string-append "`" (car h) "`, a description that binds or names values, around a "
                             "part: not yet")))
        ((str-in? ":" (item-names items))
         (no! "a procedure type's parameter named, `(x : T)`, around a part: not yet"))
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
;; Description `t` of world `have`, where one of `want` is wanted: moved (`m-desc-moved`) if the
;; worlds proposed are not one, as Herman places a description part whatever its scope. A
;; description proposes no world.
(define desc-moved (->* (term string string) term)
  (lambda (t have want) (t-moved have want t)))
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
                 (made (rules-of (nth items (- k 1)) a))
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
    (let ((t (own-bound n (extract want 3))) (h (extract want 2)))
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
;; Pattern variable `n`, of type `t`, where a `want` is wanted.
(define param (->* (string ty ty) term)
  (lambda (n t want)
    (let ((ws (extract t 3)) (vs (extract want 3)))
      (cond
        ;; A use's binder referred to: code of the world after it.
        ((and (sort-ty? t "binder") (sort-ty? want "code"))
         (begin
           ;; Past another use's binder (a `define-rec` group's member in the scope of those
           ;; after it): no weakening crosses one (decision A), not yet.
           (if (and (not (reaches? (car (cdr ws)) (car vs))) (within-rib? n (car (cdr ws)) (car vs))
                    (string=? (get el-not-yet) ""))
               (set el-not-yet (string-append "`" n "`, a use's binder, referred to past another "
                                              "use's binder: not yet"))
               #u)
           (weakened (t-app "m-ref" ws (list (t-var n))) (car (cdr ws)) (car vs))))
        ;; A use's place binder referred to as a value (`letrena`'s): code of the world after it.
        ((and (sort-ty? t "pbinder") (sort-ty? want "code"))
         (weakened (t-app "m-pref" ws (list (t-var n))) (car (cdr ws)) (car vs)))
        ;; A use's description or place binder referred to in a description: one of the world
        ;; just after it, and not moved, so that one outside its scope, or past another binder
        ;; (Herman's K), is refused.
        ((and (or (sort-ty? t "dbinder") (sort-ty? t "pbinder")) (sort-ty? want "desc"))
         (dref n t want))
        ;; An expression part, under the template's own binders.
        ((and (sort-ty? t "code") (sort-ty? want "code")) (weakened (t-var n) (car ws) (car vs)))
        ;; An identifier part, an expression (Herman's `id`).
        ((and (sort-ty? t "ident") (sort-ty? want "code"))
         (weakened (t-app "m-ident-code" ws (list (t-var n))) (car ws) (car vs)))
        ;; An expression part where a `lambda` is wanted.
        ((and (sort-ty? t "code") (sort-ty? want "lambda-code"))
         (let ((c (weakened (t-var n) (car ws) (car vs))))
           (t-app "m-as-lambda" vs (list c))))
        ;; A description part, placed whatever its scope.
        ((and (sort-ty? t "desc") (sort-ty? want "desc")) (desc-moved (t-var n) (car ws) (car vs)))
        ;; A family's value where one that includes it is wanted: coerced.
        ((and (= (extract t 1) 1) (= (extract want 1) 1)
              (not (string=? (extract t 2) (extract want 2)))
              (sub-pair? (extract t 2) (extract want 2) (get lib-subs)))
         (t-app (string-append (fam-name (extract t 2)) "-as-" (fam-name (extract want 2))) vs
                (list (param n t (tuple 1 (extract t 2) vs)))))
        ;; A use's binder placed past the template's own binders: what is in its scope is the
        ;; use's, which no code of an own world reaches (step 2g).
        ((and (= (extract t 1) 0) (= (extract want 1) 0) (string=? (extract t 2) (extract want 2))
              (or (string=? (extract t 2) "binder") (mac-word? (extract t 2)))
              (not (string=? (world-found (car ws)) (world-found (car vs))))
              (not (null? (own-at-world (world-found (car vs))))))
         (lifted n (extract t 2) ws vs))
        ((or (and (= (extract t 1) 0) (= (extract want 1) 0))
             (and (= (extract t 1) 1) (= (extract want 1) 1)))
         (begin
           ;; Only code is weakened yet: another part under the template's own binders is not
           ;; elaborated.
           (if (and (not (null? ws)) (not (null? vs))
                    (not (string=? (world-found (car ws)) (world-found (car vs))))
                    (not (var? (world-found (car vs))))
                    (not (null? (own-at-world (world-found (car vs)))))
                    (string=? (get el-not-yet) ""))
               (set el-not-yet (string-append "`" n "`, a part not code, under the template's own "
                                              "binder: not yet"))
               #u)
           (unify-all! ws vs) (t-var n)))
        (else (t-var n))))))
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
    (let ((all (candidates 3 h)))
      (if (null? all)
          (no! (string-append "a use of a macro, `" h "`: " (use-why h (get uses-not))))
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
;; Whether `s` is `(t ... . rest)`.
(define dotted-tail? (->* (syn) bool)
  (lambda (s)
    (let ((p (split s)))
      (and (not (null? p))
           (let ((q (split (car (cdr p)))))
             (and (not (null? q)) (syn-symbol? (car q))
                  (string=? (symbol->string (syn-symbol (car q))) "...")))))))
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
               ;; Only code is weakened yet, as a parameter's (`param`).
               (if (and (not (null? gws)) (not (null? ws))
                        (not (string=? (world-found (car gws)) (world-found (car ws))))
                        (not (var? (world-found (car ws))))
                        (not (null? (own-at-world (world-found (car ws))))))
                   (no! (string-append "`" (extract g 1) "`, a list by ellipsis passed "
                                       "whole, under the template's own binder: not yet"))
                   (begin (unify-all! gws ws) (t-var (extract g 1)))))
              (else (looped cs s t d rest f ws gk g)))))))))
(define looped (->* ((listof entry acyclic) syn syn syn syn string strs int scope) term)
  (lambda (cs s t d rest f ws gk g)
    (let* ((n (get el-loops)) (u (set el-loops (+ n 1)))
           (gt (extract g 2)) (gf (extract gt 2)) (gws (extract gt 3))
           (chain (= (length gws) 3))
           (at (string-append "i" (int->string n))) (next (string-append "j" (int->string n)))
           (scrut-ws (if chain (list (car gws) at (car (cdr (cdr gws)))) gws))
           (tws (fresh-each ws)) (built (tuple 1 f tws))
           (gms (candidates 2 gf)) (ends (members-ending gms gf #t))
           (ones (members-ending gms gf #f)))
      (cond
        ((null? gms) (no! (string-append "a family the kernel has not, `" gf "`: not yet")))
        ((not (and (not (null? ends)) (null? (cdr ends)) (not (null? ones)) (null? (cdr ones))))
         (no! (string-append "a list by ellipsis of a family of " (int->string (entry-count gms 0))
                             " members: not yet")))
        ((not (null? (extract (car ends) 5)))
         (no! "a list by ellipsis whose end has parts: not yet"))
        (else
          (let* ((saved-ps (get el-params)) (saved-gs (get el-groups))
                 (u (set el-groups (scopes-but saved-gs gk)))
                 (arm (arm-types (car ones) scrut-ws next))
                 (params (extract arm 3)) (car-sig (member-car (extract (car ones) 4))))
            (cond
              ((null? params)
               (no! "a list by ellipsis whose member has two worlds of its own: not yet"))
              ((null? car-sig) (no! "a list by ellipsis whose member is not a pair: not yet"))
              (else
                (let ((fit (fits (car car-sig) (extract g 3))))
                  (if (not (and (extract fit 1)
                                (= (+ (len (extract fit 2)) 1) (ty-count params 0))))
                      (no! (string-append "`" (show-syn (extract g 3)) "`, a list by ellipsis's "
                                          "elements, the family's member does not fit: not yet"))
                      (let* ((ps0 (same-names n (extract arm 2) 0))
                             (ps (arm-bound (extract fit 2) params g n ps0)))
                        (if (not (el-ok?))
                            (t-var "")
                            (one-arm cs s d rest f ws gws g n chain at next tws built gms
                                     (car ends) (car ones) (extract arm 1)
                                     (append ps (list (string-append "%r" (int->string n))))
                                     saved-ps saved-gs)))))))))))))
;; The members of `es` whose last part is not (`end`), or is, of family `gf`.
(define members-ending (->* ((listof entry acyclic) string bool) (listof entry acyclic))
  (lambda (es gf end)
    (cond ((null? es) nil)
          ((eq? end (not (recursive? (car es) gf)))
           (cons (car es) (members-ending (cdr es) gf end)))
          (else (members-ending (cdr es) gf end)))))
(define recursive? (->* (entry string) bool)
  (lambda (e gf)
    (let ((ps (extract e 5)))
      (and (not (null? ps))
           (let ((t (ty-of (extract (last-param ps) 2) (extract e 8))))
             (and (= (extract t 1) 1) (string=? (extract t 2) gf)))))))
;; The element's parts `parts`, of types `ts`, bound onto arm parameters `ps`: each pattern
;; variable the part it is; a list by ellipsis a group of its own.
(define arm-bound (->* (syns-a (listof ty acyclic) scope int strs) strs)
  (lambda (parts ts g n ps)
    (cond
      ((or (null? parts) (not (el-ok?))) ps)
      ((syn-symbol? (car parts))
       (let ((v (symbol->string (syn-symbol (car parts)))))
         (begin (set el-params (cons (tuple v (car ts)) (get el-params)))
                (arm-bound (cdr parts) (cdr ts) g n (append ps (list v))))))
      ((and (= (extract (car ts) 1) 1) (dotted-tail? (car parts))
            (syn-nil? (car (cdr (split (car (cdr (split (car parts)))))))))
       (let* ((x (car (split (car parts))))
              (name (string-append "%e" (int->string n) "_" (int->string (length ps)))))
         (begin
           (set el-groups (append (get el-groups)
                                  (list (tuple name (car ts) x (only-in (names-in x nil)
                                                                         (extract g 4))))))
           (arm-bound (cdr parts) (cdr ts) g n (append ps (list name))))))
      (else (begin (no! (string-append "`" (show-syn (car parts)) "`, a part of a list by "
                                       "ellipsis's elements: not yet"))
                   ps)))))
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
;; Each of `hs` one with `tws`' world, or, where that is `at` along a chain, with `to`.
(define rest-unified! (->* (strs strs bool string string) unit)
  (lambda (hs tws chain at to)
    (if (or (null? hs) (null? tws))
        #u
        (begin
          (if (and chain (string=? (world-found (car tws)) at)) (unify! (car hs) to)
              (unify! (car hs) (car tws)))
          (rest-unified! (cdr hs) (cdr tws) chain at to)))))
(define found-each (->* (strs) strs)
  (lambda (ws) (if (null? ws) nil (cons (world-found (car ws)) (found-each (cdr ws))))))
(define ends-at (->* (strs string string) strs)
  (lambda (tws at end)
    (if (null? tws)
        nil
        (cons (if (string=? (world-found (car tws)) at) end (car tws))
              (ends-at (cdr tws) at end)))))
;; Member `e`'s arm (`elaborate.rs`'s `arm_types`), the value's worlds `ws`: its own world, named
;; `own` ("" if none); the worlds it is told are one; its parts' types (none if it has two worlds
;; of its own).
(define-type pairs (listof (tupleof string string) acyclic))
(define arm-types (->* (entry strs string) (tupleof string pairs (listof ty acyclic)))
  (lambda (e ws own)
    (let* ((r (cdr (words-of (inner (extract e 6))))) (sg (sigma-of r ws nil nil))
           (extra (not-in (extract e 7) (firsts (extract sg 1))))
           (sigma (if (null? extra) (extract sg 1)
                      (append (extract sg 1) (list (tuple (car extra) own))))))
      (if (and (not (null? extra)) (not (null? (cdr extra))))
          (tuple "" nil nil)
          (tuple (if (null? extra) "" own) (extract sg 2)
                 (instanced-each (extract e 5) (firsts sigma) (seconds sigma) (extract e 8)))))))
(define sigma-of (->* (strs strs (listof (tupleof string string) acyclic)
                       (listof (tupleof string string) acyclic))
                      (tupleof (listof (tupleof string string) acyclic)
                               (listof (tupleof string string) acyclic)))
  (lambda (r ws sigma same)
    (if (or (null? r) (null? ws))
        (tuple sigma same)
        (let ((to (bound-to (car r) sigma)))
          (if (null? to)
              (sigma-of (cdr r) (cdr ws) (append sigma (list (tuple (car r) (car ws)))) same)
              (sigma-of (cdr r) (cdr ws) sigma (append same (list (tuple (car ws) (car to))))))))))
(define firsts (->* ((listof (tupleof string string) acyclic)) strs)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 1) (firsts (cdr ps))))))
(define seconds (->* ((listof (tupleof string string) acyclic)) strs)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 2) (seconds (cdr ps))))))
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
                  (t-app (ctor (car es)) (extract inst 3)
                         (entry-parts (car es) (extract fit 2) params)))))))))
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
;; Whether `s` has the structure of signature `t`: its pairs, `()` and words; and its other parts,
;; in order.
(define fits (->* (sty syn) (tupleof bool syns-a))
  (lambda (t s)
    (tagcase t
      (s-pair (a d)
        (let ((p (if (tagcase s (vec (i d a b x) #t) (else y #f)) nil (split s))))
          (if (null? p)
              (tuple #f nil)
              (let ((x (fits a (car p))))
                (if (not (extract x 1))
                    (tuple #f nil)
                    (let ((y (fits d (car (cdr p)))))
                      (tuple (extract y 1) (append (extract x 2) (extract y 2)))))))))
      (s-import (u b) (fits u s))
      (s-export (u b) (fits u s))
      (s-nil () (tuple (syn-nil? s) nil))
      (s-literal (w) (tuple (and (syn-symbol? s) (symbol=? (syn-symbol s) w)) nil))
      (s-mark (w k) (tuple (and (syn-symbol? s) (symbol=? (syn-symbol s) w)) nil))
      ;; A binder is a name: `(x T)` is no untyped parameter.
      (s-bvar () (tuple (syn-symbol? s) (list s)))
      (s-dvar () (tuple (syn-symbol? s) (list s)))
      ;; A label is no word the kernel's forms read by name.
      (s-label () (tuple (not (literal-word-syn? s)) (list s)))
      (else y (tuple #t (list s))))))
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
    (let* ((r (elaborated-pass p names))
           (more (if (null? names) (get el-own-names) (names-onto (get el-own) names))))
      (if (> (length more) (length names)) (passes p more) r))))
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
        (set el-groups nil) (set el-loops 0) (set el-depth 0) (set el-defined 0) (set el-todo nil)
        (set el-affine (extract p 12)) (set el-in-many 0)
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
                (string-append "(define* " (get el-clause) " (poly (" ws ") (subr "
                               (cond ((> (get el-loops) 0) (get el-eff))
                                     ((null? (get el-own)) "pure")
                                     (else "(maxeff gensym spin)"))
                               " ("
                               (spaced libs) ") " rlib "))\n  (plambda (" ws ") (lambda ("
                               (spaced (append (get el-outside) (names-of params))) ") " body
                               ")))\n"))))))))
;; Why the clause's parameters or families cannot be written yet, the first; "" if they can.
(define first-why (->* (said-params families) string)
  (lambda (ps fs)
    (let ((p (params-why ps fs)))
      (if (string=? p "") (families-why fs) p))))
(define families-why (->* (families) string)
  (lambda (fs)
    (cond ((null? fs) "")
          ((null? (candidates 2 (extract (car fs) 1)))
           (string-append "a family the kernel has not, `" (extract (car fs) 1) "`: not yet"))
          (else (families-why (cdr fs))))))
