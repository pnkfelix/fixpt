;;; The FX-26 parser, in FX-26: top-level forms, and a program of them.
;;; Part of the parser, `parser.fx` first (PLAN.md §11, step 9a).

;;; ------------------------------------------------------------- top level

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
;; The parser's other parts at these regions, and what this file uses of them.
(define parser-exps-module ((proj (load-module "fx26:parser-exps.fx") rs re rm rc rp)))
(define parser-module (with parser-exps-module parser-module))
(define forms-module (with parser-exps-module forms-module))
(import forms-module generative-conversions via-rep-wrapped tops-bindable!)
(define datatypes-module (with parser-exps-module datatypes-module))
(import datatypes-module datatype? expand-datatype group-members)
(define parser-ids-module (with parser-module parser-ids-module))
(import parser-ids-module walk-of number-form walk-state walk-count walk-given walk-wrong
        walk-done! (type seen))
(define readings ((proj (load-module "fx26:readings.fx") rs re rm rc)))
(import readings form-reading (type loads))
(define parser-types ((proj (load-module "fx26:parser-types.fx") rs re rm rc rp)))
(import parser-types (type keys keyed loaded-file loaded-files))
(define reader-types (with parser-module reader-types))
(import reader-types lst atom (type syn))
(import parser-module parse-tag syn-start syn-end pfail syn-symbol? syn-symbol syn-items len nth
        keep mk-list form-head form-of? mk-pure-subr mk-poly import? expand-import e-var e-lambda
        t-define t-define-rec t-define-type t-define-effect drop includes-given include-given-at
        mk-symbol syn-name loaded-error e-module pfail-at (type include-given) t-define-convention
        t-define-syscall t-define-generative t-define-datatypes t-exp p-ok p-err shared-taken
        shared-reset! loaded loaded-next input-key? label-name e-app e-plambda e-proj e-if
        loaded-based in-loaded-as load-base e-letrec e-let e-begin e-prompt e-letregion e-rlambda
        e-the e-convention e-bloblet e-product e-extract e-sum e-tagcase e-with rl-none
        (type syns-a exp top param-list top-list presult names) (effect parses))
(import parser-exps-module parse-exp parse-rec-bindings type-loaded)
;; The expander (`macros.fx`), which each form goes through first. A program's binding structure,
;; walked, and the shapes of the modules its forms open written in (`macros-shapes.fx`).
(define shapes-module ((proj (load-module "fx26:macros-shapes.fx") rs re rm rc rp)))
(import shapes-module top-shaped forms-written-in shapes-at! shapes-after! files-shaped
        shared-shaped! shape-definition? shape-defined! sealed-written aliases-resolved
        modules-given! given-places given-on top-vals top-descs nm-leaf shared-only global-vals
        names-find gives? include-macros probe-given!
        (type name-tree shapes))
(define walk-module (with shapes-module walk-module))
(import walk-module kernel-heads-written app-heads-out)
;; The expander's trailmarks, given the walk's instance, which reads an alias of `else` by them
;; (`TODO.md` §341, 5, B).
(define marks-given! (->* () unit)
  (lambda () (set (with (with walk-module types-module) marks)
                  (get (with (with macros-module types-module) marks)))))
(define scopes-module (with walk-module scopes-module))
(import scopes-module words-in reserved-sym? reserved-only names-among syn-defined-names top-words
        standards-in any-scoped-words?)
(define any-reserved? (->* (names) bool)
  (lambda (ns) (and (not (null? ns)) (or (not (null? (reserved-only (list (car ns)))))
                                         (any-reserved? (cdr ns))))))
;; Of the kernel's words `ns`, those the program defines, globals so far
;; (`Checker::global_type`; `TODO.md` §341, 2).
(define words-defined (->* (names) names)
  (lambda (ns)
    (cond ((null? ns) nil)
          ((global-now? (car ns)) (cons (car ns) (words-defined (cdr ns))))
          (else (words-defined (cdr ns))))))
(define imports-module ((proj (load-module "fx26:macros-imports.fx") rs re rm rc rp)))
(define templates-module (with imports-module templates-module))
(define macros-module (with templates-module macros-module))
(import templates-module template-checks)
(define fresh-module (with macros-module fresh-module))
(import fresh-module form-begin! fresh-scope-begin! fresh-scope-end! captor-tag file-prefix)
(define nodes-module ((proj (load-module "fx26:macros-nodes.fx") rs re rm rc rp)))
(define facts-module ((proj (load-module "fx26:macros-facts.fx") rs re rm rc rp)))
(import nodes-module program-walk heads-on with-kernel-heads? opener? opener-in? opener-sym?
        heads-in symbols-in written-count module-count given-macros)
(define shaper-module (with shapes-module shaper-module))
(import shaper-module files-give-macros?)
(import facts-module open)
(import macros-module checking)
;; Top-level form `s` begun: its key (`form-begin!`); and what the expander keeps within one form as
;; at any form's start, whatever a failure before left (`Macros::form_begin`): the macros an
;; expansion defined, none yet, and its flags of one walk, one template's check, one fact's shape.
(define form-begun! (->* (syn) unit)
  (lambda (s)
    (begin (form-begin! s) (made-syntax-taken!) (set program-walk #f) (set heads-on #f)
           (set open nil) (set checking #f))))
(import imports-module import-file-macros note-load-def! import-in-file file-load-noted raw-files!
        given-macros-defined! include-file-macros module-syntax-defined! module-expanded
        raw-loaded imported-names params-loaded module-macros? modules-probed
        (type file-loads))
(import macros-module expand expand-top define-macro defines-syntax? macros-at! macros-after!
        made-syntax-taken! global-now?
        syntax-names imports-syntax? globals! global-before? macro? later-macro-site def-envs-given
        file-scope-begin! file-scope-end! source-of for-syntax? for-syntax! key-dir macro-relevant
        relevant-after loads by-state state-at uses-unnoted! given-taken!)
;; State `s` given the macros, loads and globals state `from` has, if it has none of its own: a
;; session's step, read in its session's state with the types it is checked against folded in
;; (`with-reps`), sees what the steps before it defined.
(define macros-inherit! (->* (int int) unit)
  (lambda (s from)
    (let ((at (state-at from (get by-state))))
      (if (or (null? at) (= s from) (not (null? (state-at s (get by-state)))))
          #u
          (let ((x (car at)))
            (set by-state (cons (tuple s (extract x 2) (extract x 3) (extract x 4) (extract x 5)
                                       (extract x 6) (extract x 7))
                                (get by-state))))))))
;; `(define name type expression)` or `(define name expression)`; for a
;; `define*` (`star?`), the type's list holds the head too.
(define parse-define (->* (syn bool) top)
  (lambda (s star?)
    (let* ((items (syn-items s "a definition")) (n (len items)) (a (syn-start s)) (b (syn-end s)))
      (case n ((4)
               (let* ((name (syn-symbol (nth items 1)))
                      (heads (if star? (the syns-a (cons (car items) nil)) (the syns-a nil)))
                      (ty (the syns-a (cons (nth items 2) heads))))
                 (t-define name ty (parse-exp (nth items 3)) a b)))
              ;; `define*` is for a type written (TODO §309).
              ((3)
               (if star?
                   (pfail (string-append "`(define* name type lambda)`: `define*` finds what a "
                                         "procedure reads, for a type written; with none written, "
                                         "`define` finds the whole type")
                          s)
                   (let ((name (syn-symbol (nth items 1))))
                     (t-define name (the syns-a nil) (parse-exp (nth items 2)) a b))))
              (else (pfail "`(define name type expression)` or `(define name expression)`" s))))))
(define parse-top (->* (syn) top)
  (lambda (s)
    (let ((head (form-head s)))
      (case head ((define) (parse-define s #f))
                 ;; `(define* name type lambda)`: its type is a list of it and the
                 ;; head, which says the checker finds what the lambda reads.
                 ((define*) (parse-define s #t))
                 ((§datatypes) (t-define-datatypes (group-members s) (syn-start s) (syn-end s)))
                 ((define-rec)
                  (let ((items (syn-items s "a group of definitions")))
                    (if (null? (cdr items))
                        (pfail "`(define-rec (name type lambda) …)`" s)
                        (t-define-rec (parse-rec-bindings (cdr items))
                                      (syn-start s) (syn-end s)))))
                 ((define-type)
                  (let ((items (syn-items s "a type definition")))
                    (if (= (len items) 3)
                        (t-define-type (nth items 1) (nth items 2) (syn-start s) (syn-end s))
                        (pfail "`(define-type name type)`" s))))
                 ((define-effect)
                  (let ((items (syn-items s "an effect definition")))
                    (if (= (len items) 3)
                        (t-define-effect (nth items 1) (nth items 2) (syn-start s) (syn-end s))
                        (pfail "`(define-effect name effect)`" s))))
                 ((define-convention)
                  (let ((items (syn-items s "a convention's declaration")))
                    (if (>= (len items) 2)
                        (t-define-convention (nth items 1) s (syn-start s) (syn-end s))
                        (pfail "`(define-convention name clause …)`" s))))
                 ((define-syscall) (t-define-syscall #t s (syn-start s) (syn-end s)))
                 ((define-optional-syscall) (t-define-syscall #f s (syn-start s) (syn-end s)))
                 (else (t-exp (parse-exp s)))))))

(define append-tops (->* (top-list top-list) top-list)
  (lambda (xs ys) (if (null? xs) ys (cons (car xs) (append-tops (cdr xs) ys)))))

;; `(define-generative head rep …)`: the form, and its two conversions, each the identity, named as
;; the form names them (`generative-conversions`): `(define seal (poly (param …) (subr pure (rep)
;; (name p …))) (lambda (x) x))`, and `unseal` the other way.
(define generative? (->* (syn) bool)
  (lambda (s) (form-of? s 'define-generative)))
;; A parameter as a binder, its variance left out.
(define gen-binder (->* (syn int int) syn)
  (lambda (param a b)
    (let ((p (syn-items param "a parameter")))
      (if (>= (len p) 2)
          (mk-list (list (car p) (nth p 1)) a b)
          (pfail "a parameter is `(name kind)`, `(name kind +)` or `(name kind -)`" param)))))
;; The parameters as binders, and their names.
(define gen-binders (->* (syns-a int int) syns-a)
  (lambda (ps a b)
    (if (null? ps)
        nil
        (let ((binder (gen-binder (car ps) a b)))
          (cons binder (gen-binders (cdr ps) a b))))))
(define gen-names (->* (syns-a) syns-a)
  (lambda (bs)
    (if (null? bs)
        nil
        (cons (car (syn-items (car bs) "a parameter")) (gen-names (cdr bs))))))
;; A conversion, named `n`, of type `ty`: the identity.
(define gen-conversion (->* (symbol syn exp int int) top)
  (lambda (n ty identity a b)
    (t-define n (the syns-a (cons ty nil)) identity a b)))
(define parse-generative (->* (syn) top-list)
  (lambda (s)
    (let* ((items (syn-items s "a generative type")) (a (syn-start s)) (b (syn-end s))
           (usage (string-append "`(define-generative name type)` or "
                                 "`(define-generative (name (param kind) …) type)`")))
      (if (< (len items) 3)
          (pfail usage s)
          (let* ((head (nth items 1))
                 (rep (nth items 2))
                 (family? (tagcase head (lst (hs d ha hb xpn) (not (null? hs))) (else x #f)))
                 (hs (if family? (syn-items head "a generative type's name") (the syns-a nil)))
                 (name (if family? (car hs) head))
                 (n (if (syn-symbol? name) (syn-symbol name) (pfail usage s)))
                 (convs (generative-conversions pfail-at (drop items 3) n s))
                 (binders (if family? (gen-binders (cdr hs) a b) (the syns-a nil)))
                 (used (if family? (mk-list (cons name (gen-names binders)) a b) name))
                 (conv (lambda ((from syn) (to syn))
                         (let ((t (mk-pure-subr (the syns-a (cons from nil)) to a b)))
                           (if family? (mk-poly binders t a b) t))))
                 (x (product (1 'x) (2 (the syns-a nil))))
                 (identity (e-lambda (the param-list (cons x nil)) (e-var 'x a b 0 0) a b 0 0))
                 (up (gen-conversion (car convs) (conv rep used) identity a b))
                 (down (gen-conversion (car (cdr convs)) (conv used rep) identity a b)))
            (list (t-define-generative head (via-rep-wrapped (drop items 3) rep) convs a b)
                  up down))))))

;; Each of `xs`, parsed as a top-level form.
(define parse-each-top (->* (syns-a) top-list)
  (lambda (xs) (if (null? xs) nil (cons (parse-top (car xs)) (parse-each-top (cdr xs))))))
;; What top-level form `x` makes: a generative type's or a datatype's several forms, or one.
(define parse-made (->* (syn) top-list)
  (lambda (x)
    (tops-bindable! pfail-at x
     (cond ((generative? x) (parse-generative x))
           ;; Its type alone, declared ahead by a session (`run_forms_expanded`).
           ((form-of? x '§define-generative) (list (car (parse-generative x))))
           ((datatype? x) (parse-each-top (written-each (expand-datatype pfail-at x #f))))
           ((import? x) (parse-each-top (written-each (expand-import x))))
           ((form-of? x 'include) (cons (included-mark x) (include-made x)))
           (else (the top-list (cons (parse-top x) nil)))))))
;; Where a top-level `include` is, `x`: the end of what is declared ahead,
;; a type or effect defined after it read in order (`k-included?`), as the
;; Rust checker makes the `include` there (`declare_each`).
(define included-mark (->* (syn) top)
  (lambda (x)
    (let ((a (syn-start x)) (b (syn-end x)))
      (t-define-effect (atom '§included a b 0) (mk-symbol "pure" a b) a b))))
;; What a top-level `include`, `x`, makes: the forms of the `import` the driver says it is
;; (`include-import`); or, refused, a form refused where it is checked, so that what is before it is
;; checked first, as the Rust checker checks it.
(define include-made (->* (syn) top-list)
  (lambda (x)
    (let* ((given (include-given-at (get includes-given) (syn-start x)))
           (why (if (null? given)
                    (string-append "a top-level `include` is made an `import` by what runs "
                                   "the program, which knows the module's names; none was here")
                    (extract (car given) 5)))
           (at (if (null? given) (syn-start x) (extract (car given) 6)))
           (end (if (null? given) (syn-end x) (extract (car given) 7))))
      (if (string=? why "")
          (parse-each-top (written-each (expand-import (include-import x (car given)))))
          (the top-list (list (t-exp (e-module (loaded-error why) at end 0 0))))))))
;; A top-level `(include m)`, `x`: the `(import m x … (type t …) (effect e
;; …))` of what `m` gives, `g`, at `x`'s span (`Checker::include_forms`);
;; of `(include m (only n …))` or `(except n …)`, what `g` says it takes.
(define include-import (->* (syn include-given) syn)
  (lambda (x g)
    (let* ((items (syn-items x "a top-level `include`")) (a (syn-start x)) (b (syn-end x)))
      (cond ((not (or (= (len items) 2) (= (len items) 3)))
             (pfail "a top-level `include` names a module" x))
            (else
             (begin
               (mk-list (cons (mk-symbol "import" a b)
                              (cons (mk-symbol (syn-name (nth items 1)) a b)
                                    (append (names-at (extract g 2) a b)
                                            (append (group-at "type" (extract g 3) a b)
                                                    (group-at "effect" (extract g 4) a b)))))
                        a b)))))))
;; Names `ns` as symbols at `a`..`b`.
(define names-at (->* (names int int) syns-a)
  (lambda (ns a b)
    (if (null? ns) nil (cons (mk-symbol (§symbol->string (car ns)) a b) (names-at (cdr ns) a b)))))
;; `(word n …)` at `a`..`b`, in a list of one; none if `ns` is.
(define group-at (->* (string names int int) syns-a)
  (lambda (word ns a b)
    (if (null? ns)
        nil
        (the syns-a (cons (mk-list (cons (mk-symbol word a b) (names-at ns a b)) a b) nil)))))

;; Forms `xs`, each read in the state the one before left (`t`), under the switches `settings`: to
;; trees, each expression numbered (`parser-ids.fx`) of the form's reading (`form-reading`). Each
;; form is expanded first (`macros.fx`): a `define-syntax` defines a macro and makes nothing, and is
;; in the state after it, as every form is; any other is its expansion. The reading is of the form
;; as written, the macros it was expanded with in the state it was read in.
(define parse-tops (->* (seen string syns-a) top-list)
  (lambda (t settings xs) (parse-tops-in t settings xs (macro-relevant xs (get loads)) 0)))
;; `parse-tops` of forms `xs`, the `i`th of the program on, `rel` the program's forms where a later
;; one may make a name a macro (`macro-relevant`), which each form's definitions are held to.
(define parse-tops-in
  (->* (seen string syns-a (listof (tupleof int syn) acyclic) int) top-list)
  (lambda (t settings xs rel i)
    (if (null? xs)
        nil
        ;; Before each form, the hidden globals of the files it loads first
        ;; (`parse-loaded`), those its types name first (`type-loaded`).
        (let* ((written (car xs))
               (made (top-made written))
               (guarded (guard-defs made (relevant-after i rel)))
               (before (shared-noted (shared-taken)))
               (r (form-reading (walk-state t) settings written (loads-of before)))
               (form (number-form t r (append-tops before guarded)))
               (rest (begin (macros-after! r) (shapes-after! r)
                            (parse-tops-in t settings (cdr xs) rel (+ i 1)))))
          (append-tops form rest)))))
;; What top-level form `written` makes, parsed. A `define-syntax`: the checks of its templates,
;; once, there. A `hide`: its forms', as if written there, a program exporting nothing to hide them
;; from; one form still, of one reading.
(define top-made (->* (syn) top-list)
  (lambda (written)
    (begin
     (form-begun! written)
     ;; The kernel's words it writes that the program defines, bound for
     ;; every walk of it (`top-words`, `TODO.md` §341, 2).
     (set top-words (words-defined (words-in written)))
     (cond ((shape-definition? written)
            (begin (global-macro written) (shape-defined! written) nil))
           ((defines-syntax? written)
            (begin (global-macro written)
                   (macro-checks (define-macro pfail-at written nil))))
           ;; Phase 1's forms, in force for the transformers defined after:
           ;; nothing of the program's.
           ((for-syntax? written) (begin (for-syntax! pfail-at written "") nil))
           ;; A file's macros, and the `include` of the rest.
           ;; Each macro it defines held to the globals, as an expansion's
           ;; is: one a file's use makes is not seen ahead (`bad-name`).
           ((imports-syntax? written)
            (let* ((inc (import-file-macros pfail-at written (get loaded)))
                   (taken (globals-taken-now (imported-names) written)))
              (if (null? inc) (the top-list nil) (parse-made (car inc)))))
           ((form-of? written 'hide) (tops-made (cdr (syn-items written ""))))
           ;; An `include` of a load of a file that gives macros: they too,
           ;; as `import-with-syntax` brings them (`TODO.md` §341, 5, C); the
           ;; `include` itself as any is, as the Rust driver keeps it.
           ((and (form-of? written 'include)
                 (let ((inc (include-file-macros pfail-at written (get loaded)
                                                 (include-macros written))))
                   (begin (set included-macros inc) (not (null? inc)))))
            (let ((taken (globals-taken-now (imported-names) written))) (parse-made written)))
           ;; A macro its expansion defined: held to the globals, as a written
           ;; one is, its templates checked after its definitions.
           ;; A top-level module's macros defined, its items expanded with them.
           (else (let* ((p (given-taken! (probe-given! (modules-probed written)) #f))
                        (ms (module-syntax-defined! pfail-at written))
                        (w (if (null? ms) written (extract (car ms) 1)))
                        (xs (begin (given-for! w) (module-expanded pfail-at w ms)))
                        (ms (made-syntax-taken!))
                        (taken (globals-taken-now ms written)) (tops (expanded-tops xs)))
                   (append-tops tops (macro-checks ms))))))))
(define included-macros (ref syns-a rs) (new nil))
(define tops-made (->* (syns-a) top-list)
  (lambda (xs)
    (if (null? xs) nil (let ((made (top-made (car xs)))) (append-tops made (tops-made (cdr xs)))))))
;; Each form a top-level form is expanded to (a use of a macro that makes
;; definitions, several), parsed, each as it is noted.
(define expanded-tops (->* (syns-a) top-list)
  (lambda (xs)
    (if (null? xs)
        nil
        (let* ((x (car xs))
               (made (begin (note-load-def! x)
                            (unalias-tops (parse-made (type-loaded (written-top x)))))))
          (append-tops made (expanded-tops (cdr xs)))))))
;; Top-level form `x`, after expansion, with what each module it opens was relied on for written in
;; (`macros-shapes.fx`), the files it loads shaped first, and their forms so written given the
;; parser (`forms-written-in`). Not a top-level `include`, an `import` or a datatype's definition,
;; whose forms are shaped as each is made (`include-made`, `written-each`), as the Rust checker
;; shapes them.
(define written-top (->* (syn) syn)
  (lambda (x)
    (if (or (form-of? x 'include) (import? x) (datatype? x))
        x
        ;; Each list a kernel's word heads that a binder around it binds, an
        ;; application (`TODO.md` §341, 1), as the Rust checker's `top_syn`
        ;; makes it, after aliases and before shapes.
        ;; A list a module opened around it gives the head of, one too
        ;; (`given-for!`), and no form's refusal there.
        (let* ((y (aliases-resolved pfail-at (sealed-written pfail-at x) (def-envs-given)
                                    captor-tag))
               (k (begin (given-for! y) (marks-given!) (kernel-heads-written pfail-at y)))
               (shaped (begin (uses-unnoted! (get app-heads-out)) (top-shaped k))))
          (begin (files-written!) (set given-on #f) (given-taken! nil #f) shaped)))))
;; What the modules form `x` opens give read where a list's head is (`modules-given!`, `TODO.md`
;; §341, 5), if a macro's name or a kernel's word heads one in what one opens; else not.
(define given-for! (->* (syn) unit)
  (lambda (x)
    (if (and (or (with-kernel-heads? x #f) (opens-macro? x #f) (files-give-macros?)
                 (module-macros?))
             (given-needed? x x))
        ;; And the macros they give defined, a file's (`TODO.md` §341, 5, C).
        (begin (modules-given! x)
               (given-macros-defined! pfail-at x (given-macros (get given-places)) (get loaded))
               (given-taken! (get given-places) #t))
        (begin (set given-on #f) (given-taken! nil #f)))))
;; Whether what a module form `x` opens gives may bind a kernel's word or a macro's name heading a
;; list in what it opens, at `s` in `x`: no, only where each such module is a name, written in `x`
;; only where a module is, so of no binder in `x`, whose shape is known and gives none of them (a
;; walk, `modules-given!`, saved).
(define given-needed? (->* (syn syn) bool)
  (lambda (x s)
    (tagcase s
      (lst (items d a b y) (needed-items? x items))
      (dotted (items t d a b y) (or (needed-items? x items) (given-needed? x t)))
      (else y #f))))
(define needed-items? (->* (syn syns-a) bool)
  (lambda (x items)
    (and (not (null? items))
         (let ((h (car items)))
           (or (and (opener-sym? h) (module-macros?))
               (and (opener-sym? h) (> (len items) 2)
                    (or (files-give-macros?)
                        (let ((hs (names-read (cdr (cdr items)))))
                          (and (not (null? hs)) (module-may-give? x (nth items 1) hs)))))
               (needed-each? x items))))))
(define needed-each? (->* (syn syns-a) bool)
  (lambda (x xs) (and (not (null? xs)) (or (given-needed? x (car xs)) (needed-each? x (cdr xs))))))
(define module-may-give? (->* (syn syn names) bool)
  (lambda (x m hs)
    (or (not (syn-symbol? m))
        (not (= (written-count (syn-symbol m) x) (module-count (syn-symbol m) x)))
        (let* ((top (names-find (syn-symbol m) (get top-vals)))
               (sh (if (null? top)
                       (let ((g (names-find (syn-symbol m) (get global-vals))))
                         (if (null? g) nil (extract (car g) 2)))
                       (extract (car top) 2))))
          (or (null? sh) (gives-any? sh hs))))))
(define gives-any? (->* (shapes names) bool)
  (lambda (sh hs) (and (not (null? hs)) (or (gives? sh (car hs) #f) (gives-any? sh (cdr hs))))))
;; The names a body `xs` may read by name: the kernel's words and macros'
;; names heading its lists; and, if a macro's use is in it, every name
;; written in it, any of which the use may read as a trailmark.
(define names-read (->* (syns-a) names)
  (lambda (xs)
    (let ((hs (kernel-or-macro (heads-in xs nil))))
      (if (any-macro? hs) (symbols-in xs nil) hs))))
(define any-macro? (->* (names) bool)
  (lambda (ns) (and (not (null? ns)) (or (macro? (car ns)) (any-macro? (cdr ns))))))
;; Of `ns`, the kernel's words and macros' names.
(define kernel-or-macro (->* (names) names)
  (lambda (ns)
    (cond ((null? ns) nil)
          ((or (reserved-sym? (car ns)) (macro? (car ns)))
           (cons (car ns) (kernel-or-macro (cdr ns))))
          (else (kernel-or-macro (cdr ns))))))
;; Whether a macro's name heads a list in what a `with`, an `extend` or an `include` in `s` opens
;; (`inside`: in one), outside a quoted datum (`macros.rs`'s `opens_macro_heads`).
(define opens-macro? (->* (syn bool) bool)
  (lambda (s inside)
    (tagcase s
      (lst (items d a b x) (opens-macro-in? items inside))
      (dotted (items t d a b x) (or (opens-macro-in? items inside) (opens-macro? t inside)))
      (else y #f))))
(define opens-macro-in? (->* (syns-a bool) bool)
  (lambda (items inside)
    (and (not (null? items))
     (let ((h (car items)))
      (and (not (and (syn-symbol? h) (string=? (syn-name h) "quote")))
           (or (and inside (syn-symbol? h) (macro? (syn-symbol h)))
               (opens-each? items inside
                            (and (syn-symbol? h)
                                 (or (string=? (syn-name h) "with") (string=? (syn-name h) "extend")
                                     (string=? (syn-name h) "include")))
                            0)))))))
(define opens-each? (->* (syns-a bool bool int) bool)
  (lambda (xs inside opens k)
    (and (not (null? xs))
         (or (opens-macro? (car xs) (or inside (and opens (>= k 2))))
             (opens-each? (cdr xs) inside opens (+ k 1))))))
;; The hidden globals of the files loaded, `ts`, each noted with its file's
;; shape (`shared-shaped!`), for the forms after: its definition is made,
;; not read, so is not shaped as forms are.
(define shared-noted (->* (top-list) top-list)
  (lambda (ts)
    (begin (shared-each ts) ts)))
(define shared-each (->* (top-list) unit)
  (lambda (ts)
    (if (null? ts)
        #u
        (begin (tagcase (car ts) (t-define (n t x a b) (shared-shaped! n)) (else y #u))
               (shared-each (cdr ts))))))
;; Each of `xs`, `written-top`.
(define written-each (->* (syns-a) syns-a)
  (lambda (xs) (if (null? xs) nil (cons (written-top (car xs)) (written-each (cdr xs))))))
;; The loads' files, their forms as their shapes wrote them, once more are shaped.
(define files-shaped-count (ref int rs) (new 0))
(define files-written! (->* () unit)
  (lambda ()
    (let ((n (files-shaped)))
      (if (= n (get files-shaped-count))
          #u
          (begin (set files-shaped-count n)
                 (set loaded (forms-written-in (get loaded)))
                 (set loaded-next (forms-written-in (get loaded-next))))))))
;; Each of macros `ns`' templates' checks, expanded and parsed.
(define macro-checks (->* (names) top-list)
  (lambda (ns)
    (if (null? ns)
        nil
        (append-tops (parse-checks (template-checks pfail-at (car ns))) (macro-checks (cdr ns))))))
;; Each of a macro's templates' checks, expanded and parsed.
(define parse-checks (->* (syns-a) top-list)
  (lambda (cs)
    (if (null? cs)
        nil
        (append-tops (parse-made (aliases-resolved pfail-at (expand pfail-at (car cs))
                                                   (def-envs-given) captor-tag))
                     (parse-checks (cdr cs))))))
;; A `define-syntax` (or `define-syntax-rec`) of a name a form before this parse defined as a
;; global: refused, where it is (`Checker::macro_expanded`, which knows the globals checked; a
;; program's own are refused where each is checked, `guard-defs`).
(define global-macro (->* (syn) unit)
  (lambda (s) (globals-taken (syntax-names s) s)))
(define globals-taken (->* (names syn) unit)
  (lambda (ns s)
    (cond ((null? ns) #u)
          ((global-before? (car ns))
           (pfail (string-append "`" (§symbol->string (car ns))
                                 "` is defined already: a macro may not take its name")
                  s))
          (else (globals-taken (cdr ns) s)))))
;; Each of macros `ns`, an expansion's at `s`, of a global's name, before
;; or of the forms before it: refused there (`Checker::macro_expanded`).
(define globals-taken-now (->* (names syn) unit)
  (lambda (ns s)
    (cond ((null? ns) #u)
          ((global-now? (car ns))
           (pfail (string-append "`" (§symbol->string (car ns))
                                 "` is defined already: a macro may not take its name")
                  s))
          (else (globals-taken-now (cdr ns) s)))))
;; Tops `ts`, each definition's names noted as globals, until one of them is a macro's: as the Rust
;; checker refuses it where it is checked (`top_defining_kept`), a form refused there, said where
;; the macro is if a form after this one (of `later`) makes it; else said at the definition, which
;; an `import` or `include` made after expansion.
(define guard-defs (->* (top-list syns-a) top-list)
  (lambda (ts later)
    (if (null? ts)
        nil
        (let ((bad (bad-name (top-names (car ts)) later)))
          (if (null? bad)
              (begin (globals! (top-names (car ts)))
                     (cons (car ts) (guard-defs (cdr ts) later)))
              (let* ((n (§symbol->string (extract (car bad) 1))) (site (extract (car bad) 2))
                     (why (if (null? site)
                              (string-append "`" n "` is a macro's name, which is not defined "
                                             "again")
                              (string-append "`" n "` is defined already: a macro may not take its "
                                             "name")))
                     (a (if (null? site) (top-start (car ts)) (extract (car site) 1)))
                     (b (if (null? site) (top-end (car ts)) (extract (car site) 2))))
                (the top-list (list (t-exp (e-module (loaded-error why) a b 0 0))))))))))
;; The first of `ns` a macro's, with where a later form makes it one (none
;; if no later form does), in a list of one.
(define-type sites (listof (tupleof int int) acyclic))
(define bad-name (->* (names syns-a) (listof (productof (1 symbol) (2 sites)) acyclic))
  (lambda (ns later)
    (if (null? ns)
        nil
        (let ((site (later-macro-site (car ns) later (raw-loaded (get loaded)))))
          (if (or (not (null? site)) (macro? (car ns)))
              (list (product (1 (car ns)) (2 site)))
              (bad-name (cdr ns) later))))))
;; The names a top-level form defines as values (`Checker::defined_names`).
(define top-names (->* (top) names)
  (lambda (x)
    (tagcase x
      (t-define (n ty e a b) (list n))
      (t-define-rec (bs a b) (rec-binding-names bs))
      (t-define-syscall (req s a b)
        (let ((items (syn-items s "a syscall")))
          (if (and (> (len items) 1) (syn-symbol? (nth items 1)))
              (list (syn-symbol (nth items 1)))
              nil)))
      (else y nil))))
(define rec-binding-names (->* ((listof (productof (1 symbol) (2 syn) (3 exp)) acyclic)) names)
  (lambda (bs) (if (null? bs) nil (cons (extract (car bs) 1) (rec-binding-names (cdr bs))))))
(define top-start (->* (top) int)
  (lambda (x)
    (tagcase x
      (t-define (n ty e a b) a) (t-define-rec (bs a b) a) (t-define-syscall (q s a b) a)
      (else y 0))))
(define top-end (->* (top) int)
  (lambda (x)
    (tagcase x
      (t-define (n ty e a b) b) (t-define-rec (bs a b) b) (t-define-syscall (q s a b) b)
      (else y 0))))
;; The files the hidden globals `ts` are, each by its key and its trees.
(define loads-of (->* (top-list) loads)
  (lambda (ts)
    (if (null? ts)
        nil
        (tagcase (car ts)
          (t-define (n ty e a b)
            (let* ((name (§symbol->string n)) (key (substring name 8 (string-length name)))
                   (f (loaded-keyed (get loaded) key)))
              (if (null? f)
                  (loads-of (cdr ts))
                  (the loads (cons (product (1 key) (2 (extract (car f) 5)))
                                   (loads-of (cdr ts)))))))
          (else y (loads-of (cdr ts)))))))
;; The file read whose key, as a hidden global names it, is `key` (its own,
;; or a `load-input`'s, `input:` before it: `parse-loaded`), in a list of one.
(define loaded-keyed (->* ((listof loaded-file acyclic) string) (listof loaded-file acyclic))
  (lambda (fs key)
    (cond ((null? fs) nil)
          ((or (string=? (extract (car fs) 7) key)
               (and (not (input-key? (extract (car fs) 7)))
                    (string=? (string-append "input:" (extract (car fs) 7)) key)))
           (the (listof loaded-file acyclic) (cons (car fs) nil)))
          (else (loaded-keyed (cdr fs) key)))))

;;; ------------------------------------------------------------ aliases

;; A procedural macro's aliases (`macros-procedural.fx`; `TODO.md` §228), decided where both the
;; checker and the compiler read them: `§~K.N:x`, which an expansion bound, is a name of its own;
;; one it left free is the top level's `x`, `(with #%toplevel x)` (`aliases.rs`). The aliases the
;; top level defined so far, in the session: each read alone, as a REPL's entry or `fixpt eval`'s
;; form; an alias is spelled once in a session.
(define alias-defs (ref names rs) (new nil))
(define alias? (->* (symbol) bool)
  (lambda (n) (not (string=? (label-name (§symbol->string n)) (§symbol->string n)))))
(define name-in? (->* (symbol names) bool)
  (lambda (n ns) (and (not (null? ns)) (or (symbol=? n (car ns)) (name-in? n (cdr ns))))))
(define unalias-tops (->* (top-list) top-list)
  (lambda (ts) (if (null? ts) nil (cons (unalias-top (car ts)) (unalias-tops (cdr ts))))))
(define unalias-top (->* (top) top)
  (lambda (t)
    (tagcase t
      (t-define (n ty e a b)
        (begin (if (alias? n) (set alias-defs (cons n (get alias-defs))) #u)
               (t-define n ty (unalias e (list n)) a b)))
      (t-define-rec (bs a b)
        (let ((ns (rec-names bs)))
          (begin (set alias-defs (append ns (get alias-defs)))
                 (t-define-rec (unalias-rec bs ns) a b))))
      (t-exp (e) (t-exp (unalias e nil)))
      (else y t))))
;; Each alias in `e` that nothing binds where it is, `bound` those around
;; it, nor the top level defined: the top level's name.
(define unalias (->* (exp names) exp)
  (lambda (e bound)
    (tagcase e
      (e-var (s a b k kr)
        (if (or (not (alias? s)) (name-in? s bound) (name-in? s (get alias-defs)))
            e
            (e-with '#%toplevel (e-var (§string->symbol (label-name (§symbol->string s))) a b k kr)
                    a b k kr (rl-none))))
      (e-lambda (ps body a b k kr) (e-lambda ps (unalias body (param-names ps bound)) a b k kr))
      (e-app (f xs a b k kr) (e-app (unalias f bound) (unalias-each xs bound) a b k kr))
      (e-plambda (bs body a b k kr) (e-plambda bs (unalias body bound) a b k kr))
      (e-proj (body ds a b k kr) (e-proj (unalias body bound) ds a b k kr))
      (e-if (t c x a b k kr) (e-if (unalias t bound) (unalias c bound) (unalias x bound) a b k kr))
      (e-letrec (bs body a b k kr)
        (let ((in (append (rec-names bs) bound)))
          (e-letrec (unalias-rec bs in) (unalias body in) a b k kr)))
      (e-let (bs body a b k kr)
        (e-let (unalias-binds bs bound) (unalias body (bind-names bs bound)) a b k kr))
      (e-begin (xs a b k kr) (e-begin (unalias-each xs bound) a b k kr))
      (e-prompt (t body h a b k kr)
        (e-prompt (unalias t bound) (unalias body bound) (unalias h bound) a b k kr))
      (e-letregion (m r p body a b k kr) (e-letregion m r p (unalias body bound) a b k kr))
      (e-rlambda (r l a b k kr) (e-rlambda (unalias r bound) (unalias l bound) a b k kr))
      (e-the (t x a b k kr) (e-the t (unalias x bound) a b k kr))
      (e-convention (c x a b k kr) (e-convention c (unalias x bound) a b k kr))
      (e-bloblet (op i xs d a b k kr) (e-bloblet op i (unalias-each xs bound) d a b k kr))
      (e-product (fs a b k kr) (e-product (unalias-binds fs bound) a b k kr))
      (e-extract (x l d a b k kr) (e-extract (unalias x bound) l d a b k kr))
      (e-sum (l x a b k kr) (e-sum l (unalias x bound) a b k kr))
      (e-tagcase (x arms els d a b k kr)
        (e-tagcase (unalias x bound) (unalias-arms arms bound) (unalias-else els bound) d
                   a b k kr))
      (e-module (items a b k kr) (e-module (unalias-items items (item-names items bound)) a b k kr))
      (e-with (m body a b k kr wrl)
        (if (or (symbol=? m '#%fx) (symbol=? m '#%toplevel))
            e
            (e-with m (unalias body bound) a b k kr wrl)))
      (else y e))))
(define unalias-each (->* ((listof exp acyclic) names) (listof exp acyclic))
  (lambda (xs bound)
    (if (null? xs) nil (cons (unalias (car xs) bound) (unalias-each (cdr xs) bound)))))
(define param-names (->* (param-list names) names)
  (lambda (ps bound)
    (if (null? ps) bound (cons (extract (car ps) 1) (param-names (cdr ps) bound)))))
(define rec-names (->* ((listof (productof (1 symbol) (2 syn) (3 exp)) acyclic)) names)
  (lambda (bs) (if (null? bs) nil (cons (extract (car bs) 1) (rec-names (cdr bs))))))
(define unalias-rec
  (->* ((listof (productof (1 symbol) (2 syn) (3 exp)) acyclic) names)
       (listof (productof (1 symbol) (2 syn) (3 exp)) acyclic))
  (lambda (bs bound)
    (if (null? bs)
        nil
        (cons (product (1 (extract (car bs) 1)) (2 (extract (car bs) 2))
                       (3 (unalias (extract (car bs) 3) bound)))
              (unalias-rec (cdr bs) bound)))))
(define bind-names (->* ((listof (productof (1 symbol) (2 exp)) acyclic) names) names)
  (lambda (bs bound)
    (if (null? bs) bound (cons (extract (car bs) 1) (bind-names (cdr bs) bound)))))
(define unalias-binds
  (->* ((listof (productof (1 symbol) (2 exp)) acyclic) names)
       (listof (productof (1 symbol) (2 exp)) acyclic))
  (lambda (bs bound)
    (if (null? bs)
        nil
        (cons (product (1 (extract (car bs) 1)) (2 (unalias (extract (car bs) 2) bound)))
              (unalias-binds (cdr bs) bound)))))
;; A `tagcase`'s `else`, its name in scope in its body.
(define unalias-else
  (->* ((listof (productof (1 symbol) (2 exp)) acyclic) names)
       (listof (productof (1 symbol) (2 exp)) acyclic))
  (lambda (bs bound)
    (if (null? bs)
        nil
        (cons (product (1 (extract (car bs) 1))
                       (2 (unalias (extract (car bs) 2) (cons (extract (car bs) 1) bound))))
              (unalias-else (cdr bs) bound)))))
(define unalias-arms
  (->* ((listof (productof (1 symbol) (2 bool) (3 names) (4 exp)) acyclic) names)
       (listof (productof (1 symbol) (2 bool) (3 names) (4 exp)) acyclic))
  (lambda (arms bound)
    (if (null? arms)
        nil
        (let ((r (car arms)))
          (cons (product (1 (extract r 1)) (2 (extract r 2)) (3 (extract r 3))
                         (4 (unalias (extract r 4) (append (extract r 3) bound))))
                (unalias-arms (cdr arms) bound))))))
(define item-names
  (->* ((listof (productof (1 int) (2 names) (3 syns-a) (4 (listof exp acyclic))) acyclic) names)
       names)
  (lambda (items bound)
    (if (null? items) bound (append (extract (car items) 2) (item-names (cdr items) bound)))))
(define unalias-items
  (->* ((listof (productof (1 int) (2 names) (3 syns-a) (4 (listof exp acyclic))) acyclic) names)
       (listof (productof (1 int) (2 names) (3 syns-a) (4 (listof exp acyclic))) acyclic))
  (lambda (items bound)
    (if (null? items)
        nil
        (let ((it (car items)))
          (cons (product (1 (extract it 1)) (2 (extract it 2)) (3 (extract it 3))
                         (4 (unalias-each (extract it 4) bound)))
                (unalias-items (cdr items) bound))))))

;;; ------------------------------------------------------------ a file's own macros

;; Each file loaded, its own macros' uses expanded (`binding-shapes.md`, step 3; Heist's (a); the
;; Rust checker's `file_own_expanded`): each `define-syntax`, hidden or not, defined in order where
;; the file's items are (`file-scope-begin!`), and the items after it expanded by them, each name a
;; template leaves free the file's item or standard binding of that name, a binder at the use that
;; would capture it renamed. Each `import-with-syntax`, hidden or not, of a name the file defines
;; before it by `load-module`, defines the macros of that file it takes there, each as that file
;; means it, and is the `include` of the rest (`binding-shapes.md`, step 4; Heist's (b)); a file
;; that writes a path, `a::b`, too (`paths-in?`). Its `define-syntax`es kept; a shape's no macro.
;; Once for each file, both lists of them alike; a file whose expansion fails keeps why, which its
;; load says. The forms each file changed was read as kept, for an importer (`raw-files!`).
(define loaded-own-expanded! (->* () unit)
  (lambda ()
    ;; None of a parse before's, whose bases are this one's too.
    (let ((fs (begin (set raw-kept nil) (raw-files! nil) (files-own-expanded (get loaded)))))
      (begin (raw-files! (get raw-kept))
             (set loaded fs) (set loaded-next (same-files (get loaded-next) fs))))))
(define raw-kept (ref (listof (tupleof int syns-a) acyclic) rs) (new nil))
(define files-own-expanded (->* (loaded-files) loaded-files)
  (lambda (fs)
    (if (null? fs) nil (cons (file-own-expanded (car fs)) (files-own-expanded (cdr fs))))))
(define same-files (->* (loaded-files loaded-files) loaded-files)
  (lambda (ns fs)
    (if (null? ns)
        nil
        (cons (let ((f (loaded-based fs (extract (car ns) 2)))) (if (null? f) (car ns) (car f)))
              (same-files (cdr ns) fs)))))
(define file-own-expanded (->* (loaded-file) loaded-file)
  (lambda (f)
    (if (or (<= (extract f 2) 0) (extract f 8)
            (not (or (own-macros? (extract f 5)) (imports-syntax-in? (extract f 5))
                     (paths-in? (extract f 5))
                     ;; Or it opens a module, and a file gives macros (`TODO.md`
                     ;; §341, 5, C; `Checker::opens_given_macros`).
                     (and (opener-in? (extract f 5)) (loaded-macros? (get loaded))))))
        (words-headed f)
        (let* ((saved (file-scope-begin!))
               (named (fresh-scope-begin! (file-prefix (extract f 7) #f)))
               (outer-words (get own-words))
               (fgiven (file-given-begun! (extract f 5)))
               (loads (begin (set own-loads nil) (set own-params nil) (set own-hidden #f)
                             (set own-words nil)
                             (set raw-kept (cons (tuple (extract f 2) (extract f 5))
                                                 (get raw-kept)))))
               (r (prompt parse-tag (begin (set own-out (own-each (extract f 5))) (p-ok nil))
                          (lambda ((r presult)) r)))
               (ended (begin (fresh-scope-end! named) (file-scope-end! saved)
                             (set own-words outer-words) (file-given-ended! fgiven))))
          (tagcase r
            ;; Its forms as read, which its shape is found from; the
            ;; error said where it is loaded (`parse-load-file`).
            (p-err (m x y)
              (product (1 (extract f 1)) (2 (extract f 2))
                       ;; At its place in the file, an expansion's part's where its template has it.
                       (3 (in-loaded-as (get loaded) (extract f 2) (extract f 4) m
                                        (extract (source-of x) 1)))
                       (4 (extract f 4)) (5 (extract f 5)) (6 (extract f 6)) (7 (extract f 7))
                       (8 #f)))
            (else y
              (product (1 (extract f 1)) (2 (extract f 2)) (3 (extract f 3)) (4 (extract f 4))
                       (5 (get own-out)) (6 (extract f 6)) (7 (extract f 7)) (8 #f))))))))
(define own-out (ref syns-a rs) (new nil))
(define loaded-macros? (->* (loaded-files) bool)
  (lambda (fs) (and (not (null? fs)) (or (own-macros? (extract (car fs) 5))
                                         (loaded-macros? (cdr fs))))))
;; File `f`, of no macro of its own, each item's lists a kernel's word heads
;; that a binder around it binds or an item before it defines, applications
;; (`own-headed`), as every module file's items are in the Rust checker
;; (`items_heads_written`): if an item binds and heads a list with such a word, defines one or
;; names a standard procedure a file built in gives, else itself.
(define words-headed (->* (loaded-file) loaded-file)
  (lambda (f)
    (if (or (<= (extract f 2) 0) (extract f 8)
            (not (or (any-scoped-words? (extract f 5)) (any-defines-word? (extract f 5))
                     (any-standards? (extract f 5)) (any-with-heads? (extract f 5)))))
        f
        (let* ((outer (get own-words)) (fgiven (file-given-begun! (extract f 5)))
               (xs (begin (set own-words nil) (headed-each (extract f 5)))))
          (begin (set own-words outer) (file-given-ended! fgiven)
                 (product (1 (extract f 1)) (2 (extract f 2)) (3 (extract f 3)) (4 (extract f 4))
                          (5 xs) (6 (extract f 6)) (7 (extract f 7)) (8 (extract f 8))))))))
(define headed-each (->* (syns-a) syns-a)
  (lambda (xs)
    (if (null? xs)
        nil
        (let ((x (if (form-of? (car xs) 'hide)
                     (let ((items (syn-items (car xs) "")))
                       (mk-list (cons (car items) (headed-each (cdr items)))
                                (syn-start (car xs)) (syn-end (car xs))))
                     (own-headed (car xs)))))
          (cons x (headed-each (cdr xs)))))))
;; Whether an item of `xs` names a standard procedure a file built in gives
;; (`TODO.md` §341, 3): its free references are that file's members.
(define any-standards? (->* (syns-a) bool)
  (lambda (xs)
    (and (not (null? xs))
         (or (not (null? (standards-in (car xs) nil))) (any-standards? (cdr xs))))))
;; Whether a kernel's word heads a list in what a `with` in an item of `xs`
;; opens (`TODO.md` §341, 5).
(define any-with-heads? (->* (syns-a) bool)
  (lambda (xs)
    (and (not (null? xs)) (or (with-kernel-heads? (car xs) #f) (any-with-heads? (cdr xs))))))
;; Whether an item of `xs`, or of a `hide` of them, defines a kernel's word.
(define any-defines-word? (->* (syns-a) bool)
  (lambda (xs)
    (and (not (null? xs))
         (or (if (form-of? (car xs) 'hide)
                 (any-defines-word? (cdr (syn-items (car xs) "")))
                 (any-reserved? (syn-defined-names (car xs))))
             (any-defines-word? (cdr xs))))))
;; The file's `(define name (load-module "path"))`s so far (`file-loads`).
(define own-loads (ref file-loads rs) (new nil))
;; The file's module parameters an instance of a file is given as
;; (`params-loaded`), and whether the form read is in a `hide`.
(define own-params (ref file-loads rs) (new nil))
(define own-hidden (ref bool rs) (new #f))
;; Whether forms `xs` import a file's macros (`import-with-syntax`), hidden or not.
(define imports-syntax-in? (->* (syns-a) bool)
  (lambda (xs) (and (not (null? xs))
                    (or (form-of? (car xs) 'import-with-syntax)
                        (and (form-of? (car xs) 'hide)
                             (imports-syntax-in? (cdr (syn-items (car xs) ""))))
                        (imports-syntax-in? (cdr xs))))))
;; Whether forms `xs` write a path, `a::b` (`TODO.md` §296), outside a
;; quoted datum, which the expander writes as the `with`s it is.
(define paths-in? (->* (syns-a) bool)
  (lambda (xs) (and (not (null? xs)) (or (path-in? (car xs)) (paths-in? (cdr xs))))))
(define path-in? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (and (not (form-of? s 'quote)) (paths-in? items)))
      (dotted (items t d a b x) (and (not (form-of? s 'quote)) (or (paths-in? items) (path-in? t))))
      (vec (items d a b x) #f)
      (atom (d a b x)
        (and (syn-symbol? s)
             (let ((n (§symbol->string (syn-symbol s))))
               (and (> (string-length n) 0)
                    (not (char=? (string-ref n 0) #\§))
                    (>= (string-search n "::" 0) 0))))))))
;; Whether forms `xs` define a macro, hidden or not.
(define own-macros? (->* (syns-a) bool)
  (lambda (xs)
    (and (not (null? xs))
         (or (own-macro? (car xs)) (for-syntax? (car xs))
             (and (form-of? (car xs) 'hide) (own-macros? (cdr (syn-items (car xs) ""))))
             (own-macros? (cdr xs))))))
;; Where the loads of a module file's phase-1 form `x` are from: its file's
;; directory, by its key (`key-dir`; `top.rs`'s `own_dir`), `""` the program's.
(define phase1-dir (->* (syn) string)
  (lambda (x)
    (let* ((a (syn-start x))
           (f (if (< a load-base)
                  nil
                  (loaded-based (get loaded) (* load-base (quotient a load-base))))))
      (if (null? f) "" (key-dir (extract (car f) 7))))))
(define own-macro? (->* (syn) bool)
  (lambda (x) (and (defines-syntax? x) (not (shape-definition? x)))))
(define own-each (->* (syns-a) syns-a)
  (lambda (xs)
    (if (null? xs)
        nil
        (let* ((x (car xs))
               (made (begin
                      (form-begun! x)
                      (set own-loads (file-load-noted x (get own-loads)))
                      (cond ((form-of? x 'module-parameters)
                             (begin (set own-params (params-loaded x)) (list x)))
                            ((shape-definition? x) (list x))
                            ((form-of? x 'import-with-syntax)
                             (import-in-file pfail-at x (get own-loads) (get loaded)
                                             (get own-params) (get own-hidden)))
                            ((own-macro? x) (begin (define-macro pfail-at x nil) (list x)))
                            ;; Phase 1's, in force for the file's macros after;
                            ;; kept for an importer's, as its macros are, and
                            ;; no item of its module's (`file-items`).
                            ((for-syntax? x)
                             (begin (for-syntax! pfail-at x (phase1-dir x)) (list x)))
                            ((form-of? x 'hide)
                             (let* ((items (syn-items x ""))
                                    (inner (begin (set own-hidden #t) (own-each (cdr items)))))
                               (begin (set own-hidden #f)
                                      (list (mk-list (cons (car items) inner)
                                                     (syn-start x) (syn-end x))))))
                            (else (begin (set top-words (names-among (words-in x) (get own-words)))
                                         (if (get file-opens) (given-for! x) #u)
                                         (own-expanded (expand-top pfail-at x))))))))
          (append made (own-each (cdr xs)))))))
(define own-expanded (->* (syns-a) syns-a)
  (lambda (xs)
    (if (null? xs)
        nil
        (let ((x (own-headed (aliases-resolved pfail-at (sealed-written pfail-at (car xs))
                                               (def-envs-given) captor-tag))))
          (cons x (own-expanded (cdr xs)))))))
;; A module file's item `x`, each list a kernel's word heads that a binder
;; around it binds, or an item before it defines (`own-words`), an
;; application (`Checker::items_heads_written`, `TODO.md` §341, 2); what it defines of them noted.
(define own-words (ref names rs) (new nil))
(define own-headed (->* (syn) syn)
  (lambda (x)
    (let ((y (begin (set top-words (names-among (words-in x) (get own-words)))
                    (if (get file-opens) (given-for! x) #u)
                    (marks-given!) (kernel-heads-written pfail-at x))))
      (begin (set own-words (append (reserved-only (syn-defined-names y))
                                    (get own-words)))
             (if (get file-opens) (item-shaped! y) #u)
             y))))
;; A module file's items read in order (`Macros::items_given_begun`,
;; `TODO.md` §341, 5): if one opens a module (`file-opens`), what each module
;; opened gives read from the shapes of the items before it, none of the
;; program's, each item shaped once read (`item-shaped!`); the program's
;; put back after (`file-given-ended!`).
(define file-opens (ref bool rs) (new #f))
(define file-given-begun! (->* (syns-a) (tupleof name-tree name-tree bool))
  (lambda (xs)
    (let ((was (tuple (get top-vals) (get top-descs) (get file-opens))))
      (begin (set file-opens (opener-in? xs))
             (if (get file-opens)
                 (begin (set top-vals (shared-only (get top-vals) (nm-leaf)))
                        (set top-descs (nm-leaf)))
                 #u)
             was))))
(define file-given-ended! (->* ((tupleof name-tree name-tree bool)) unit)
  (lambda (was)
    (begin (set top-vals (extract was 1)) (set top-descs (extract was 2))
           (set file-opens (extract was 3)))))
;; Item `y`, read, shaped for the items after; no form's refusal at a head
;; read as what a module gives.
(define item-shaped! (->* (syn) unit)
  (lambda (y)
    (begin (uses-unnoted! (get app-heads-out))
           (let ((shaped (top-shaped y))) #u)
           (set given-on #f)
           (given-taken! nil #f))))

;; The entry point: a program's forms, as read, read with `keys` (the mode, the session's state, the
;; checker's switches: `parser-types.fx`), to trees, each expression numbered (`parser-ids.fx`), or
;; an error; and the session's state after them, the parser's count before them, and the keys given,
;; in order (`walk-given`). The prompt catches every failure, but its tag is a global whose type
;; names `rp`, so the control effect stays in the type, as the reader's on `re` do; `rp` is one of
;; the regions this module is given, so that is still licensed.
(define parse-program (->* (keys syns-a) keyed)
  (lambda (keys forms)
    (let* ((t (walk-of keys)) (base (walk-count t)))
      (begin (shared-reset!)
             (macros-at! (walk-state t))
             ;; The loads' files given the shaper first: what a module an
             ;; item opens gives is read as the files' items are read
             ;; (`file-given-begun!`, `TODO.md` §341, 5).
             (shapes-at! (walk-state t) (get loaded))
             (loaded-own-expanded!)
             (shapes-at! (walk-state t) (get loaded))
             (set files-shaped-count -1)
             (let* ((parsed (prompt parse-tag (p-ok (parse-tops t (extract keys 3) forms))
                                    (lambda (r) r)))
                    (done (walk-done! t))
                    ;; A key `validate` found given twice, the parse's error.
                    (wrong (walk-wrong))
                    (r (if (string=? (extract wrong 1) "")
                           parsed
                           (p-err (extract wrong 1) (extract wrong 2) (extract wrong 3)))))
               (product (1 r) (2 (walk-state t)) (3 base) (4 (walk-given t))))))))
