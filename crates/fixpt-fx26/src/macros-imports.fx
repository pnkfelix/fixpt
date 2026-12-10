;;; Typed hygienic macros, in FX-26: a file's macros, which
;;; `import-with-syntax` brings (`macros.rs`'s `define_file`,
;;; `Checker::import_file_macros`), defined by the expander (`macros.fx`),
;;; each meaning what it meant in its file. Loaded by `parser-top.fx`; loads
;;; `macros-templates.fx`, and gives it on (`templates-module`), so that the
;;; parser's instances of the expander's parts are one.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define templates-module ((proj (load-module "fx26:macros-templates.fx") rs re rm rc rp)))
(define macros-module (with templates-module macros-module))
(import macros-module atom define-macro defined fail-at file-items file-syntax
        head-name import-usage in-loaded-as internal-names internal-of len load-base load-of
        load-path loaded-path loads macro-names macro-of macro? mk-list mk-symbol name-filter
        names-shown not-macros nth proper shown-names syn-end syn-start syn-symbol syn-symbol?
        taken? without-load marks for-syntax? for-syntax! key-dir frame-of syntax-names
        alias-form? trailmark-form syntax-type-form procedural-form module-internal
        module-macro-names given-around macros-but
        (type fails file-macro files filter macro macro-env mades names scope syn syns-a marked))
(define procedural-module (with macros-module procedural-module))
(import procedural-module phase1-forms-now phase1-forms! def-env-is def-env-now! procedurals
        (type procedural def-env clauses pvars))
(define fresh-module (with macros-module fresh-module))
(import fresh-module file-prefix instance-prefix file-keys-begin! file-keys-end! use-begin! use-end!
        form-begin! module-named module-root form-key)
(import macros-module expand-top made-syntax-taken! makes-top-defns? imports-syntax? hide-form?
        defines-syntax? name-in?)
(define files-module (with macros-module files-module))
(import files-module read-at def-path instance-path import-named load-form-of)
(define parser-module (with macros-module parser-module))
(import parser-module parse-tag p-ok pfail-at (type loaded-file presult))

(define-type pairs (listof (tupleof symbol symbol) acyclic))
;; `(include lib)`, `form`, `lib` a name defined as `(load-module "path")` of
;; a file that gives macros: as `(import-with-syntax lib)` is, its macros
;; defined by their names, and the `include` of the rest, in a list of one;
;; else none (`TODO.md` §341, 5, C). Of `fs`, the files the driver read.
;; Of a top-level module's, `ms`, its macros so, by its shape.
(define include-file-macros (->* (fails syn files pairs) syns-a)
  (lambda (fail form fs ms)
    (let ((f (include-file-macros-of fail form fs)))
      (if (and (null? f) (not (null? ms))) (macros-included! form ms) f))))
(define macros-included! (->* (syn pairs) syns-a)
  (lambda (form ms)
    (if (null? ms)
        (list form)
        (let ((m (macro-of (extract (car ms) 2) (get defined)))
              (k (own-mark (extract (car ms) 2) (get marks))))
          (begin (cond ((not (null? m))
                        (set defined (cons (tuple (extract (car ms) 1) (car m)) (get defined))))
                       ;; A trailmark or a syntax type: bound as the module's is.
                       ((> k 0)
                        (begin (set defined (macros-but (extract (car ms) 1) (get defined)))
                               (set marks (cons (tuple (extract (car ms) 1) k) (get marks)))))
                       (else #u))
                 (macros-included! form (cdr ms)))))))
(define include-file-macros-of (->* (fails syn files) syns-a)
  (lambda (fail form fs)
    (let* ((items (proper form))
           (lib (if (and (= (len items) 2) (syn-symbol? (nth items 1)))
                    (list (syn-symbol (nth items 1)))
                    nil))
           (path (if (or (null? lib) (name-in? (car lib) (get instances)))
                     nil
                     (load-of (car lib) (get loads))))
           (f (if (null? path) nil (loaded-path (car path) fs))))
      (if (and (not (null? f)) (shown-macro? (file-syntax (raw-forms (car f)))))
          (import-file-macros fail form fs)
          nil))))
(define shown-macro? (->* ((listof file-macro acyclic)) bool)
  (lambda (ms)
    (and (not (null? ms))
         (or (let ((x (extract (car ms) 1)))
               (and (not (extract (car ms) 2)) (defines-syntax? x)
                    (let ((items (proper x)))
                      (not (and (= (len items) 3)
                                (string=? (head-name (nth items 2)) "modnames"))))))
             (shown-macro? (cdr ms))))))
;; The macros of `ms`, each a name and the name the expander has it by,
;; `%syntax:key:name`, that a module a form opens gives (`TODO.md` §341, 5, C):
;; each file's defined by those names, none by its own, where not so defined
;; already (`Checker::file_macros_shaped`). Of `fs`, the files the driver read.
;; A file whose macros are refused gives none here: its load says why.
(define given-macros-defined!
        (->* (fails syn (listof (tupleof symbol symbol) acyclic) files) unit)
  (lambda (fail form ms fs)
    (if (null? ms)
        #u
        (let* ((n (symbol->string (extract (car ms) 1))) (i (symbol->string (extract (car ms) 2)))
               (key (substring i 8 (- (string-length i) (+ (string-length n) 1))))
               (f (if (or (macro? (extract (car ms) 2))
                          (> (own-mark (extract (car ms) 2) (get marks)) 0))
                      nil
                      (keyed-file key fs))))
          (begin (if (null? f)
                     #u
                     (let ((r (prompt parse-tag
                                      (begin (file-macros-of pfail-at form (car f) none fs nil)
                                             (p-ok nil))
                                      (lambda ((r presult)) r))))
                       #u))
                 (given-macros-defined! fail form (cdr ms) fs))))))
;; The file of key `key` the driver read, of `fs`, in a list of one.
;; A filter that takes none of a file's macros by its own name.
(define none (listof filter acyclic) (list (tuple #t (the syns-a nil))))
(define keyed-file (->* (string files) files)
  (lambda (key fs)
    (cond ((null? fs) nil)
          ((and (string=? (extract (car fs) 7) key) (> (extract (car fs) 2) 0)) (list (car fs)))
          (else (keyed-file key (cdr fs))))))
;; Notes a top-level `(define name (load-module "path"))`, the file
;; `import-with-syntax` of `name` reads, or `(define name ((proj (load-module
;; "path") arg …)))`, an instance of it, which `instances` notes; any other
;; definition of `name` forgets it (`Checker::note_load_def`).
(define note-load-def! (->* (syn) unit)
  (lambda (form)
    (let ((items (proper form)))
      (if (and (>= (len items) 3) (string=? (head-name form) "define") (syn-symbol? (nth items 1)))
          (let* ((n (syn-symbol (nth items 1)))
                 (init (nth items (- (len items) 1)))
                 (path (def-path init))
                 (kept (without-load n (get loads)))
                 (ok (and (not (null? path)) (<= (len items) 4))))
            (begin
              (set loads (if ok (cons (tuple n (car path)) kept) kept))
              (set instances (if (and ok (not (null? (instance-path init))))
                                 (cons n (without-name n (get instances)))
                                 (without-name n (get instances))))))
          #u))))
(define instances (ref names rs) (new nil))
(define without-name (->* (symbol names) names)
  (lambda (n ns)
    (cond ((null? ns) nil)
          ((symbol=? n (car ns)) (without-name n (cdr ns)))
          (else (cons (car ns) (without-name n (cdr ns)))))))

;; The standard bindings' names, which a file's macro may name: what the
;; driver says, as the Rust checker has them (`standard-names!`).
(define standard-names (ref names rs) (new nil))
(define standard-names! (->* (names) unit) (lambda (ns) (set standard-names ns)))


;; The forms the files whose own macros' uses were expanded were read as, by
;; base (`parser-top.fx`'s `loaded-own-expanded!`): what an importer reads
;; of each, as the Rust checker reads its text again (`file_macros_at`).
(define-type raw (listof (tupleof int syns-a) acyclic))
(define raw-files (ref raw rs) (new nil))
(define raw-files! (->* (raw) unit) (lambda (r) (set raw-files r)))
(define raw-forms (->* (loaded-file) syns-a)
  (lambda (f) (raw-at (extract f 2) (get raw-files) (extract f 5))))
;; The files read, `fs`, each with its forms as read.
(define raw-loaded (->* (files) files)
  (lambda (fs)
    (if (null? fs)
        nil
        (let ((f (car fs)))
          (cons (product (1 (extract f 1)) (2 (extract f 2)) (3 (extract f 3)) (4 (extract f 4))
                         (5 (raw-forms f)) (6 (extract f 6)) (7 (extract f 7)) (8 (extract f 8)))
                (raw-loaded (cdr fs)))))))
(define raw-at (->* (int raw syns-a) syns-a)
  (lambda (base r forms)
    (cond ((null? r) forms)
          ((= base (extract (car r) 1)) (extract (car r) 2))
          (else (raw-at base (cdr r) forms)))))

;; `(import-with-syntax lib)`, `lib` a name defined as `(load-module
;; "path")`: the file's macros defined, each as the file means it, and the
;; rest of what it gives as `(include lib)` gives it: that `include`'s form,
;; in a list of one; none if `(only …)` names macros alone. Of `fs`, the
;; files the driver read (`Checker::import_file_macros`).
(define import-file-macros (->* (fails syn files) syns-a)
  (lambda (fail form fs)
    (let* ((items (proper form)) (a (syn-start form)) (b (syn-end form))
           (named (if (or (= (len items) 2) (= (len items) 3)) (import-named (nth items 1)) "")))
      (if (string=? named "")
          (begin (fail-at fail import-usage form) nil)
          (let* ((lib (string->symbol named)) (root (module-root lib))
                 (filter (if (= (len items) 3)
                             (the (listof filter acyclic) (list (name-filter fail (nth items 2))))
                             nil))
                 (path (load-of root (get loads))))
            (if (null? path)
                (begin (fail-at fail (not-load root) form) nil)
                (let* ((f0 (loaded-path (car path) fs))
                       ;; A path, `env::m`: its file found through the
                       ;; definitions of the file its first name loads.
                       (f (if (or (null? f0) (symbol=? root lib))
                              f0
                              (path-file fail form named (car f0) (+ (path-at named) 2) fs))))
                  (cond
                    ((null? f0)
                     (begin (fail-at fail (string-append "cannot read `" (car path) "`") form) nil))
                    ((null? f) nil)
                    (else
                     (let* ((inst (if (or (not (symbol=? root lib)) (name-in? lib (get instances)))
                                      (list lib)
                                      nil))
                            (g (given-names (file-macros-of fail form (car f) filter fs inst))))
                       (begin (set imported (taken-names g filter))
                              (include-of (module-named named a b) filter g a b))))))))))))
;; Where `lib`'s first `::` is.
(define path-at (->* (string) int) (lambda (lib) (string-search lib "::" 0)))
;; The file whose instance path `lib`, `env::m::…`, names from `start` on,
;; of `f`, the file its names before load, read: each name after the first a
;; `define` of the file before, not hidden, of a load or an instance of one,
;; as written: the expander reads it before the checkers, and so from the
;; files' forms, not their types (`Checker::path_file`). In a list of one.
(define path-file (->* (fails syn string loaded-file int files) files)
  (lambda (fail form lib f start fs)
    (let* ((k (string-search lib "::" start)) (end (if (< k 0) (string-length lib) k))
           (step (substring lib start end))
           (load (step-load (string->symbol step) (raw-forms f) nil))
           (g (if (null? load) nil (read-at (syn-start (car load)) fs))))
      (cond ((null? load) (begin (fail-at fail (no-step lib (extract f 4) step) form) nil))
            ((null? g) (begin (fail-at fail (string-append "cannot read `" step "`'s file") form)
                              nil))
            ((< k 0) g)
            (else (path-file fail form lib (car g) (+ k 2) fs))))))
;; The load form of the last `define` of `n` of forms `xs`, not hidden, if
;; it is a load or an instance of one, in a list of one; else `out`'s.
(define step-load (->* (symbol syns-a syns-a) syns-a)
  (lambda (n xs out)
    (if (null? xs)
        out
        (let ((items (proper (car xs))))
          (step-load n (cdr xs)
                     (if (and (>= (len items) 3) (string=? (head-name (car xs)) "define")
                              (syn-symbol? (nth items 1)) (symbol=? n (syn-symbol (nth items 1))))
                         (if (<= (len items) 4) (load-form-of (nth items (- (len items) 1))) nil)
                         out))))))
(define no-step (->* (string string string) string)
  (lambda (lib path step)
    (string-append "`" lib "`: `" path "` defines no `" step "` as `(load-module \"path\")` or an "
                   "instance of one, `((load-module \"path\") arg …)`, which `import-with-syntax` "
                   "of a path reads the macros of")))
;; The macros the last `import-file-macros` defined by their names, which
;; the parser holds to the globals (`top-made`).
(define imported (ref names rs) (new nil))
(define imported-names (->* () names) (lambda () (get imported)))
(define taken-names (->* (names (listof filter acyclic)) names)
  (lambda (ns filter)
    (cond ((null? ns) nil)
          ((taken? (car ns) filter) (cons (car ns) (taken-names (cdr ns) filter)))
          (else (taken-names (cdr ns) filter)))))
(define not-load (->* (symbol) string)
  (lambda (lib)
    (string-append "`import-with-syntax` takes a name defined as `(load-module \"path\")`, "
                   "and `" (symbol->string lib) "` is not one")))
;; An `import-with-syntax`, `form`, in a module file, of loads `ls`, the
;; file's so far (`file-loads`): its file's macros defined, each as the
;; file means it, and the rest the `include` of the hidden global every
;; load of `lib`'s file is, which `lib` is too, by its name, a module's
;; `include` being made before its items (`Checker::file_own_expanded_syn`).
(define import-in-file (->* (fails syn file-loads files file-loads bool) syns-a)
  (lambda (fail form ls fs ps hidden)
    (let* ((items (proper form)) (a (syn-start form)) (b (syn-end form))
           (named (if (or (= (len items) 2) (= (len items) 3)) (import-named (nth items 1)) "")))
      (cond
        ((string=? named "") (begin (fail-at fail import-usage form) nil))
        ((not (symbol=? (module-root (string->symbol named)) (string->symbol named)))
         (begin (import-path-in-file fail form named ls fs ps hidden) nil))
        (else
          (let* ((filter (if (= (len items) 3)
                             (the (listof filter acyclic) (list (name-filter fail (nth items 2))))
                             nil))
                 (lib (syn-symbol (nth items 1)))
                 (param (if (null? (load-of-file lib ls)) (load-of-file lib ps) nil))
                 (load (if (null? param) (load-of-file lib ls) param))
                 (f (if (null? load) nil (read-at (syn-start (car load)) fs))))
            (cond
              ;; A module parameter's: in a `hide` alone, its macros alone,
              ;; as that instance has them (`TODO.md` §300, step 3).
              ((and (not (null? param)) (not hidden))
               (begin (fail-at fail (param-not-hidden lib) form) nil))
              ((and (not (null? param)) (not (null? f)))
               (begin (file-macros-of fail form (car f) filter fs (list lib)) nil))
              ((not (null? (instance-loaded (syn-symbol (nth items 1)) ls)))
               (begin (fail-at fail (instance-in-file (syn-symbol (nth items 1))) form) nil))
              ((null? f) (begin (fail-at fail (not-load (syn-symbol (nth items 1))) form) nil))
              (else
               (include-of (mk-symbol (string-append "%shared:" (extract (car f) 7)) a b) filter
                           (given-names (file-macros-of fail form (car f) filter fs nil))
                           a b)))))))))
;; `import-in-file` of a path, `lib`, `env::m`, from a module parameter `env`:
;; in a `hide` alone, its file found through the parameter's file's
;; definitions, its macros as the instance the path names has them.
(define import-path-in-file (->* (fails syn string file-loads files file-loads bool) unit)
  (lambda (fail form lib ls fs ps hidden)
    (let* ((items (proper form))
           (filter (if (= (len items) 3)
                       (the (listof filter acyclic) (list (name-filter fail (nth items 2))))
                       nil))
           (root (module-root (string->symbol lib)))
           (param (if (null? (load-of-file root ls)) (load-of-file root ps) nil))
           (f (if (or (null? param) (not hidden)) nil (read-at (syn-start (car param)) fs)))
           (g (if (null? f) nil (path-file fail form lib (car f) (+ (path-at lib) 2) fs))))
      (cond ((null? param) (fail-at fail (path-not-param lib root) form))
            ((not hidden)
             (fail-at fail (string-append "`" lib "` is of a module parameter of this file, which "
                                          "no importer of it sees: import its macros in a `hide`, "
                                          "`(hide (import-with-syntax " lib "))`")
                      form))
            ((null? f) (fail-at fail (not-load root) form))
            ((null? g) #u)
            (else (begin (file-macros-of fail form (car g) filter fs (list (string->symbol lib)))
                         #u))))))
(define path-not-param (->* (string symbol) string)
  (lambda (lib root)
    (string-append "`" lib "`: `import-with-syntax` of a path in a module file takes one from a "
                   "module parameter, `(m (load-moduleof \"path\"))`, and `" (symbol->string root)
                   "` is not one")))
;; Why a module parameter's macros are imported in a `hide` alone.
(define param-not-hidden (->* (symbol) string)
  (lambda (m)
    (let ((s (symbol->string m)))
      (string-append "`" s "` is a module parameter of this file, which no importer of it "
                     "sees: import its macros in a `hide`, `(hide (import-with-syntax " s "))`"))))
;; A module file's module parameters given an instance of a file, `(m
;; (load-moduleof "path" …))`, of its `module-parameters` form `x`,
;; each with its type, which the driver read the file by where it starts.
(define params-loaded (->* (syn) file-loads)
  (lambda (x)
    (let ((items (proper x))) (if (< (len items) 2) nil (param-loads (proper (nth items 1)))))))
(define param-loads (->* (syns-a) file-loads)
  (lambda (bs)
    (if (null? bs)
        nil
        (let ((b (proper (car bs))))
          (if (and (>= (len b) 2) (syn-symbol? (car b))
                   (string=? (head-name (nth b 1)) "load-moduleof"))
              (cons (tuple (syn-symbol (car b)) (nth b 1)) (param-loads (cdr bs)))
              (param-loads (cdr bs)))))))
;; Whether a module file's `lib`, of its loads `ls`, is an instance of a file
;; with module parameters, whose macros a module file cannot import: its
;; values' `include` would be of an item (`Checker::load_in_file`). Its
;; load, in a list of one.
(define instance-loaded (->* (symbol file-loads) syns-a)
  (lambda (lib ls)
    (let ((l (load-of-file lib ls)))
      (if (and (not (null? l)) (not (null? (instance-path (car l))))) l nil))))
(define instance-in-file (->* (symbol) string)
  (lambda (lib)
    (string-append "`" (symbol->string lib) "` is an instance of a file with module parameters: "
                   "a module file cannot import its macros, not yet")))
;; A module file's `(define name (load-module "path"))`s so far, the last
;; first, each with its load, which the driver read it by where it starts.
(define-type file-loads (listof (tupleof symbol syn) acyclic))
(define file-load-noted (->* (syn file-loads) file-loads)
  (lambda (x ls)
    (let ((items (proper x)))
      (if (and (>= (len items) 3) (string=? (head-name x) "define") (syn-symbol? (nth items 1)))
          (let ((n (syn-symbol (nth items 1))) (init (nth items (- (len items) 1))))
            (if (and (not (null? (def-path init))) (<= (len items) 4))
                (cons (tuple n init) (without-file-load n ls))
                (without-file-load n ls)))
          ls))))
(define without-file-load (->* (symbol file-loads) file-loads)
  (lambda (n ls)
    (cond ((null? ls) nil)
          ((symbol=? n (extract (car ls) 1)) (without-file-load n (cdr ls)))
          (else (cons (car ls) (without-file-load n (cdr ls)))))))
;; The load `lib` names, of loads `ls`, in a list of one; and the file it
;; read.
(define load-of-file (->* (symbol file-loads) syns-a)
  (lambda (lib ls)
    (cond ((null? ls) nil)
          ((symbol=? lib (extract (car ls) 1)) (list (extract (car ls) 2)))
          (else (load-of-file lib (cdr ls))))))
(define file-of (->* (symbol file-loads files) files)
  (lambda (lib ls fs)
    (let ((load (load-of-file lib ls))) (if (null? load) nil (read-at (syn-start (car load)) fs)))))

;; The `include` that gives the rest, of module `lib`: of the names `filter`
;; lists, those not macros.
(define include-of (->* (syn (listof filter acyclic) names int int) syns-a)
  (lambda (lib filter exported a b)
    (let ((head (list (mk-symbol "include" a b) lib)))
      (if (null? filter)
          (list (mk-list head a b))
          (let ((rest (not-macros (extract (car filter) 2) exported)))
            (if (and (extract (car filter) 1) (null? rest))
                nil
                (list (mk-list (append head
                                       (list (mk-list (cons (mk-symbol (if (extract (car filter) 1)
                                                                           "only"
                                                                           "except")
                                                                       a b)
                                                            rest)
                                                      a b)))
                               a b))))))))

;; Each macro a file gives, with the name the importer has it by.
(define-type given (listof (tupleof symbol symbol) acyclic))
(define given-names (->* (given) names)
  (lambda (g) (if (null? g) nil (cons (extract (car g) 1) (given-names (cdr g))))))

;; The macros of the file read as `f`, which `form` imports: each defined
;; as the file means it (`define-file`); the macros it gives
;; (`Checker::file_macros_at`). `inst`: the instance of it imported, if any,
;; in a list of one (`binding-shapes.md`, step 4 (c)).
(define file-macros-of (->* (fails syn loaded-file (listof filter acyclic) files names) given)
  (lambda (fail form f filter fs inst)
    (let ((forms (raw-forms f)) (path (extract f 4)))
      (if (and (null? inst) (not (null? forms))
               (string=? (head-name (car forms)) "module-parameters"))
          (begin (fail-at fail (string-append "`" path "` takes module parameters: import the "
                                              "macros of an instance of it, `(define name ((proj "
                                              "(load-module \"" path "\") arg …)))`")
                          form)
                 nil)
          (let* ((key (extract f 7)) (base (extract f 2))
                 ;; An error in the file, said in it, where the form starts.
                 (in-file (lambda ((m string) (x int) (y int))
                            (if (and (>= x base) (< x (+ base load-base)))
                                (let ((at (syn-start form)))
                                  (fail (in-loaded-as fs base path m x) at at))
                                (fail m x y))))
                 (ms (file-syntax forms))
                 (shown (names-shown (file-items forms) nil nil))
                 ;; An instance's macros by names of their own, and its uses'
                 ;; keys (`instance-prefix`), so that two instances' are apart.
                 (ikey (if (null? inst) key (string-append key "@" (symbol->string (car inst)))))
                 (prefix (if (null? inst)
                             (file-prefix key #t)
                             (instance-prefix (file-prefix key #t) (car inst))))
                 (internal (internal-names ikey (macro-names ms)))
                 (shared (if (null? inst)
                             (string->symbol (string-append "%shared:" key))
                             (car inst)))
                 (frame (frame-of forms))
                 (scope (tuple shared (extract shown 1) (extract shown 2) internal
                               (get standard-names) (extract frame 1) (extract frame 2)
                               (extract frame 3))))
            (define-file in-file forms scope filter fs ikey prefix (if (null? inst) 1 3)
                         (if (null? ms) form (extract (car ms) 1))))))))

;; A file's macros, of its forms `forms`, defined as the file means them
;; (`scope`): among themselves first, by their names in it, as its
;; templates name them, with the macros of the files it imports and those
;; its top-level uses make (`TODO.md` §287), each use expanded as a form of
;; its own, its key of the file's (`file-prefix`), where the file's items
;; are as its importer has them; then each by the name the importer has it
;; by, and each it gives (not hidden, nor of a hidden import) that `filter`
;; takes by its own name too (`Macros::define_file`). The macros it gives.
(define define-file
  (->* (fails syns-a scope (listof filter acyclic) files string string int syn) given)
  (lambda (fail forms scope filter fs key prefix kind first)
    (let ((program (get defined)) (program-marks (get marks)) (program-phase1 (phase1-forms-now))
          (program-env (def-env-is)) (keys (file-keys-begin! prefix)))
      (begin
        (set defined nil)
        (set marks nil)
        ;; The file's phase-1 forms its own, for its macros alone.
        (phase1-forms! nil)
        (def-env-now! (tuple kind (extract scope 1) (extract scope 2) (extract scope 4)
                            (extract scope 6) (extract scope 7) (extract scope 8)))
        (let* ((st (define-forms fail forms #f scope fs key (tuple (extract scope 4) nil nil)))
               (own (get defined)) (own-marks (get marks)))
          (begin
            (set defined program)
            (set marks program-marks)
            (phase1-forms! program-phase1)
            (def-env-now! program-env)
            (file-keys-end! keys)
            ;; Every macro of the file's by the name the importer has it by,
            ;; hidden or not, which those it gives may expand to.
            (set defined (append (internal-macros own) (get defined)))
            (set marks (append (internal-marks own-marks) (get marks)))
            (give-each fail (reverse-mades (extract st 2) nil) own own-marks (extract st 1) filter
                       first nil)))))))
;; What a file's forms defined so far: the name the importer has each of its
;; macros by, the macros it gives, each with whether it is hidden, the last
;; first, and its load definitions.
(define-type file-state (tupleof (listof (tupleof symbol symbol) acyclic) mades file-loads))
(define define-forms (->* (fails syns-a bool scope files string file-state) file-state)
  (lambda (fail xs h scope fs key st)
    (if (null? xs)
        st
        (let* ((x (car xs))
               (st2 (tuple (extract st 1) (extract st 2) (file-load-noted x (extract st 3)))))
          (define-forms fail (cdr xs) h scope fs key (define-form fail x h scope fs key st2))))))
(define define-form (->* (fails syn bool scope files string file-state) file-state)
  (lambda (fail x h scope fs key st)
    (let ((internal (extract st 1)) (made (extract st 2)) (ls (extract st 3)))
      (cond
        ((and (not h) (hide-form? x)) (define-forms fail (cdr (proper x)) #t scope fs key st))
        ;; The file's phase-1 forms, in force for its macros after them.
        ((for-syntax? x) (begin (for-syntax! fail x (key-dir key)) st))
        ((defines-syntax? x)
         (let ((ns (define-macro fail x (list (tuple (extract scope 1) (extract scope 2)
                                                    (extract scope 3) internal
                                                    (extract scope 5) (extract scope 6)
                                                    (extract scope 7) (extract scope 8))))))
           (begin (by-internal-each ns internal)
                  (tuple internal (onto-mades ns h made) ls))))
        ((imports-syntax? x)
         (let* ((items (proper x))
                (filter (if (= (len items) 3)
                            (the (listof filter acyclic) (list (name-filter fail (nth items 2))))
                            nil))
                (f (if (and (>= (len items) 2) (syn-symbol? (nth items 1)))
                       (file-of (syn-symbol (nth items 1)) ls fs)
                       nil)))
           (if (null? f)
               (begin (fail-at fail (cond ((not (and (>= (len items) 2)
                                                     (syn-symbol? (nth items 1))))
                                           import-usage)
                                          ((not (null? (instance-loaded (syn-symbol (nth items 1))
                                                                        ls)))
                                           (instance-in-file (syn-symbol (nth items 1))))
                                          (else (not-load (syn-symbol (nth items 1)))))
                               x)
                      st)
               (let ((g (taken-given (file-macros-of fail x (car f) filter fs nil) filter)))
                 (tuple (append g internal) (onto-mades (given-names g) h made) ls)))))
        ;; A use of a macro that makes definitions, which may make macros.
        ((let ((items (proper x)))
           (and (not (null? items)) (syn-symbol? (car items))
                (makes-top-defns? (syn-symbol (car items)))))
         (let* ((s (use-begin!))
                (ns (begin (form-begin! x) (expand-top fail x) (made-syntax-taken!)))
                (back (use-end! s))
                (more (internal-names key ns)))
           (begin (by-internal-each ns more)
                  (tuple (append more internal) (onto-mades ns h made) ls))))
        (else st)))))
(define taken-given (->* (given (listof filter acyclic)) given)
  (lambda (g filter)
    (cond ((null? g) nil)
          ((taken? (extract (car g) 1) filter) (cons (car g) (taken-given (cdr g) filter)))
          (else (taken-given (cdr g) filter)))))
(define onto-mades (->* (names bool mades) mades)
  (lambda (ns h made) (if (null? ns) made (onto-mades (cdr ns) h (cons (tuple (car ns) h) made)))))
(define reverse-mades (->* (mades mades) mades)
  (lambda (xs acc) (if (null? xs) acc (reverse-mades (cdr xs) (cons (car xs) acc)))))
;; Each of macros `ns` of the file's by the name the importer has it by too,
;; for the file's uses that expand to it.
(define by-internal-each (->* (names (listof (tupleof symbol symbol) acyclic)) unit)
  (lambda (ns internal)
    (if (null? ns)
        #u
        (let ((i (internal-of (car ns) internal)) (k (own-mark (car ns) (get marks)))
              (m (macro-of (car ns) (get defined))))
          (begin
            (cond ((null? i) #u)
                  ((> k 0) (set marks (cons (tuple (car i) k) (get marks))))
                  ((not (null? m))
                   (begin (set defined (cons (tuple (car i) (car m)) (get defined)))
                          ;; A procedural one's transformer by that name too
                          ;; (Heist's report, 2026-11-18).
                          (procedural-as! (car ns) (car i))))
                  (else #u))
            (by-internal-each (cdr ns) internal))))))
;; Of a file's macros, `own`, those by the name the importer has them by.
(define internal-name? (->* (symbol) bool)
  (lambda (n)
    (let ((s (symbol->string n)))
      (and (> (string-length s) 8) (string=? (substring s 0 8) "%syntax:")))))
(define internal-macros (->* (macro-env) macro-env)
  (lambda (own)
    (cond ((null? own) nil)
          ((internal-name? (extract (car own) 1)) (cons (car own) (internal-macros (cdr own))))
          (else (internal-macros (cdr own))))))
(define internal-marks (->* (marked) marked)
  (lambda (ms)
    (cond ((null? ms) nil)
          ((internal-name? (extract (car ms) 1)) (cons (car ms) (internal-marks (cdr ms))))
          (else (internal-marks (cdr ms))))))
(define give-each
  (->* (fails mades macro-env marked (listof (tupleof symbol symbol) acyclic)
        (listof filter acyclic) syn names)
       given)
  (lambda (fail made own own-marks internal filter first seen)
    (if (null? made)
        nil
        (let* ((n (extract (car made) 1))
               (twice (if (name-in? n seen)
                          (fail-at fail (string-append "`" (symbol->string n) "` is a macro this "
                                                       "file gives twice")
                                   first)
                          #u))
               (one (if (extract (car made) 2) nil (give-one fail n own own-marks internal filter
                                                             first))))
          (append one (give-each fail (cdr made) own own-marks internal filter first
                                 (cons n seen)))))))
;; Macro `n`, which the file gives, by its own name if `filter` takes it:
;; with the name the importer has it by, in a list of one.
(define give-one
  (->* (fails symbol macro-env marked (listof (tupleof symbol symbol) acyclic)
        (listof filter acyclic) syn)
       given)
  (lambda (fail n own own-marks internal filter first)
    (let ((k (own-mark n own-marks)))
      (begin
        (if (taken? n filter)
            (if (> k 0)
                ;; A trailmark of the file's: bound as its macros are.
                (if (or (macro? n) (> (own-mark n (get marks)) 0))
                    (fail-at fail (string-append "`" (symbol->string n) "` is defined already: "
                                                 "a file's trailmark may not be defined again")
                             first)
                    (set marks (cons (tuple n k) (get marks))))
                (if (macro? n)
                    (fail-at fail (string-append "`" (symbol->string n) "` is a macro defined "
                                                 "already: a file's may not be defined again")
                             first)
                    (set defined (cons (tuple n (car (macro-of n own))) (get defined)))))
            #u)
        (list (tuple n (car (internal-of n internal))))))))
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
;; `macros.rs`'s `module_syntax_defined`): each defined twice, `%syntax:mK.in:x` for its items, its
;; names as written there (kind 5), and `%syntax:mK:x` for what opens the module, its values
;; reached through `name` (kind 4). The form, each `define-syntax` made its names' `(%module-syntax
;; name made)`, binding none; the name each has inside; and outside (none of a hidden one's): in a
;; list of one, none if the form is no such definition.
(define-type module-syntax (tupleof syn pairs pairs))
(define-type found-syntax (listof (tupleof syn bool) acyclic))
(define module-syntax-defined! (->* (fails syn) (listof module-syntax acyclic))
  (lambda (fail form)
    (let ((items (proper form)))
      (if (not (and (= (len items) 3) (string=? (head-name form) "define")
                    (syn-symbol? (nth items 1)) (string=? (head-name (nth items 2)) "module")))
          nil
          (let ((found (syntax-items (cdr (proper (nth items 2))) #f)))
            (cond ((null? found) nil)
                  ((not (= (extract (def-env-is) 1) 0))
                   (begin (fail-at fail (string-append "a `module`'s `define-syntax` in a module "
                                                       "file's item: not yet, only in a program's "
                                                       "top-level `(define name (module …))`")
                                   (extract (car found) 1))
                          nil))
                  (else (list (module-macros-defined! fail form found)))))))))
(define module-macros-defined! (->* (fails syn found-syntax) module-syntax)
  (lambda (fail form found)
    (let* ((items (proper form)) (m (nth items 2)) (mitems (cdr (proper m)))
           (ns (item-names-of mitems #f (tuple (the names nil) (the names nil) (the names nil))))
           (key (string-append "%syntax:m" (get form-key)))
           (ins (internal-pairs found (string-append key ".in:")))
           (outs (internal-pairs found (string-append key ":")))
           (h-in (tuple 5 'module (extract ns 1) (the pairs nil) '- (the names nil)
                        (the names nil)))
           (h-out (tuple 4 (syn-symbol (nth items 1)) (extract ns 2) (the pairs nil) '-
                         (names-but (extract ns 1) (extract ns 2)) (extract ns 3)))
           (before (get defined)) (marks-before (get marks)) (env (def-env-is))
           (made (prompt parse-tag
                         (begin (module-macros-each! fail found ins outs h-in h-out (extract ns 1))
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
        (tuple (mk-list (list (car items) (nth items 1)
                              (mk-list (cons (car (proper m)) (items-marked mitems ins))
                                       (syn-start m) (syn-end m)))
                        (syn-start form) (syn-end form))
               ins (shown-pairs found outs))))))
;; Each item of `found`'s macros defined, both ways, in order; the earlier
;; by their own names too, for the templates after them.
(define module-macros-each! (->* (fails found-syntax pairs pairs def-env def-env names) unit)
  (lambda (fail found ins outs h-in h-out values)
    (if (null? found)
        #u
        (let* ((x (extract (car found) 1)) (ns (syntax-names x)))
          (begin
            (cond ((not (null? (procedural-form x)))
                   (fail-at fail (string-append "`" (symbol->string (car ns)) "`: a `module`'s "
                                                "procedural macro, not yet")
                            x))
                  ((not (null? (names-in ns values)))
                   (fail-at fail (string-append "`" (symbol->string (car (names-in ns values)))
                                                "` is defined twice in this module, as a value "
                                                "and as a macro")
                            x))
                  ((alias-form? x) (module-alias-checked fail x (car ns) ins values))
                  (else #u))
            (if (or (alias-form? x) (not (null? (trailmark-form x)))
                    (not (null? (syntax-type-form x))))
                (module-one-defined! fail x (car ns) ins outs h-in)
                (module-rules-defined! fail x ns ins outs h-in h-out))
            (module-macros-each! fail (cdr found) ins outs h-in h-out values))))))
;; A `syntax-rules` item's macros, `ns`, defined both ways.
(define module-rules-defined! (->* (fails syn names pairs pairs def-env def-env) unit)
  (lambda (fail x ns ins outs h-in h-out)
    (begin
      (def-env-now! h-out) (set module-internal outs)
      (let ((out (begin (define-macro fail x nil) (macros-named ns))))
        (begin
          (def-env-now! h-in) (set module-internal ins)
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
    (let* ((o (alias-target x)) (old (symbol->string o)) (i (internal-of o ins)))
      (cond ((name-in? o values)
             (fail-at fail (string-append "`" old "` is a value of this module, which no macro's "
                                          "name stands for")
                      x))
            ((and (not (null? i)) (null? (macro-of (car i) (get defined)))
                  (= (own-mark (car i) (get marks)) 0))
             (fail-at fail (string-append "`" (symbol->string n) "`: `" old "` is a macro of this "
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
        (cons (tuple (car ns) (string->symbol (string-append prefix (symbol->string (car ns)))))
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
;; Module items `xs`, each `define-syntax` made its names' `(%module-syntax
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
        (cons (mk-list (list (mk-symbol "%module-syntax" a b)
                             (mk-symbol (symbol->string (car ns)) a b)
                             (mk-symbol (symbol->string (car (internal-of (car ns) ps))) a b))
                       a b)
              (marks-made (cdr ns) ps a b)))))
;; `out`, a form `module-syntax-defined!` made, expanded: each `(%module-syntax name inside)` made
;; `(%module-syntax name made)`, `outs` the names what opens the module has them by, which its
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
          (cond ((string=? h "%module-syntax")
                 (let* ((l (proper x)) (o (internal-of (syn-symbol (nth l 1)) outs)))
                   (if (null? o)
                       rest
                       (cons (mk-list (list (car l) (nth l 1)
                                            (mk-symbol (symbol->string (car o)) (syn-start x)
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
(define-type item-names (tupleof names names names))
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
                       ((string=? h "define-datatype")
                        (if (null? rest) nil (named-each (cdr rest))))
                       (else nil)))
           (descs (if (and (not (null? rest))
                           (or (string=? h "define-type") (string=? h "define-effect")
                               (string=? h "define-generative") (string=? h "define-convention")
                               (string=? h "define-datatype")))
                      (named-each (list (car rest)))
                      nil)))
      (if (string=? h "hide")
          (item-names-of rest #t out)
          (tuple (append vals (extract out 1))
                 (if hidden (extract out 2) (append vals (extract out 2)))
                 (append descs (extract out 3)))))))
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
                 (written-each (get module-made) (extract (car ms) 3)))))))
(define module-made (ref syns-a rs) (new nil))
(define written-each (->* (syns-a pairs) syns-a)
  (lambda (xs outs)
    (if (null? xs) nil (cons (module-syntax-written (car xs) outs) (written-each (cdr xs) outs)))))
;; Whether a top-level module gives macros (`module-macro-names`).
(define module-macros? (->* () bool) (lambda () (not (null? (get module-macro-names)))))
