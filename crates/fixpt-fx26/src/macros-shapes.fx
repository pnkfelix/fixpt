;;; Binding shapes written, in FX-26 (`docs/research/binding-shapes.md`,
;;; step 2; `macros/shapes.rs`'s `Macros::shaped`): each form that opens a
;;; module, with what the module was relied on for, as `macros-shaper.fx`
;;; finds it; each loaded file's shape found first. Part of the expander:
;;; loaded by `parser-top.fx`, and loading `macros-hygiene.fx`.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define hygiene-module ((proj (load-module "fx26:macros-hygiene.fx") rs re rm rc rp)))
(import hygiene-module aliases-resolved syn-span)
(define shaper-module (with hygiene-module shaper-module))
(define walk-module (with shaper-module walk-module))
(define fresh-module (with hygiene-module fresh-module))
(import fresh-module tag-char? module-named module-root)
(define scopes-module (with walk-module scopes-module))
(define align-module (with scopes-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted (type syn))
(import parser-module parse-tag p-ok p-err syn-symbol? syn-symbol syn-name mk-symbol mk-list len nth
        syn-string? syn-string syn-datums syn-start syn-end syn-expansion
        (type syns-a names presult loaded-file loaded-files) (effect parses))
(import types-module proper-items fail-at name-in? (type fails addr atms))
(import align-module node-export node-imports node-syn node-kids node-path nnodes program-walk
        lv-rib lv-shape
        k-binder k-ref k-form atm-lit lv-earlier def-env-top
        env-any-shape? env-lookup binder-name
        (type levels found def-env def-envs env))
(import walk-module walked pfail-walk walked-out show-renamed falses addr=? unshaped unshaped-items)
(define nodes-module (with align-module nodes-module))
(import nodes-module given-places given-on known-at? gives-at? (type given))
(import shaper-module asked-of binder-shape elem exp-shape exported file-given-at file-key
        file-shape-keyed file-shapes files-given form-node? head-of head-is? head-sym no-head
        inputs-at input-key?
        load-input-at? members-onto member-shape
        name-in-list? resolve result-of sh-fun sh-fun-of sh-module shaper-begin! shapes-reset!
        shaping-top top-descs top-vals names-with names-onto names-empty? nm-leaf nm-node
        globals-given! binder-named global-vals names-find gives?
        (type asked file-shape shapes members macro-members name-tree))

;;; ------------------------------------------------------------ a form's shapes written

;; Form `form`, a program's after expansion (a top-level form if `top`; or,
;; a file's items, a `module` of them): each `with`, `extend` and `include`
;; in it with what its module was relied on for written in, `#:relied
;; ((value …) (description …))`, the names asked of it that it gives, or
;; `#:relied #f` where its shape was not known where asked
;; (`binding-shapes.md`, step 2; `Macros::shaped`); and, at the top level,
;; what its definitions bind kept for the forms after it. Its own shape, as
;; an expression's, in the second.
(define shaped (->* (fails syn bool) (tupleof syn shapes))
  (lambda (fail form top)
    (let* ((w (walked fail form top)) (root (extract w 1)) (found (extract w 2)))
      (begin
        (set shaping-top top)
        (shaper-begin! root found)
        (asked-all fail found)
        (let ((written (writings 0 (get nnodes) nil)))
          (if top
              (begin (defined-kept fail root form) (tuple (with-written form written) nil))
              (tuple (with-written form written) (exp-shape fail root))))))))
;; What each module form `x` opens gives, by its expression's place, where
;; the program wrote it and its shape is known (`given-places`,
;; `macros-words.fx`; `Aligner::modules_given`, `TODO.md` §341, 5): read
;; where a list's head is, from here on (`given-on`). None where `x` does
;; not walk.
(define modules-given! (->* (syn) unit)
  (lambda (x)
    (begin
      (set given-on #f)
      (set given-places nil)
      (files-shaped! x)
      (prompt parse-tag
              (let ((w (walked pfail-walk (unshaped x) #t)))
                (begin (set shaping-top #t) (shaper-begin! (extract w 1) (extract w 2))
                       (set given-places (given-each pfail-walk 0 (get nnodes) nil))
                       (p-ok nil)))
              (lambda ((r presult)) r))
      (set program-walk #f)
      (set given-on #t))))
(define given-each (->* (fails int int given) given)
  (lambda (fail k n out)
    (if (= k n)
        out
        (given-each fail (+ k 1) n
          (let ((s (node-syn k)) (m (elem k 1)))
            (if (and (form-node? k) (opens? s) (not (toplevel-or-fx? s)) (>= m 0)
                     (= (syn-expansion (node-syn m)) 0))
                (let ((sh (exp-shape fail m)))
                  (if (null? sh)
                      out
                      (tagcase (car sh)
                        (sh-module (vs ds ms)
                          (cons (tuple (syn-start (node-syn m)) (syn-end (node-syn m))
                                       (member-names vs) ms (member-names ds) (member-kinds ds))
                                out))
                        (else y out))))
                out))))))
(define member-names (->* (members) names)
  (lambda (ms) (if (null? ms) nil (cons (extract (car ms) 1) (member-names (cdr ms))))))
;; The kinds of descriptions `ms`, those known (`macros-tree.fx`'s `binder-kind`).
(define member-kinds (->* (members) syns-a)
  (lambda (ms) (if (null? ms) nil (append (extract (car ms) 3) (member-kinds (cdr ms))))))
;; What each module opened around a `module` that defines macros gives, its shape known, read
;; from `ps`, the form with its modules probed (`macros-modules.fx`'s `modules-probed`), in a list
;; of one, before their macros are defined, which read it (the expander's `given-places`, which
;; `given-taken!` sets): so a name it gives is bound around the module (`macros.rs`'s
;; `modules_syntax_nested`). Not read where a head is.
(define probe-given! (->* (syns-a) given)
  (lambda (ps)
    (if (null? ps) nil (begin (modules-given! (car ps)) (set given-on #f) (get given-places)))))
;; Every reference that reaches a module's names asks the module.
(define asked-all (->* (fails found) unit)
  (lambda (fail fs)
    (if (null? fs)
        #u
        (begin
          (let ((at (extract (car fs) 1)))
            (tagcase (node-kids at)
              (k-ref (n d free)
                (if (env-any-shape? (extract (car fs) 2)) (begin (resolve fail at n d) #u) #u))
              (else y #u)))
          (asked-all fail (cdr fs))))))
;; What to write into each form that opens a module, by its path: what its
;; module was asked, or none (`#f`) where its shape was not known.
(define-type writing (tupleof addr (listof syn acyclic)))
(define writings (->* (int int (listof writing acyclic)) (listof writing acyclic))
  (lambda (k n out)
    (if (= k n)
        out
        (writings (+ k 1) n
          (let ((s (node-syn k)))
            (if (and (form-node? k) (opens? s) (null? (writing-at (node-path k) out))
                     (not (toplevel-or-fx? s)) (>= (elem k 1) 0))
                (let ((a (asked-of (elem k 1))))
                  (cons (tuple (node-path k) (if (extract a 2) nil (list (asked-written a s))))
                        out))
                out))))))
(define opens? (->* (syn) bool)
  (lambda (s)
    (or (head-is? s 'with) (head-is? s 'extend) (head-is? s 'include)
        (head-is? s 'import-with-syntax))))
(define toplevel-or-fx? (->* (syn) bool)
  (lambda (s)
    (let ((items (proper-items s)))
      (and (> (len items) 1) (syn-symbol? (nth items 1))
           (or (string=? (syn-name (nth items 1)) "#%fx")
               (string=? (syn-name (nth items 1)) "#%toplevel"))))))
(define writing-at (->* (addr (listof writing acyclic)) (listof writing acyclic))
  (lambda (p ws)
    (cond ((null? ws) nil)
          ((addr=? p (extract (car ws) 1)) (list (car ws)))
          (else (writing-at p (cdr ws))))))
(define asked-written (->* (asked syn) syn)
  (lambda (a s)
    (let ((ab (syn-span s)))
      (mk-list (list (mk-list (given-names (extract a 1) #f (extract ab 1) (extract ab 2))
                              (extract ab 1) (extract ab 2))
                     (mk-list (given-names (extract a 1) #t (extract ab 1) (extract ab 2))
                              (extract ab 1) (extract ab 2)))
               (extract ab 1) (extract ab 2)))))
(define given-names (->* ((listof (tupleof symbol bool bool) acyclic) bool int int) syns-a)
  (lambda (xs d a b)
    (cond ((null? xs) nil)
          ((and (eq? d (extract (car xs) 2)) (extract (car xs) 3))
           (cons (mk-symbol (symbol->string (extract (car xs) 1)) a b)
                 (given-names (cdr xs) d a b)))
          (else (given-names (cdr xs) d a b)))))
;; `s` with each of `ws` written into the form at its path, after its
;; first operand.
(define with-written (->* (syn (listof writing acyclic)) syn)
  (lambda (s ws) (written-under s (writings-from-top ws))))
;; `ws`, each its path outermost step first: what is left of it below a
;; node, as a walk down from the top takes its steps (`written-under`).
(define writings-from-top (->* ((listof writing acyclic)) (listof writing acyclic))
  (lambda (ws)
    (if (null? ws)
        nil
        (cons (tuple (the addr (reverse (extract (car ws) 1))) (extract (car ws) 2))
              (writings-from-top (cdr ws))))))
;; `s` with each of `ws`, under it by the steps left of each, written:
;; itself where none is. Each step of each path taken once, at its list
;; (`written-items`), so that a long list costs no more than its length.
(define written-under (->* (syn (listof writing acyclic)) syn)
  (lambda (s ws)
    (if (null? ws)
        s
        (tagcase s
          (lst (items d a b x)
            (let ((items2 (written-items items ws (written-here s ws) 0 a b)))
              (lst items2 (syn-datums items2) a b x)))
          (dotted (items tail d a b x)
            (let ((items2 (written-items items ws (written-here s ws) 0 a b)))
              (dotted items2 (written-under tail (steps-taken ws (len items))) (syn-datums items2)
                      a b x)))
          (else y s)))))
;; Those of `ws` whose next step is `step`, past it.
(define step-taken (->* ((listof writing acyclic) bool) (listof writing acyclic))
  (lambda (ws step)
    (cond ((null? ws) nil)
          ((let ((p (extract (car ws) 1))) (and (not (null? p)) (eq? (car p) step)))
           (cons (tuple (cdr (extract (car ws) 1)) (extract (car ws) 2))
                 (step-taken (cdr ws) step)))
          (else (step-taken (cdr ws) step)))))
;; Those of `ws` past `k` cdrs: a dotted list's tail's.
(define steps-taken (->* ((listof writing acyclic) int) (listof writing acyclic))
  (lambda (ws k) (if (= k 0) ws (steps-taken (step-taken ws #f) (- k 1)))))
;; What to write into list `s`, in a list of one, if it is a form that
;; opens a module and one of `ws` is at it, no step left.
(define written-here (->* (syn (listof writing acyclic)) (listof (listof syn acyclic) acyclic))
  (lambda (s ws)
    (if (opens? s)
        (let ((w (writing-at nil ws))) (if (null? w) nil (list (extract (car w) 2))))
        nil)))
;; List items `items`, from the `k`th, each with those of `ws` under it
;; written (its first step `#t`, after `k` cdrs taken), the record `here`
;; after the first operand.
(define written-items
  (->* (syns-a (listof writing acyclic) (listof (listof syn acyclic) acyclic) int int int)
       syns-a)
  (lambda (items ws here k a b)
    (let ((record (if (null? here)
                      (the syns-a nil)
                      (list (atom (symbol->keyword 'relied) a b 0)
                            (if (null? (car here)) (mk-symbol "#f" a b) (car (car here)))))))
      (cond ((null? items) (if (= k 2) record nil))
            ((and (= k 2) (not (null? here)))
             (append record (written-items items ws nil k a b)))
            (else (cons (written-under (car items) (step-taken ws #t))
                        (written-items (cdr items) (step-taken ws #f) here (+ k 1) a b)))))))
;; What the top level's definitions in `form` bind, kept for the forms
;; after it.
(define defined-kept (->* (fails int syn) unit)
  (lambda (fail root form)
    (tagcase (node-kids root)
      (k-form (x)
        (let ((ex (node-export x)))
          (if (null? ex) #u (defined-onto fail (exported fail ex form)))))
      (else y #u))))
(define defined-onto (->* (fails levels) unit)
  (lambda (fail ls)
    (if (null? ls)
        #u
        (begin
          (tagcase (car ls)
            (lv-rib (as) (defined-atoms fail as))
            (lv-shape (m)
              (let ((s (exp-shape fail m)))
                (if (null? s)
                    #u
                    (tagcase (car s)
                      (sh-module (vs ds ms) (begin (set top-vals (names-onto vs (get top-vals)))
                                                (set top-descs (names-onto ds (get top-descs)))))
                      (else y #u)))))
            (else y #u))
          (defined-onto fail (cdr ls))))))
(define defined-atoms (->* (fails atms) unit)
  (lambda (fail as)
    (if (null? as)
        #u
        (begin
          (tagcase (car as)
            (atm-lit (b d)
              (tagcase (node-kids b)
                (k-binder (n e)
                  (let ((s (binder-shape fail b)))
                    (if d (set top-descs (names-with (get top-descs) n s))
                        (set top-vals (names-with (get top-vals) n s)))))
                (else y #u)))
            (else y #u))
          (defined-atoms fail (cdr as))))))

;; Each of `forms`, a program's top-level forms after expansion, with what
;; each module it opens was relied on for written in (`shaped`), written:
;; for `tests/scopes.rs`, which holds the two expanders' records to one
;; another; the files read for its loads `fs`.
(define shaped-forms (->* (syns-a loaded-files) (listof string acyclic))
  (lambda (forms fs) (begin (shapes-reset! fs) (shaped-each forms))))
(define shaped-each (->* (syns-a) (listof string acyclic))
  (lambda (forms)
    (if (null? forms)
        nil
        (cons (show-renamed (top-shaped (car forms))) (shaped-each (cdr forms))))))

;;; ------------------------------------------------------------ files' shapes

;; Each file a load in `s` reads, its shape found and kept, those it loads
;; first (`Checker::file_shapes_for`): as its forms are given, before
;; expansion, as the Rust checker reads them.
(define files-shaped! (->* (syn) unit)
  (lambda (s) (loads-shaped! (loads-in s nil))))
(define loads-shaped! (->* ((listof (tupleof int bool) acyclic)) unit)
  (lambda (ls)
    (if (null? ls)
        #u
        (begin
          (let ((f (file-given-at (extract (car ls) 1) (get files-given))))
            (if (null? f) #u (file-shaped! (car f) (extract (car ls) 2))))
          (loads-shaped! (cdr ls))))))
;; Each load in `s`, where it starts and whether it is an input's, onto
;; `out`.
(define loads-in (->* (syn (listof (tupleof int bool) acyclic)) (listof (tupleof int bool) acyclic))
  (lambda (s out)
    (tagcase s
      (lst (items d a b x)
        (let* ((h (head-sym s))
               ;; A hidden global's definition, `(%loaded "key" "path")`
               ;; (`parse-loaded`), an input's if its key says so.
               (hoisted (and (symbol=? h '%loaded) (> (len items) 1) (syn-string? (nth items 1))))
               (input (or (symbol=? h 'load-input) (symbol=? h 'load-input-moduleof)
                          (and hoisted (input-key? (syn-string (nth items 1))))))
               (load (or hoisted
                         (and (or input (symbol=? h 'load-module) (symbol=? h 'load-moduleof))
                              (> (len items) 1) (syn-string? (nth items 1)))))
               (out2 (if load
                         (begin (if input (set inputs-at (cons a (get inputs-at))) #u)
                                (append out (list (tuple a input))))
                         out)))
          (loads-in-each items out2)))
      (dotted (items t d a b x) (loads-in t (loads-in-each items out)))
      (else y out))))
(define loads-in-each
        (->* (syns-a (listof (tupleof int bool) acyclic)) (listof (tupleof int bool) acyclic))
  (lambda (xs out) (if (null? xs) out (loads-in-each (cdr xs) (loads-in (car xs) out)))))
;; File `f`'s shape, loaded as an input's if `input?`, found and kept, if
;; it was not: none while it is found, so that a cycle finds none; none if
;; it was not read, or is read from its `.fasl`, or does not walk.
(define file-shaped! (->* (loaded-file bool) unit)
  (lambda (f input?)
    (let ((key (file-key f input?)))
      (if (not (null? (file-shape-keyed key (get file-shapes))))
          #u
          (begin
            (set file-shapes (cons (tuple key (the shapes nil) (the shapes nil) (extract f 5))
                                   (get file-shapes)))
            (cond ((<= (extract f 2) 0)
                   ;; A file a form before made, read too where a file that
                   ;; loads it imports a file's macros (`syn.rs`'s
                   ;; `supply_loaded_in`): as that reading is.
                   (let ((g (file-read-keyed (extract f 7) (get files-given))))
                     (if (null? g)
                         #u
                         (begin
                           (loads-shaped! (loads-in-each (extract (car g) 5) nil))
                           (file-kept! key (extract (car g) 5) input?)))))
                  ((extract f 8) (fasl-kept! key (extract f 5) input?))
                  (else
                   (begin
                     (loads-shaped! (loads-in-each (extract f 5) nil))
                     (file-kept! key (extract f 5) input?)))))))))
;; The file of key `key` read, in `fs`: in a list of one.
(define file-read-keyed (->* (string loaded-files) loaded-files)
  (lambda (key fs)
    (cond ((null? fs) nil)
          ((and (string=? (extract (car fs) 7) key) (> (extract (car fs) 2) 0))
           (the loaded-files (list (car fs))))
          (else (file-read-keyed key (cdr fs))))))
;; A file read from its `.fasl`, its forms the one expression the Rust
;; checker read it as (`(the T %fasl-value)`; a file of parameters', a
;; function of them; an input's, a module of the item `input`): its shape
;; that expression's (an input's, its `input`'s); its module's, what a
;; function makes.
(define fasl-kept! (->* (string syns-a bool) unit)
  (lambda (key forms input?)
    (if (or (null? forms) (not (null? (cdr forms))))
        #u
        (let* ((form (unshaped (car forms)))
               (r (prompt parse-tag
                          (begin (set file-out (shaped pfail-walk form #f)) (p-ok nil))
                          (lambda ((r presult)) r)))
               (ok (begin (set program-walk #f) (tagcase r (p-err (why a b) #f) (else y #t))))
               (whole (if ok (extract (get file-out) 2) nil))
               (m (if input? (member-shape whole 'input #f) whole))
               (fun (and (not (null? m)) (tagcase (car m) (sh-fun (ps r) #t) (else y #f)))))
          (set file-shapes
               (file-shape-replaced key (tuple key m (if fun (result-of m) m) forms)
                                    (get file-shapes)))))))
;; Shape `m` with macro members `ms`, if it is a module's.
(define with-macros (->* (shapes macro-members) shapes)
  (lambda (m ms)
    (if (or (null? m) (null? ms))
        m
        (tagcase (car m) (sh-module (vs ds x) (list (sh-module vs ds ms))) (else y m)))))
;; The macros the module of a file of forms `xs`, of key `key`, gives: each
;; shown `define-syntax`'s and `define-syntax-rec`'s name, with the name the
;; expander has it by, `%syntax:key:name` (`TODO.md` §341, 5, C); a shape's,
;; `(define-syntax s (modnames …))`, none (`Checker::file_macros_shaped`).
(define file-macro-members (->* (string syns-a) macro-members)
  (lambda (key xs)
    (if (null? xs)
        nil
        (let* ((x (car xs)) (h (head-of x)) (items (proper-items x))
               (ns (cond ((and (string=? h "define-syntax") (>= (len items) 3)
                               (syn-symbol? (nth items 1))
                               (not (string=? (head-of (nth items (- (len items) 1))) "modnames")))
                          (list (syn-symbol (nth items 1))))
                         ((string=? h "define-syntax-rec") (rec-heads (cdr items)))
                         (else nil))))
          (append (internal-members key ns) (file-macro-members key (cdr xs)))))))
(define rec-heads (->* (syns-a) names)
  (lambda (ms)
    (cond ((null? ms) nil)
          ((let ((p (proper-items (car ms)))) (and (not (null? p)) (syn-symbol? (car p))))
           (cons (syn-symbol (car (proper-items (car ms)))) (rec-heads (cdr ms))))
          (else (rec-heads (cdr ms))))))
(define internal-members (->* (string names) macro-members)
  (lambda (key ns)
    (if (null? ns)
        nil
        (cons (tuple (car ns) (string->symbol (string-append "%syntax:" key ":"
                                                             (symbol->string (car ns)))))
              (internal-members key (cdr ns))))))
(define file-kept! (->* (string syns-a bool) unit)
  (lambda (key forms0 input?)
   (let ((forms (sealed-items (unshaped-items forms0))))
    (let* ((params (and (not (null? forms)) (string=? (head-of (car forms)) "module-parameters")))
           (wrapped (not (and input? (not params))))
           (form (cond ((null? forms) nil)
                       (wrapped
                        (let* ((ab (syn-span (car forms))) (a (extract ab 1)) (b (extract ab 2)))
                          (list (mk-list (cons (mk-symbol "module" a b) forms) a b))))
                       ((null? (cdr forms)) (list (car forms)))
                       (else nil))))
      (if (null? form)
          #u
          (let* ((r (prompt parse-tag
                            (begin (set file-out (shaped pfail-walk (car form) #f)) (p-ok nil))
                            (lambda ((r presult)) r)))
                 (ok (begin (set program-walk #f) (tagcase r (p-err (why a b) #f) (else y #t))))
                 (m (if ok (extract (get file-out) 2) nil))
                 (written (if ok (extract (get file-out) 1) (car form)))
                 (vm (cond (params (tuple (sh-fun-of nil m) m))
                           ((and input? (not (null? m))
                                 (tagcase (car m) (sh-fun (ps r) #t) (else y #f)))
                            (tuple m (result-of m)))
                           (input? (tuple m m))
                           ;; Its macros, members of what `load-module` makes,
                           ;; not of what `load-moduleof` describes.
                           (else (tuple (with-macros m (file-macro-members key forms)) m)))))
            (set file-shapes
                 (file-shape-replaced key (tuple key (extract vm 1) (extract vm 2)
                                                 (if wrapped (cdr (proper-items written))
                                                     (list written)))
                                      (get file-shapes)))))))))
(define file-out (ref (tupleof syn shapes) rs) (new (tuple (mk-symbol "-" 0 0) (the shapes nil))))
(define file-shape-replaced
  (->* (string file-shape (listof file-shape acyclic)) (listof file-shape acyclic))
  (lambda (key x fs)
    (cond ((null? fs) nil)
          ((string=? key (extract (car fs) 1)) (cons x (cdr fs)))
          (else (cons (car fs) (file-shape-replaced key x (cdr fs)))))))
;; File `f`'s forms, loaded as an input's if `input?`, with what each
;; module they open was relied on for written in: its shape found first, if
;; it was not.
(define file-forms-written (->* (loaded-file bool) syns-a)
  (lambda (f input?)
    (begin
      (file-shaped! f input?)
      (let ((s (file-shape-keyed (file-key f input?) (get file-shapes))))
        (if (null? s) (extract f 5) (extract (car s) 4))))))
;; Top-level form `x`, after expansion, with what each module it opens was
;; relied on for written in, the files it loads shaped first; as it is if
;; it does not walk, for the checkers to say why.
(define top-shaped (->* (syn) syn)
  (lambda (x0)
    (let ((x (unshaped x0)))
     (begin
      (files-shaped! x)
      (let ((r (prompt parse-tag
                       (begin (set file-out (shaped pfail-walk x #t)) (p-ok nil))
                       (lambda ((r presult)) r))))
        (begin
          (set program-walk #f)
          (tagcase r (p-err (why a b) x) (else y (extract (get file-out) 1)))))))))
;; Files `fs` (`parser-loads.fx`'s), each with its forms as its shape wrote
;; them, where it was shaped: what the parser reads of a load.
(define forms-written-in (->* (loaded-files) loaded-files)
  (lambda (fs)
    (if (null? fs)
        nil
        (cons (let* ((f (car fs))
                     (s (file-shape-keyed (file-key f (load-input-at? (extract f 1)))
                                          (get file-shapes))))
                (if (null? s)
                    f
                    (product (1 (extract f 1)) (2 (extract f 2)) (3 (extract f 3)) (4 (extract f 4))
                             (5 (extract (car s) 4)) (6 (extract f 6)) (7 (extract f 7))
                             (8 (extract f 8)))))
              (forms-written-in (cdr fs))))))
;; The top level's shapes by the reading state each form left, as the
;; expander keeps its macros (`macros-at!`, `macros-after!`); and the shapes
;; named (`named-shapes`).
(define-type named (listof (tupleof symbol syn) acyclic))
(define-type shapes-state (tupleof int name-tree name-tree named))
(define shapes-by-state (ref (listof shapes-state acyclic) rs) (new nil))
;; The top level's shapes as reading state `s` left them; the files read
;; for the forms to come, `fs`, none shaped yet: their forms are this
;; reading's, at its places, as the parser reads each file again.
(define shapes-at! (->* (int loaded-files) unit)
  (lambda (s fs)
    (let ((at (state-shapes s (get shapes-by-state))))
      (begin
        (set files-given fs)
        (set file-shapes nil)
        (set inputs-at nil)
        (if (null? at)
            (begin (set top-vals (nm-leaf)) (set top-descs (nm-leaf)) (set named-shapes nil))
            (begin (set top-vals (extract (car at) 2)) (set top-descs (extract (car at) 3))
                   (set named-shapes (extract (car at) 4))))))))
(define state-shapes (->* (int (listof shapes-state acyclic)) (listof shapes-state acyclic))
  (lambda (s xs)
    (cond ((null? xs) nil)
          ((= s (extract (car xs) 1)) (list (car xs)))
          (else (state-shapes s (cdr xs))))))
(define shapes-after! (->* (int) unit)
  (lambda (s)
    (if (and (names-empty? (get top-vals)) (names-empty? (get top-descs))
             (null? (get named-shapes)))
        #u
        (set shapes-by-state
             (cons (tuple s (get top-vals) (get top-descs) (get named-shapes))
                   (get shapes-by-state))))))
;; The shapes named by `define-syntax` (`(define-syntax s (modnames …))`,
;; `binding-shapes.md`), each its `modnames` form, by its name.
(define named-shapes (ref named rs) (new nil))
;; Whether `x` is `(define-syntax s (modnames …))`.
(define shape-definition? (->* (syn) bool)
  (lambda (x)
    (let ((items (proper-items x)))
      (and (= (len items) 3) (string=? (head-of x) "define-syntax") (syn-symbol? (nth items 1))
           (string=? (head-of (nth items 2)) "modnames")))))
;; `(define-syntax s (modnames …))`, `x`: the shape kept, by its name.
(define shape-defined! (->* (syn) unit)
  (lambda (x)
    (let ((items (proper-items x)))
      (set named-shapes (cons (tuple (syn-symbol (nth items 1)) (nth items 2))
                              (named-without (syn-symbol (nth items 1)) (get named-shapes)))))))
(define named-without (->* (symbol named) named)
  (lambda (n ns)
    (cond ((null? ns) nil)
          ((symbol=? n (extract (car ns) 1)) (named-without n (cdr ns)))
          (else (cons (car ns) (named-without n (cdr ns)))))))
(define shape-named (->* (symbol) (listof syn acyclic))
  (lambda (n) (named-shape-in n (get named-shapes))))
(define named-shape-in (->* (symbol named) (listof syn acyclic))
  (lambda (n ns)
    (cond ((null? ns) nil)
          ((symbol=? n (extract (car ns) 1)) (list (extract (car ns) 2)))
          (else (named-shape-in n (cdr ns))))))
;; Form `s` with each shape a name stands for written where a value supplies
;; its types, a `define`'s or `the`'s type, and each such `define` made
;; `(define x (the (modnames …) e))`, which the checkers seal there; outside
;; quotes. A shape used as a form's head, refused. As
;; `Macros::sealed_written`. Itself where nothing in it is written.
(define sealed-written (->* (fails syn) syn)
  (lambda (fail s)
    (tagcase s
      (lst (items d a b x)
        (let ((h (head-sym s)))
          (cond
            ((or (symbol=? h 'quote) (symbol=? h 'quasiquote) (symbol=? h '%datum)) s)
            ((and (not (symbol=? h no-head)) (not (null? (shape-named h))))
             (begin (fail (string-append "`" (symbol->string h) "` is a shape, not a macro: it is "
                                         "written as a `define`'s or `the`'s type")
                          a b)
                    s))
            (else
             (let* ((xs (sealed-each fail items))
                    (n (len xs))
                    (ys (cond ((and (symbol=? h 'define) (= n 4)
                                    (not (null? (shape-of (nth xs 2)))))
                               (list (car xs) (nth xs 1)
                                     (mk-list (list (mk-symbol "the" a b)
                                                    (car (shape-of (nth xs 2))) (nth xs 3))
                                              a b)))
                              ((and (symbol=? h 'the) (= n 3) (not (null? (shape-of (nth xs 1)))))
                               (list (car xs) (car (shape-of (nth xs 1))) (nth xs 2)))
                              (else xs))))
               (if (same-items? ys items) s (lst ys (syn-datums ys) a b x)))))))
      (dotted (items t d a b x)
        (let ((xs (sealed-each fail items)) (t2 (sealed-written fail t)))
          (if (and (same-items? xs items) (eq? t2 t)) s (dotted xs t2 (syn-datums xs) a b x))))
      (else y s))))
(define sealed-each (->* (fails syns-a) syns-a)
  (lambda (fail xs)
    (if (null? xs) nil (cons (sealed-written fail (car xs)) (sealed-each fail (cdr xs))))))
;; Whether `xs` are `ys`, each the same object.
(define same-items? (->* (syns-a syns-a) bool)
  (lambda (xs ys)
    (cond ((null? xs) (null? ys))
          ((null? ys) #f)
          (else (and (eq? (car xs) (car ys)) (same-items? (cdr xs) (cdr ys)))))))
;; The `modnames` form type `t` is: itself, or the shape its name names; in
;; a list of one, none if neither.
(define shape-of (->* (syn) (listof syn acyclic))
  (lambda (t)
    (cond ((syn-symbol? t) (shape-named (syn-symbol t)))
          ((string=? (head-of t) "modnames") (list t))
          (else nil))))
;; File forms `xs`, sealed (`sealed-written`); as they are if that fails.
(define sealed-items (->* (syns-a) syns-a)
  (lambda (xs)
    (let ((r (prompt parse-tag (begin (set sealed-out (sealed-each pfail-walk xs)) (p-ok nil))
                     (lambda ((r presult)) r))))
      (tagcase r (p-err (why a b) xs) (else y (get sealed-out))))))
(define sealed-out (ref syns-a rs) (new nil))
;; How many files have been shaped (or are being).
(define files-shaped (->* () int)
  (lambda () (shapes-count (get file-shapes) 0)))
(define shapes-count (->* ((listof file-shape acyclic) int) int)
  (lambda (fs n) (if (null? fs) n (shapes-count (cdr fs) (+ n 1)))))
;; Hidden global `n`, `%shared:key`, defined as its file's module: its
;; shape the file's, for the forms after (as the Rust checker finds it from
;; its type), whose own parses forget the files'.
;; Of tree `t`, onto `out`, the hidden globals of files loaded,
;; `%shared:key`: a module file's items read alone, their top level's own,
;; reach the files the program loaded through them (`load-shape`).
(define shared-only (->* (name-tree name-tree) name-tree)
  (lambda (t out)
    (tagcase t
      (nm-node (h n s l r)
        (shared-only r (shared-only l (if (shared-name? n) (names-with out n s) out))))
      (else y out))))
(define shared-name? (->* (symbol) bool)
  (lambda (n)
    (let ((s (symbol->string n)))
      (and (> (string-length s) 8) (string=? (substring s 0 8) "%shared:")))))
(define shared-shaped! (->* (symbol) unit)
  (lambda (n)
    (let* ((name (symbol->string n))
           (f (if (> (string-length name) 8)
                  (file-shape-keyed (substring name 8 (string-length name)) (get file-shapes))
                  nil)))
      (if (null? f) #u (set top-vals (names-with (get top-vals) n (extract (car f) 2)))))))

;; The macros the module a top-level `(include name)`, `x`, names gives, by the shapes of the forms
;; before (`Macros::module_macros_included`, `TODO.md` §341, 5, C).
(define include-macros (->* (syn) macro-members)
  (lambda (x)
    (let* ((l (proper-items x))
           (t (if (and (= (len l) 2) (syn-symbol? (nth l 1)))
                  (names-find (syn-symbol (nth l 1)) (get top-vals))
                  nil)))
      (if (or (null? t) (null? (extract (car t) 2)))
          nil
          (tagcase (car (extract (car t) 2)) (sh-module (vs ds ms) ms) (else y nil))))))
