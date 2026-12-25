;;; A program's walk, in FX-26 (`docs/research/binding-shapes.md`;
;;; `macros/shapes.rs`): a program's form after expansion aligned with the
;;; binding structure of the kernel's forms and `scope-forms`, and walked
;;; (`macros-align.fx`'s program mode, `macros-scopes.fx`'s `walk`), as the
;;; checkers will read it. Part of the expander: loaded by
;;; `macros-shaper.fx`, and loading an instance of `macros-scopes.fx` of its
;;; own, since a program's walk reads no macro's signature.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define scopes-module ((proj (load-module "fx26:macros-scopes.fx") rs re rm rc rp)))
(define align-module (with scopes-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types atom lst dotted vec (type syn))
(import parser-module parse-tag p-ok p-err syn-symbol? syn-symbol syn-name mk-symbol mk-list len
        syn-start syn-end syn-expansion
        nth syn-string? syn-datums (type syns-a names presult loaded-file loaded-files)
        (effect parses tree-builds))
(import types-module kind-of proper-items s-item s-expr syn-keyword? split reserved-sym?
        (type fails addr atm atms))
(import align-module align node-export node-imports node-syn node-core node-kids node-path nnodes
        nodes-reset! macro? addr-in?
        program-walk unplaced lv-rib lv-earlier lv-shape lv-cage k-binder k-ref k-form k-pair
        k-desc k-seq atm-lit
        env-empty env-lookup binder-name
        (type level levels found rooted env))
(import scopes-module walk evaluate program-scoped scoped-words-of rebuilt words-in names-among
        reserved-only syn-defined-names names-macro? standards-in bound-in?)
(define nodes-module (with align-module nodes-module))
(import nodes-module top-words scoped-kernel scoped-words-at scoped-clauses scoped-refused node-head
        clause-word module-bound? env-any-shape? name-in? given-on)

;;; ------------------------------------------------------------ a program's walk

;; Program `form`, after expansion, aligned and walked, its heads read by
;; their scopes (`program-scoped`): its root node, and what the walk found,
;; each binder and name referred to with its environment.
(define walked (->* (fails syn bool) (tupleof int found))
  (lambda (fail form top)
    (let ((r (program-scoped fail (if top (s-item) (s-expr)) form #f nil)))
      (tuple (extract r 1) (extract r 2)))))

;; Each of `forms`, a program's after expansion, its local value binders
;; renamed as the walk finds their scopes, written (`macros.rs`'s
;; `Macros::alpha_renamed`, for `tests/scopes.rs`, which holds the two walks
;; to one another): `walk: ` and why, where one does not walk.
(define walked-forms (->* (syns-a) (listof string acyclic))
  (lambda (forms) (begin (set walk-defined nil) (walked-each forms))))
;; Each form walked with the kernel's words those before it define bound
;; (`top-words`), as `Checker::alpha_renamed` walks them.
(define walk-defined (ref names rs) (new nil))
(define walked-each (->* (syns-a) (listof string acyclic))
  (lambda (forms)
    (if (null? forms)
        nil
        (let ((x (car forms)))
          (begin
            (set top-words (names-among (words-in x) (get walk-defined)))
            (set walk-defined (append (reserved-only (syn-defined-names x)) (get walk-defined)))
            (let ((one (walked-one x))) (cons one (walked-each (cdr forms)))))))))
(define walked-out (ref string rs) (new ""))
(define walked-one (->* (syn) string)
  (lambda (form)
    (let ((r (prompt parse-tag
                     (begin (set walked-out (show-renamed (alpha-renamed pfail-walk form)))
                            (p-ok nil))
                     (lambda ((r presult)) r))))
      (begin
        (set program-walk #f)
        (tagcase r
          (p-err (why a b) (string-append "walk: " why))
          (else y (get walked-out)))))))
(define pfail-walk (->* (string int int) void)
  (lambda (message a b) (abort-current-continuation parse-tag (p-err message a b))))

;; `s` without what was written into it of the modules it opens (`#:relied
;; …`), as it was expanded: what a walk reads, whatever a program wrote
;; (`macros/shapes.rs`'s `unshaped`). Itself if nothing was.
(define unshaped (->* (syn) syn)
  (lambda (s) (if (relied-in? s) (unshaped-in s) s)))
(define relied-in? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (or (relied-at-2? items) (any-relied? items)))
      (dotted (items t d a b x) (or (relied-at-2? items) (any-relied? items) (relied-in? t)))
      (else y #f))))
(define any-relied? (->* (syns-a) bool)
  (lambda (xs) (and (not (null? xs)) (or (relied-in? (car xs)) (any-relied? (cdr xs))))))
(define relied-at-2? (->* (syns-a) bool)
  (lambda (xs)
    (and (> (len xs) 2)
         (tagcase (nth xs 2)
           (atom (d a b x) (and (keyword? d) (symbol=? (keyword->symbol d) 'relied)))
           (else y #f)))))
(define unshaped-in (->* (syn) syn)
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (let ((xs (unshaped-items (if (relied-at-2? items) (cut-record items) items))))
          (lst xs (syn-datums xs) a b x)))
      (dotted (items t d a b x)
        (let ((xs (unshaped-items (if (relied-at-2? items) (cut-record items) items))))
          (dotted xs (unshaped t) (syn-datums xs) a b x)))
      (else y s))))
(define unshaped-items (->* (syns-a) syns-a)
  (lambda (xs) (if (null? xs) nil (cons (unshaped (car xs)) (unshaped-items (cdr xs))))))
;; `xs` without its third and fourth, a record's keyword and what follows.
(define cut-record (->* (syns-a) syns-a)
  (lambda (xs)
    (cons (car xs) (cons (nth xs 1) (if (> (len xs) 3) (cdr (cdr (cdr (cdr xs)))) nil)))))
;; `new`, what `kernel-heads-bare` made of `s` `unshaped`, with what `s`
;; writes of the modules it opens (`#:relied …`) written back, each at its
;; form's: found by walking the two alike, not by place, as the forms of one
;; expansion may share one (`shapes.rs`'s `relied_back`). The walk only puts
;; `%app` before a list's items, renames a head and writes a name as a list.
(define relied-back (->* (syn syn) syn)
  (lambda (s new)
    (tagcase s
      (lst (items d a b x) (relied-list items nil new))
      (dotted (items t d a b x) (relied-list items (list t) new))
      (else y new))))
(define relied-list (->* (syns-a syns-a syn) syn)
  (lambda (old ot new)
    (let* ((record (and (> (len old) 3) (relied-at-2? old)))
           (bare (if record (cut-record old) old))
           (items (items-of new)) (t (tail-of new))
           (app (and (= (len items) (+ (len bare) 1)) (syn-symbol? (car items))
                     (string=? (syn-name (car items)) "%app")))
           (rest (if app (cdr items) items)))
      (if (or (not (= (len rest) (len bare))) (null? items))
          new
          (let* ((xs (relied-zip bare rest))
                 (xs2 (if record
                          (cons (car xs) (cons (nth xs 1) (cons (nth old 2)
                                                                (cons (nth old 3) (cdr (cdr xs))))))
                          xs)))
            (rebuilt new (if app (cons (car items) xs2) xs2)
                     (if (or (null? ot) (null? t)) t (list (relied-back (car ot) (car t))))))))))
;; A list's items, and its tail (none, or one); none of what is no list.
(define items-of (->* (syn) syns-a)
  (lambda (s)
    (tagcase s (lst (items d a b x) items) (dotted (items t d a b x) items) (else y nil))))
(define tail-of (->* (syn) syns-a)
  (lambda (s) (tagcase s (dotted (items t d a b x) (list t)) (else y nil))))
(define relied-zip (->* (syns-a syns-a) syns-a)
  (lambda (os ns)
    (if (null? os) nil (cons (relied-back (car os) (car ns)) (relied-zip (cdr os) (cdr ns))))))
;; Top-level form `s`, after expansion, each list a kernel's word heads that
;; a binder around it binds, or its top level defines (`top-words`), written
;; `(%app word e …)`: an application of the word's value, as the walk reads
;; it by its scope, which the parsers then read so
;; (`Macros::kernel_heads_written`, `TODO.md` §341, 1 and 2). A form that
;; writes no kernel's word twice, and none its top level defines, binds none
;; it also heads a list with: itself. A form the walk refuses is itself too,
;; for the parser to refuse.
(define kernel-heads-written (->* (fails syn) syn)
  (lambda (fail s)
    ;; A module file's item, the shapes of what it opens written in already:
    ;; read without them, which no walk aligns, and they put back after.
    (if (relied-in? s)
        (relied-back s (kernel-heads-bare fail (unshaped s)))
        (kernel-heads-bare fail s))))
(define kernel-heads-bare (->* (fails syn) syn)
  (lambda (fail s)
    (begin
     (set app-heads-out nil)
     (if (and (null? (scoped-words-of s (get top-words))) (not (names-macro? s))
             (null? (standards-in s nil)))
        s
        (let ((r (prompt parse-tag
                         (let ((w (program-scoped pfail-walk (s-item) s #f nil)))
                          (begin (set apps-out (app-paths (extract w 3)))
                                (set app-heads-out
                                     (if (get given-on) (app-heads (extract w 3)) nil))
                                (set std-out (free-standards (extract w 2) nil))
                                (set kernel-out (get scoped-kernel))
                                (set words-at-out (get scoped-words-at))
                                (set clauses-out (clauses-of (get apps-out) (get scoped-clauses)))
                                (set refused-out (get scoped-refused))
                                (p-ok nil)))
                         (lambda ((r presult)) r))))
          (begin
            (set program-walk #f)
            (tagcase r
              (p-err (why a b) (kernel-paths-plain s))
              (else y (cond ((not (null? (get refused-out)))
                             (let ((e (car (get refused-out))))
                               (begin (fail (extract e 1) (extract e 2) (extract e 3)) s)))
                            ((and (null? (get apps-out)) (null? (get kernel-out))
                                  (null? (get words-at-out)) (null? (get std-out)))
                             s)
                            (else (apps-written s (get apps-out) nil)))))))))))
(define apps-out (ref (listof addr acyclic) rs) (new nil))
;; The places of the heads of those read so as a module opened around gives
;; the word (`given-on`): no form's, so no form's refusal there, which
;; `macros-exports.fx`'s `uses-unnoted!` drops (`TODO.md` §341, 5).
(define app-heads-out (ref (listof (tupleof int int) acyclic) rs) (new nil))
(define app-heads (->* ((listof (tupleof int bool env) acyclic)) (listof (tupleof int int) acyclic))
  (lambda (rs)
    (cond ((null? rs) nil)
          ((and (extract (car rs) 2)
                (let ((h (syn-symbol (node-head (extract (car rs) 1)))))
                  (or (not (macro? h)) (reserved-sym? h))))
           (let ((hd (node-head (extract (car rs) 1))))
             (cons (tuple (syn-start hd) (syn-end hd)) (app-heads (cdr rs)))))
          (else (app-heads (cdr rs))))))
;; The paths of the free references to standard names files built in give,
;; each written `(with #%fx n)`, the file's member (`check.rs`'s
;; `MODULE_BINDINGS`, `TODO.md` §341, 3): of `fs`, the walk's, each a
;; reference no binder around binds, none its top level defines, and past
;; no module's names.
(define std-out (ref (listof addr acyclic) rs) (new nil))
(define free-standards (->* (found (listof addr acyclic)) (listof addr acyclic))
  (lambda (fs out)
    (if (null? fs)
        out
        (free-standards
         (cdr fs)
         (let ((at (extract (car fs) 1)) (env (extract (car fs) 2)))
           (tagcase (node-kids at)
             (k-ref (n d k)
               (if (and (module-bound? n) (not d) (not (name-in? n (get top-words)))
                        (not (bound-in? n env 0)) (not (env-any-shape? env)))
                   (cons (node-path at) out)
                   out))
             (else y out)))))))
;; The paths of the lists `(#%fx::w …)` read, each written `(w …)`, the form
;; (`TODO.md` §341, 2); of the names `#%fx::else` where a form reads `else`,
;; each written `else`; of the lists read by a clause's word bound there,
;; `(else e …)` or `((else e …) …)`, the word written `(begin else)`; and a
;; refusal, of such a clause of no other shape.
(define kernel-out (ref (listof addr acyclic) rs) (new nil))
(define words-at-out (ref (listof (tupleof addr symbol) acyclic) rs) (new nil))
;; The word noted at path `p` of `ws`, `#%fx::else` or an alias of `else`
;; (`TODO.md` §341, 5, B), in a list of one.
(define word-at (->* (addr (listof (tupleof addr symbol) acyclic)) names)
  (lambda (p ws)
    (cond ((null? ws) nil)
          ((addr=? p (extract (car ws) 1)) (list (extract (car ws) 2)))
          (else (word-at p (cdr ws))))))
(define clauses-out (ref (listof addr acyclic) rs) (new nil))
(define refused-out (ref (listof (tupleof string int int) acyclic) rs) (new nil))
;; Of the paths `ps`, those of clauses, `cs`'s.
(define clauses-of (->* ((listof addr acyclic) (listof (tupleof addr syn) acyclic))
                        (listof addr acyclic))
  (lambda (ps cs)
    (cond ((null? ps) nil)
          ((clause-at? (car ps) cs) (cons (car ps) (clauses-of (cdr ps) cs)))
          (else (clauses-of (cdr ps) cs)))))
(define clause-at? (->* (addr (listof (tupleof addr syn) acyclic)) bool)
  (lambda (p cs)
    (and (not (null? cs)) (or (addr=? p (extract (car cs) 1)) (clause-at? p (cdr cs))))))
;; Name `w` written `(begin w)`; a clause `(w e …)`, `((begin w) e …)`.
(define word-begun (->* (syn) syn)
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (if (null? items) s (rebuilt s (cons (word-begun (car items)) (cdr items)) nil)))
      (dotted (items t d a b x) (rebuilt s (cons (word-begun (car items)) (cdr items)) (list t)))
      (else y (mk-list (list (mk-symbol "begin" (syn-start s) (syn-end s)) s)
                       (syn-start s) (syn-end s))))))
;; `w` of head `h`, `#%fx::w`, `w` a kernel's word, at `h`'s place; else `h`.
(define kernel-plain (->* (syn) syn)
  (lambda (h)
    (let* ((n (if (syn-symbol? h) (syn-name h) "")) (k (string-length n))
           (w (if (> k 6) (substring n 6 k) "")))
      (if (and (> k 6) (string=? (substring n 0 6) "#%fx::") (reserved-sym? (§string->symbol w)))
          (atom (§string->symbol w) (syn-start h) (syn-end h) (syn-expansion h))
          h))))
;; `s`, which the walk refuses, each list `(#%fx::w …)` outside a quoted
;; datum written `(w …)`, for the parser to refuse as it does `(w …)`.
(define kernel-paths-plain (->* (syn) syn)
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (if (quoting? items) s (rebuilt s (plain-each items #t) nil)))
      (dotted (items t d a b x)
        (if (quoting? items) s (rebuilt s (plain-each items #t) (list (kernel-paths-plain t)))))
      (else y s))))
(define quoting? (->* (syns-a) bool)
  (lambda (items)
    (and (not (null? items)) (syn-symbol? (car items))
         (or (string=? (syn-name (car items)) "quote")
             (string=? (syn-name (car items)) "quasiquote")))))
(define plain-each (->* (syns-a bool) syns-a)
  (lambda (xs first)
    (if (null? xs)
        nil
        (cons (kernel-paths-plain (if first (kernel-plain (car xs)) (car xs)))
              (plain-each (cdr xs) #f)))))
;; The paths of the lists of `rs` a kernel's word heads, read as
;; applications.
(define app-paths (->* ((listof (tupleof int bool env) acyclic)) (listof addr acyclic))
  (lambda (rs)
    (cond ((null? rs) nil)
          ((and (extract (car rs) 2)
                (let ((h (syn-symbol (node-head (extract (car rs) 1)))))
                  (or (not (macro? h)) (reserved-sym? h))))
           (cons (node-path (extract (car rs) 1)) (app-paths (cdr rs))))
          (else (app-paths (cdr rs))))))
;; `s`, at path `p` (a program walk's, innermost step first), with each list
;; at `ps` written `(%app . list)`.
(define apps-written (->* (syn (listof addr acyclic) addr) syn)
  (lambda (s ps p)
    (tagcase s
      (lst (items d a b x) (rebuilt s (app-headed items ps p) nil))
      (dotted (items t d a b x)
        (rebuilt s (app-headed items ps p) (list (apps-written t ps (steps-past items p)))))
      (else y (cond ((not (null? (word-at p (get words-at-out))))
                     (atom (car (word-at p (get words-at-out))) (syn-start s) (syn-end s)
                           (syn-expansion s)))
                    ((addr-in? p (get std-out))
                     (mk-list (list (mk-symbol "with" (syn-start s) (syn-end s))
                                    (mk-symbol "#%fx" (syn-start s) (syn-end s)) s)
                              (syn-start s) (syn-end s)))
                    (else s))))))
(define app-headed (->* (syns-a (listof addr acyclic) addr) syns-a)
  (lambda (items ps p)
    (let* ((ys (apps-each items ps p))
           (xs (if (and (not (null? ys)) (addr-in? p (get kernel-out)))
                   (cons (kernel-plain (car ys)) (cdr ys))
                   ys)))
      (if (and (not (null? items)) (addr-in? p ps) (not (addr-in? p (get clauses-out))))
          (cons (mk-symbol "%app" (syn-start (car items)) (syn-end (car items))) xs)
          xs))))
(define apps-each (->* (syns-a (listof addr acyclic) addr) syns-a)
  (lambda (xs ps p)
    (if (null? xs)
        nil
        (let ((x (apps-written (car xs) ps (cons #t p))))
          (cons (if (addr-in? p (get clauses-out)) (word-begun x) x)
                (apps-each (cdr xs) ps (cons #f p)))))))
;; Path `p` past items `xs`: their list's tail's.
(define steps-past (->* (syns-a addr) addr)
  (lambda (xs p) (if (null? xs) p (steps-past (cdr xs) (cons #f p)))))

;; Program `form` with each local value binder renamed, `name%k`, `k` its
;; place among them in the order they are written, and each reference to
;; it: but a definition's name, and every binder of a name some reference
;; reaches only past what a `with` or `include` gives, or that the walk
;; cannot place.
(define alpha-renamed (->* (fails syn) syn)
  (lambda (fail form)
    (let* ((w (walked fail form #t)) (root (extract w 1)) (found (extract w 2))
           (defined (defined-binders fail 0 (get nnodes) nil))
           (t (targets found nil nil))
           (kept (append (extract t 1) (get unplaced)))
           (binders (sorted-binders (renamable 0 (get nnodes) defined kept nil) nil))
           (names (numbered binders 1 nil))
           (refs (referred (extract t 2) names nil)))
      (renamed-syn form nil (append names refs)))))
;; The nodes a module's items or a program's definitions bind by: what a
;; definition's form exports.
(define defined-binders (->* (fails int int (listof int acyclic)) (listof int acyclic))
  (lambda (fail i n out)
    (if (= i n)
        out
        (defined-binders fail (+ i 1) n
          (let ((k (kind-of (node-core i))))
            (if (or (= k 14) (= k 11))
                (tagcase (node-kids i)
                  (k-form (x)
                    (let ((ex (node-export x)))
                      (if (null? ex)
                          out
                          (lits-onto (evaluate fail (extract (car ex) 1) (extract (car ex) 2)
                                       (node-syn i))
                                     out))))
                  (else y out))
                out))))))
(define lits-onto (->* (levels (listof int acyclic)) (listof int acyclic))
  (lambda (ls out)
    (if (null? ls)
        out
        (lits-onto (cdr ls)
                   (tagcase (car ls) (lv-rib (as) (atm-lits as out)) (else y out))))))
(define atm-lits (->* (atms (listof int acyclic)) (listof int acyclic))
  (lambda (as out)
    (if (null? as)
        out
        (atm-lits (cdr as) (tagcase (car as) (atm-lit (b d) (cons b out)) (else y out))))))
;; Of `found`, each value reference's binder, innermost first: the names
;; reached only past a module's names, kept (not renamed); and each
;; reference with its binder's node.
(define-type pairs (listof (tupleof int int) acyclic))
(define targets (->* (found names pairs) (tupleof names pairs))
  (lambda (found kept out)
    (if (null? found)
        (tuple kept out)
        (let ((at (extract (car found) 1)) (env (extract (car found) 2)))
          (tagcase (node-kids at)
            (k-ref (n d free)
              (if d
                  (targets (cdr found) kept out)
                  (let ((b (binder-in n env)))
                    (cond ((= b -1) (targets (cdr found) kept out))
                          ((= b -2) (targets (cdr found) (cons n kept) out))
                          (else (targets (cdr found) kept (cons (tuple at b) out)))))))
            (else y (targets (cdr found) kept out)))))))
;; Value binder `n`'s node in `env`, innermost first: -1 if none binds it,
;; -2 if a module's names are looked past first.
(define binder-in (->* (symbol env) int)
  (lambda (n env)
    (let ((l (env-lookup env n #f 0 binder-name)))
      (case (extract l 1) ((0) (extract l 2)) ((1) -2) (else -1)))))
(define value-binder-in (->* (symbol atms) int)
  (lambda (n as)
    (if (null? as)
        -1
        (tagcase (car as)
          (atm-lit (b d)
            (if (and (not d) (tagcase (node-kids b) (k-binder (m e) (symbol=? m n)) (else y #f)))
                b
                (value-binder-in n (cdr as))))
          (else y (value-binder-in n (cdr as)))))))
;; Each value binder's node from `i` to `n`, but those of `defined` and of
;; a name of `kept`.
(define renamable
  (->* (int int (listof int acyclic) names (listof int acyclic)) (listof int acyclic))
  (lambda (i n defined kept out)
    (if (= i n)
        out
        (renamable (+ i 1) n defined kept
                   (tagcase (node-kids i)
                     (k-binder (m d)
                       (if (or d (int-in? i defined) (sym-in? m kept)) out (cons i out)))
                     (else y out))))))
(define int-in? (->* (int (listof int acyclic)) bool)
  (lambda (i is) (and (not (null? is)) (or (= i (car is)) (int-in? i (cdr is))))))
(define sym-in? (->* (symbol names) bool)
  (lambda (n ns) (and (not (null? ns)) (or (symbol=? n (car ns)) (sym-in? n (cdr ns))))))
;; Nodes `xs` in the order their parts are written, a list's first part
;; before its rest, one of each path. (A program walk's paths are kept
;; innermost step first, `path+`: each in order, once.)
(define sorted-binders
  (->* ((listof int acyclic) (listof (tupleof int addr) acyclic)) (listof int acyclic))
  (lambda (xs out)
    (if (null? xs)
        (the (listof int acyclic) (map-firsts out))
        (sorted-binders (cdr xs) (inserted (tuple (car xs) (reverse (node-path (car xs)))) out)))))
(define map-firsts (->* ((listof (tupleof int addr) acyclic)) (listof int acyclic))
  (lambda (xs) (if (null? xs) nil (cons (extract (car xs) 1) (map-firsts (cdr xs))))))
(define inserted (->* ((tupleof int addr) (listof (tupleof int addr) acyclic))
                      (listof (tupleof int addr) acyclic))
  (lambda (x out)
    (cond ((null? out) (list x))
          ((addr=? (extract x 2) (extract (car out) 2)) out)
          ((addr<? (extract x 2) (extract (car out) 2)) (cons x out))
          (else (cons (car out) (inserted x (cdr out)))))))
(define addr<? (->* (addr addr) bool)
  (lambda (a b)
    (cond ((null? b) #f)
          ((null? a) #t)
          ((eq? (car a) (car b)) (addr<? (cdr a) (cdr b)))
          (else (car a)))))
(define addr=? (->* (addr addr) bool)
  (lambda (a b)
    (cond ((null? a) (null? b))
          ((null? b) #f)
          (else (and (eq? (car a) (car b)) (addr=? (cdr a) (cdr b)))))))
;; Each of binders `bs` with its new name, `name%k` from `k`, by its path.
(define-type renames (listof (tupleof addr string) acyclic))
(define numbered (->* ((listof int acyclic) int renames) renames)
  (lambda (bs k out)
    (if (null? bs)
        out
        (numbered (cdr bs) (+ k 1)
                  (cons (tuple (node-path (car bs))
                               (string-append (syn-name (node-syn (car bs))) "%" (int->string k)))
                        out)))))
;; Each reference of `pairs` whose binder is renamed, with that name.
(define referred (->* (pairs renames renames) renames)
  (lambda (ps names out)
    (if (null? ps)
        out
        (let ((nm (name-at (node-path (extract (car ps) 2)) names)))
          (referred (cdr ps) names
                    (if (null? nm) out (cons (tuple (node-path (extract (car ps) 1)) (car nm))
                                         out)))))))
(define name-at (->* (addr renames) (listof string acyclic))
  (lambda (p rs)
    (cond ((null? rs) nil)
          ((addr=? p (extract (car rs) 1)) (list (extract (car rs) 2)))
          (else (name-at p (cdr rs))))))
;; `s`, at `path` (innermost step first, as a walk's), each name at a path
;; of `rs` renamed so.
(define renamed-syn (->* (syn addr renames) syn)
  (lambda (s path rs)
    (tagcase s
      (lst (items d a b x) (lst (renamed-items items path rs) d a b x))
      (dotted (items tail d a b x)
        (dotted (renamed-items items path rs) (renamed-syn tail (falses path (len items)) rs) d a
          b x))
      ;; A string written empty: what it holds binds nothing, and is not
      ;; escaped as written (`show-syn`).
      (atom (dt a b x)
        (cond ((string? dt) (atom "" a b x))
              ((syn-symbol? s)
               (let ((nm (name-at path rs)))
                 (if (null? nm) s (atom (§string->symbol (car nm)) a b x))))
              (else s)))
      (else y s))))
(define renamed-items (->* (syns-a addr renames) syns-a)
  (lambda (items path rs)
    (if (null? items)
        nil
        (cons (renamed-syn (car items) (cons #t path) rs)
              (renamed-items (cdr items) (cons #f path) rs)))))
;; Path `p`, innermost step first, `k` cdrs further.
(define falses (->* (addr int) addr)
  (lambda (p k) (if (= k 0) p (falses (cons #f p) (- k 1)))))
;; `s` written.
(define show-renamed (->* (syn) string)
  (lambda (s) ((with types-module show-syn) s)))
