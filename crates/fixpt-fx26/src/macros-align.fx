;;; Typed hygienic macros, in FX-26: syntax aligned with syntax types, as a tree of nodes, walked
;;; for what binds what (Herman's rules), and a macro's clause checked against its signature, as the
;;; Rust expander has them (`macros.rs`). Part of the expander (`macros.fx`, which loads it, and
;;; takes `types-module`, the one instance of `macros-types.fx`, from it, so that every part sees
;;; one table of `mu`s); the macros defined and the nodes are `macros-nodes.fx`'s, which this file
;;; gives on, and `macros-worlds.fx` (which loads it) on its way.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define worlds-module ((proj (load-module "fx26:macros-worlds.fx") rs re rm rc rp)))
(define nodes-module (with worlds-module nodes-module))
(define types-module (with nodes-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types)) (import reader-types atom (type syn))
(import parser-module syn-start syn-end syn-symbol? syn-name syn-symbol len nth syn-string?
        (type syns-a names) (effect parses))
(import types-module fail-at split syn-nil? syn-keyword? show-syn reserved-syn? reserved? unfold
        sub? kind-of simple-kind? lambda-shaped? proper? kernel-sigs kernel-definitions
        scope-sigs scope-definitions syn-number? s-item bind-shape ring-shape literal-word-syn?
        bind-rib bind-cage bind-direct bind-earlier
        ring-rib ring-at s-expr s-bvar s-id s-dvar s-kind s-mark s-rules s-leaf
        s-data s-type s-label s-nil s-literal s-pair s-import s-export s-mu s-many s-union s-typed
        unfold-mu addr=? name-in? proper-items desc-word? atm-var atm-rib-of atm-lit
        seq-elem seq-cage? peel ellipsis? ellipsis-of
        (type fails addr entries ring rings bind sty stys named hole atm atms))
(import nodes-module act-rename act-alias act-module-type act-instance-type act-frame-type
        act-standard-type act-macro-head act-mark defined macro-of macro? makes-defns?
        makes-top-defns? scoped-at? kernel-headed kernel-misfit! whole-use? program-sig? misfit?
        union-fit literal-at! shadowed? given-path scoped-given scoped-head? use-named
        makes-desc? makes k-pair k-nil k-pvar k-binder k-ref k-form k-desc k-seq k-other atom-at
        nnodes node-syn node-path node-core node-kids node-many? node-hole
        with-core with-kids with-import with-export with-many with-hole node-new
        node-imports node-export symbols-onto standard-with? mark-now union?
        nodes-reset! repeated repeated! seq-depths repeated? cage-seqs cage-seq? int-member?
        desc-roots binds-nothing? sorted-strings joined name-fit-of name-kind? fitting pvar-inside
        pvar-of pvar? pvar-shape lv-rib lv-cage lv-earlier lv-shape program-walk unplaced
        (type action actions contracts clause clauses macro macro-env scope scopes kids rooted holes
              node pinfo pvars level levels found def-env def-envs env namer looked strings))
(import nodes-module env-empty env-within env-lookup env-any-shape? env-levels binder-name addr+
        parameters-sig rules-word? rules-items define-syntax-sig rules-dots rules-procedural
        any-ellipsis? rules-define-sig rules-define? rules-escape sig-of percent-named unquotes?
        any-unquotes? constructs? defines? heads-on head-read pending! syntax-sig-read
        syntax-read! unknown-head? heads pending pending-node? uses-syntax-macro?)
(import nodes-module def-env-top under under-each logic-word? scoped-on scoped-apps scoped-whole
        addr-in? kid len-kids align-leaf pvar-fit pvars-of exports-nothing?)

;;; ------------------------------------------------------------ aligning

;; `s`, at `path`, aligned with type `t`, in `mode` (0 a pattern, 1 a template, 2 a use); `root`,
;; the node its addresses are from, if not itself (-1): its node.
(define align (->* (fails int pvars sty syn int addr) int)
  (lambda (fail mode ps t s root path)
    (let ((at (node-new s path t)))
      (begin (fill fail mode ps at t s (if (< root 0) at root)) at))))
;; Node path `p` a step further: in a program's walk, kept innermost step
;; first, so that a step costs one pair however deep (a program's lists may
;; be long); a template's, in order. A signature's address, `addr+`.
(define path+ (->* (addr bool) addr)
  (lambda (p step) (if (get program-walk) (cons step p) (addr+ p step))))

(define fill (->* (fails int pvars int sty syn int) unit)
  (lambda (fail mode ps at t s root)
    (tagcase t
      (s-import (body b) (begin (with-import at b root) (fill fail mode ps at body s root)))
      (s-many (body) (begin (with-many at) (fill fail mode ps at body s root)))
      (s-typed (body h) (begin (with-hole at h) (fill fail mode ps at body s root)))
      (s-export (body b)
        (if (null? (node-export at))
            (begin (with-export at b root) (fill fail mode ps at body s root))
            (fail-at fail "two exports at one part" s)))
      (else y (fill-core fail mode ps at t s root)))))
(define fill-core (->* (fails int pvars int sty syn int) unit)
  (lambda (fail mode ps at t s root)
    (begin
      (with-core at t)
      ;; A pattern's variable, or one placed in a template: at any type.
      (cond ((and (= mode 0) (syn-symbol? s) (> (mark-now (syn-symbol s)) 0)
                  (not (or (= (kind-of (unfold t)) 15) (union? (unfold t)))))
             (fail-at fail (string-append "`" (syn-name s) "` is a trailmark, which a pattern "
                                          "matches where its signature writes `(trailmark "
                                          (syn-name s) ")`, and no pattern variable")
                      s))
            ((and (syn-symbol? s)
                  (or (and (= mode 0) (not (= (kind-of (unfold t)) 7))
                           (not (= (kind-of (unfold t)) 15)) (= (mark-now (syn-symbol s)) 0)
                           (not (string=? (syn-name s) "_")) (not (ellipsis? s)))
                      (and (= mode 1) (pvar? (syn-symbol s) ps))))
             ;; A pattern's variable where a name or a list may be: the
             ;; name's shape, if one member is a name's.
             (let ((one (if (= mode 0) (pvar-fit at t root) (the stys nil))))
               (if (null? one)
                   (with-kids at (k-pvar (syn-symbol s)))
                   (fill fail mode ps at (car one) s root))))
            ((= (kind-of t) 16) (fill-rules fail mode ps at s root))
            ((and (< mode 2) (not (null? (ellipsis-of s))))
             (fill-seq fail mode ps at t s (car (ellipsis-of s))))
            ((and (< mode 2) (ellipsis? s))
             (fail-at fail "`...` follows the part it repeats, last in a list" s))
            (else (fill-shape fail mode ps at t s root))))))
;; Transformer `s` a template writes, at `at` (`s-rules`, `Aligner::rules`): each name a reference,
;; but a word (`rules-word?`); a list, its parts so; `(... ...)` the defined macro's ellipsis, a
;; quoted datum as it is. Nothing of it in another mode, where it is the defined macro's alone.
(define fill-rules (->* (fails int pvars int syn int) unit)
  (lambda (fail mode ps at s root)
    (let ((items (rules-items s)))
      (cond ((not (= mode 1)) #u)
            ((syn-symbol? s)
             (begin (with-many at)
                    (cond ((ellipsis? s) (fail-at fail rules-dots s))
                          ((rules-word? fail (syn-symbol s)) #u)
                          (else (with-kids at (k-ref (syn-symbol s) #f 4))))))
            ((syn-nil? s) (begin (with-many at) (with-kids at (k-nil))))
            ((null? items) (with-many at))
            ((and (= (len items) 2) (proper? s) (ellipsis? (car items)) (ellipsis? (nth items 1)))
             (with-many at))
            ((ellipsis? (car items)) (fail-at fail rules-escape s))
            ((any-ellipsis? items) (fail-at fail rules-dots s))
            ((and (syn-symbol? (car items)) (string=? (syn-name (car items)) "quote"))
             (begin (with-many at) (fill fail mode ps at (s-data) s root)))
            ((rules-define? s)
             (begin (with-many at) (fill fail mode ps at (rules-define-sig) s root)))
            (else (begin (with-many at)
                         (fill fail mode ps at (s-pair (s-rules) (s-rules)) s root)))))))
;; `(x ...)` at `at`, a pattern's or a template's: `x` aligned with the element type of list type
;; `t`, repeated; the list exports what each element does.
(define fill-seq (->* (fails int pvars int sty syn syn) unit)
  (lambda (fail mode ps at t s x)
    (let ((elem (seq-elem t)))
      (if (null? elem)
          (fail-at fail (string-append "`" (show-syn s) "` repeats a part by `...` where the form "
                                       "takes no list of them")
                   s)
          (let ((e (align fail mode ps (car elem) x -1 (path+ (node-path at) #t))))
            (begin
              (repeated! e)
              (tagcase (node-kids e) (k-pvar (n) (seq-member ps e (car elem) x mode)) (else y #u))
              (with-kids at (k-seq e))
              (if (seq-cage? t) (set cage-seqs (cons at (get cage-seqs))) #u)
              (let ((ex (node-export e)))
                (if (or (not (null? (node-export at))) (null? ex))
                    #u
                    (with-export at (extract (car ex) 1) (extract (car ex) 2))))))))))
;; A pattern variable at `e` where elements of more than one shape may be:
;; the shape it fits, and what that exports.
(define seq-member (->* (pvars int sty syn int) unit)
  (lambda (ps e elem x mode)
    (tagcase elem
      (s-union (ms)
        (let ((fit (fitting ms x mode ps)))
          (if (and (not (null? fit)) (null? (cdr fit)))
              (begin (tagcase (car fit) (s-export (b bd) (with-export e bd e)) (else y #u))
                     (with-core e (peel (car fit))))
              #u)))
      (else y #u))))
(define fill-shape (->* (fails int pvars int sty syn int) unit)
  (lambda (fail mode ps at t s root)
    (let ((said (lambda ((why string)) (fail-at fail why s)))
          ;; Written only if refused: `s` may be large.
          (shown (lambda () (string-append "`" (show-syn s) "`"))))
      (tagcase t
        (s-mu (b r p) (fill fail mode ps at (unfold-mu t) s at))
        (s-union (ms)
          ;; A program's name that a form's word may be too, `else` or a
          ;; variable bound to `else`: read by its scope (`union-fit`).
          (let* ((all (fitting ms s mode ps)) (fit (union-fit at s mode ps all)))
            (cond ((null? fit) (said (string-append (shown) " is of none of the shapes this part "
                                                    "may have")))
                  ((null? (cdr fit)) (fill fail mode ps at (car fit) s at))
                  (else (said (string-append (shown) " could be of more than one of this part's "
                                             "shapes"))))))
        (s-pair (a d)
          (let ((parts (split s)))
            (if (null? parts)
                (said (string-append (shown) " is not a list as this part must be"))
                ;; A use's paths none: only its fit is wanted (TODO.md §231).
                (let* ((path (node-path at)) (no (= mode 2))
                       (x (align fail mode ps a (car parts) root (if no nil (path+ path #t))))
                       (y (align fail mode ps d (nth parts 1) root (if no nil (path+ path #f)))))
                  (with-kids at (k-pair x y))))))
        (s-nil ()
          (if (syn-nil? s)
              (with-kids at (k-nil))
              (said (string-append (shown) " is more than this part may have"))))
        (s-literal (n)
          (if (literal-at! at s n)
              #u
              (said (string-append (shown) " where `" (symbol->string n) "` is written"))))
        ;; A trailmark: a name bound to this one, where it is read.
        (s-mark (n i)
          (if (and (syn-symbol? s) (= (mark-now (use-named s)) i))
              #u
              (said (string-append (shown) " where the trailmark `" (symbol->string n)
                                   "` is written"))))
        (s-bvar () (fill-binder fail mode at s #f))
        (s-dvar () (fill-binder fail mode at s #t)) (s-kind () #u)
        (s-leaf (c) (align-leaf fail s c))
        (s-id ()
          (if (syn-symbol? s)
              (if (writes? mode) (with-kids at (k-ref (syn-symbol s) #f 0)) #u)
              (said (string-append (shown) " is not a variable"))))
        (s-label ()
          (cond ((syn-keyword? s) #u)
                ;; A use's any name but a word the kernel's forms read (`literal-word-syn?`).
                ((and (syn-symbol? s) (>= mode 2) (or (= mode 3) (not (literal-word-syn? s)))) #u)
                ((and (= mode 3) (syn-number? s)) #u) ; a program's field by position
                ((and (syn-symbol? s) (= mode 2))
                 (said (string-append "`" (syn-name s) "` is a reserved word, not a tag or label")))
                ((syn-symbol? s)
                 (said (string-append "a tag or label in a template is a keyword: `#:"
                                      (syn-name s) "`, not `" (syn-name s) "`")))
                (else (said (string-append (shown) " is not a tag or label")))))
        ;; A template writes a lambda (its form aligned as any of the kernel's);
        ;; a use gives one, of the shape the checkers take.
        (s-lambda ()
          (cond ((= mode 3) (fill fail mode ps at (s-expr) s root))
                ((and (= mode 1) (not (null? (split s))) (syn-symbol? (car (split s)))
                      (string=? (syn-name (car (split s))) "lambda") (proper? s))
                 (form fail ps at s #f))
                ((and (= mode 2) (lambda-shaped? s)) #u)
                (else (said (string-append (shown) " is not a lambda, as this part must be")))))
        (s-expr ()
          (cond ((= mode 3) (program-expr fail ps at s))
                ((and (reserved-syn? s) (not (= mode 1)) (not (and (= mode 2) (shadowed? s))))
                 (said (string-append "`" (syn-name s) "` is a form's name, not an expression")))
                ;; `#u`, unit: a literal, which the parsers read as a name.
                ((and (syn-symbol? s) (string=? (syn-name s) "#u")) #u)
                ((and (syn-symbol? s) (= mode 1)) (with-kids at (k-ref (syn-symbol s) #f 0)))
                ((and (not (syn-nil? s)) (not (null? (split s))) (= mode 1)) (form fail ps at s #f))
                ((syn-nil? s) (said "`()` is not an expression"))
                (else #u)))
        (s-defn ()
          (if (and (writes? mode) (not (syn-nil? s)) (not (null? (split s))))
              (form fail ps at s #t)
              (said (string-append (shown) " is not a definition"))))
        ;; A description a template writes, name by name; the binders of the `poly`s at its top,
        ;; what it exports (what a definition's type puts in scope in what it is defined as).
        (s-type ()
          (if (writes? mode)
              (begin (set desc-roots (cons at (get desc-roots)))
                     (desc fail ps at s)
                     (if (null? (node-export at))
                         (with-export at (bind-direct (poly-binders at ps)) at)
                         #u))
              #u))
        ;; A module's item, as a program's walk takes one: a definition, a
        ;; string (a comment, binding nothing), or an expression.
        (s-item ()
          (cond ((defines? fail s) (form fail ps at s #t))
                ((syn-string? s) (with-export at (bind-rib nil) at))
                (else (fill fail mode ps at (s-expr) s root))))
        ;; `data`.
        (else z
          (let ((inside (pvar-inside s ps)))
            (if (and (= mode 1) (not (null? inside)))
                (said (string-append "pattern variable `" (symbol->string (car inside))
                                     "` inside a quoted datum: only a whole one is placed"))
                #u)))))))
;; A binder at `at`, of a description if `d`, else of a value: a macro's name
;; or a trailmark a value's, which it shadows (§295, §341).
(define fill-binder (->* (fails int int syn bool) unit)
  (lambda (fail mode at s d)
    (cond ((and (syn-symbol? s) (= mode 1) d (macro? (syn-symbol s)))
           (fail-at fail (string-append "`" (syn-name s) "` is a macro's name, which no "
                                        "description's binder binds") s))
          ;; A program's binder: any name the checkers let it bind, which they decide.
          ((and (syn-symbol? s) (= mode 3)) (with-kids at (k-binder (syn-symbol s) d)))
          ((and (syn-symbol? s) (> (mark-now (syn-symbol s)) 0) (or d (= mode 0)))
           (fail-at fail (string-append "`" (syn-name s) "` is a trailmark, which no description's "
                                        "binder binds") s))
          ;; A value's binder a use gives: as a program's, any name the
          ;; checkers let it bind, a keyword too (`fields`, Heist's), which a
          ;; template's form, read by its head, does not see bound.
          ((and (syn-symbol? s) (= mode 2) (not d)) #u)
          ((and (syn-symbol? s) (or (not (reserved-syn? s)) (and (= mode 1) (not d)))
                (not (and d (desc-word? (syn-name s) #f))))
           (if (= mode 1) (with-kids at (k-binder (syn-symbol s) d)) #u))
          (else (fail-at fail (string-append "`" (show-syn s) "` is not a name that may be bound")
                         s)))))
;; A form in a template, at node `at`: a kernel form, a macro's use, or an
;; application, aligned with its signature; a definition's, if `defn`,
;; where a template makes definitions, else an expression's.
(define form (->* (fails pvars int syn bool) unit)
  (lambda (fail ps at s0 defn)
    ;; A program's form, after expansion: its own binding structure; `(#%fx::w …)` `w`'s.
    (let ((s (kernel-headed at s0))) (cond ((kernel-misfit! fail at s0 s defn) #u)
                                           ((get program-walk) (program-form fail ps at s defn))
                                           (else (template-form fail ps at s defn))))))
(define template-form (->* (fails pvars int syn bool) unit)
  (lambda (fail ps at s defn)
    (let* ((parts (split s)) (hd (car parts))
           (head (if (and (syn-symbol? hd) (not (pvar? (syn-symbol hd) ps))) (syn-name hd) ""))
           (kernel (kernel-sigs fail)) (defs (kernel-definitions fail))
           (macro (and (not (string=? head "")) (macro? (syn-symbol hd)))))
      (cond
        ((and (get heads-on) (syn-symbol? hd) (unknown-head? fail (syn-symbol hd) ps))
         (pending-form fail ps at s defn))
        ;; A procedural macro (`macros-procedural.fx`): no signature says
        ;; what it binds.
        ((and macro (= (makes (syn-symbol hd)) 3))
         (fail-at fail (string-append "`" head "` is a procedural macro, whose binding structure "
                                      "no signature says: not in a template")
                  s))
        (defn (defn-form fail ps at s 1))
        ;; A keyword at a list's head constructs, a tag written or placed.
        ((constructs? hd ps)
         (with-kids at (k-form (align fail 1 ps (car (sig-of '%construct kernel)) s -1
                                      (node-path at)))))
        ((and macro (makes-defns? (syn-symbol hd)))
         (fail-at fail (string-append "`" head "` makes definitions, which are made at the top "
                                      "level, not where an expression is")
                  s))
        ((and macro (makes-desc? (syn-symbol hd)))
         (fail-at fail (string-append "`" head "` makes a description, not an expression") s))
        ((and (not (string=? head "")) (not (null? (sig-of (string->symbol head) defs)))
              (null? (sig-of (string->symbol head) kernel)))
         (fail-at fail (string-append "`" head "` makes a definition, made at the top level by a "
                                      "macro that makes definitions, not where an expression is")
                  s))
        ((string=? head "with")
         (cond ((standard-with? s) #u)
               ;; `(with m name)`: the value `name` of module `m`, a
               ;; template's binder or a use's, the name as written; `m`'s
               ;; or refused, where it is checked (`macros.fx`'s
               ;; `projections`).
               ((and (= (len (proper-items s)) 3) (syn-symbol? (nth (proper-items s) 1))
                     (syn-symbol? (nth (proper-items s) 2)))
                (let ((x (align fail 1 ps (s-pair (s-id) (s-pair (s-data) (s-nil))) (nth parts 1)
                                -1 (path+ (node-path at) #f))))
                  (begin
                    (tagcase (node-kids x)
                      (k-pair (m y)
                        (tagcase (node-kids m)
                          (k-ref (n d f) (with-kids m (k-ref n d 3)))
                          (else z #u)))
                      (else y #u))
                    (with-kids at (k-form x)))))
               (else
                (fail-at fail (string-append "a template's `with` is `(with module name)`, the "
                                             "value `name` of the module, or `(with #%fx name)` or "
                                             "`(with #%toplevel name)` (one opening a module over "
                                             "a body waits for scopes of a module's names)")
                         s))))
        (macro (operands-as fail 1 ps at (extract (car (macro-of (syn-symbol hd) (get defined))) 1)
                            (nth parts 1)))
        ((and (not (string=? head "")) (not (string=? (substring head 0 1) "%"))
              (not (null? (sig-of (string->symbol head) kernel))))
         (operands fail ps at (car (sig-of (string->symbol head) kernel)) (nth parts 1)))
        ;; A form the kernel has not, but `scope-forms`, that binds
        ;; nothing (`bloblet-ref`, `TODO.md` §247).
        ((and (not (string=? head ""))
              (let ((sig (sig-of (string->symbol head) (scope-sigs fail))))
                (and (not (null? sig)) (binds-nothing? (car sig)))))
         (operands fail ps at (car (sig-of (string->symbol head) (scope-sigs fail))) (nth parts 1)))
        ((and (not (string=? head "")) (reserved? head))
         (fail-at fail (string-append "the prototype does not know `" head "`'s binding "
                                      "structure: not yet in a template")
                  s))
        (else
         (with-kids at (k-form (align fail 1 ps (car (sig-of '%app kernel)) s -1
                                      (node-path at)))))))))
;; A list whose head a `(macro σ made)` entry may bind, at `at`: pending, read by
;; its scope (`macros-scopes.fx`'s `aligned-heads`), a use of that macro by
;; its signature once its binder is found one, else an application (where a
;; definition is, unread until then, exporting nothing).
(define pending-form (->* (fails pvars int syn bool) unit)
  (lambda (fail ps at s defn)
    (let ((read (head-read s)) (n (syn-name (car (split s)))))
      (begin
        (pending! at defn)
        (cond ((not (null? read))
               (let* ((t (car (syntax-sig-read (car read)))) (made (extract t 2)))
                 (cond ((and (not defn) (= made 1))
                        (fail-at fail (string-append "`" n "` makes definitions, which are made "
                                                     "at the top level, not where an expression "
                                                     "is")
                                 s))
                       ((and (not defn) (= made 2))
                        (fail-at fail (string-append "`" n "` makes a description, not an "
                                                     "expression")
                                 s))
                       ((and defn (= made 2))
                        (not-definition fail s (string-append "them by a macro that makes "
                                                              "definitions, not a description's")))
                       ((and defn (= made 0))
                        (not-definition fail s (string-append "them by a macro that makes "
                                                              "definitions, not an expression's")))
                       (else (operands fail ps at (extract t 1) (nth (split s) 1))))))
              (defn (with-export at (bind-rib nil) at))
              (else (with-kids at (k-form (align fail 1 ps (car (sig-of '%app (kernel-sigs fail))) s
                                                 -1 (node-path at))))))))))
;; Whether nodes of `mode` are written, their binders and references found:
;; a template's, a program's.
(define writes? (->* (int) bool) (lambda (mode) (or (= mode 1) (= mode 3))))

;;; ------------------------------------------------------------ programs

;; A program's expression `s` at `at`, after expansion: a name referred to
;; (but the literals the parsers read as names), or a form.
(define program-expr (->* (fails pvars int syn) unit)
  (lambda (fail ps at s)
    (cond ((syn-symbol? s)
           (if (let ((n (syn-symbol s)))
                 (or (symbol=? n '|#t|) (symbol=? n '|#f|) (symbol=? n '|#u|)))
               #u
               (with-kids at (k-ref (syn-symbol s) #f 0))))
          ((syn-nil? s) (fail-at fail "`()` is not an expression" s))
          ((not (null? (split s))) (form fail ps at s #f))
          (else #u))))
;; A program's form at `at`: its binding structure, the kernel's or
;; `scope-forms`'; a reserved word at its head with none, an application,
;; as the checkers take it (`macros.rs`'s `Aligner::form`, `Mode::Program`).
(define program-form (->* (fails pvars int syn bool) unit)
  (lambda (fail ps at s defn)
    (let* ((parts (split s)) (hd (car parts))
           (n (if (syn-symbol? hd) (syn-symbol hd) (string->symbol "")))
           (kernel (kernel-sigs fail)) (sforms (scope-sigs fail))
           (defs (kernel-definitions fail)) (sdefs (scope-definitions fail)))
      (cond
        ((and (scoped-at? n at) (scoped-read! fail ps at s defn)) #u)
        ((and (macro? n) (= (makes n) 3))
         (fail-at fail (string-append "`" (symbol->string n) "` is a procedural macro, whose "
                                      "binding structure no signature says: not in a template")
                  s))
        (defn (defn-form fail ps at s 3))
        ((syn-keyword? hd)
         (with-kids at (k-form (align fail 3 ps (car (sig-of '%construct kernel)) s -1
                                      (node-path at)))))
        ((and (symbol=? n 'quasiquote) (= (len (proper-items s)) 2))
         (with-kids at (k-desc (unquoted fail ps (nth (proper-items s) 1)
                                         (path+ (path+ (node-path at) #f) #t) 1 nil))))
        ((and (symbol=? n 'with) (standard-with? s)) #u)
        ((and (macro? n) (makes-defns? n))
         (fail-at fail (string-append "`" (symbol->string n) "` makes definitions, which are made "
                                      "at the top level, not where an expression is")
                  s))
        ((and (macro? n) (makes-desc? n))
         (fail-at fail (string-append "`" (symbol->string n) "` makes a description, not an "
                                      "expression")
                  s))
        ((macro? n) (operands-as fail 3 ps at (extract (car (macro-of n (get defined))) 1)
                                 (nth parts 1)))
        ((not (null? (sig-of n sforms)))
         (operands-as fail 3 ps at (car (sig-of n sforms)) (nth parts 1)))
        ;; Of the kernel's, not one the expander writes, `%construct`; `%app`
        ;; where a kernel's word heads a list bound there.
        ((and (not (null? (sig-of n kernel))) (program-sig? n kernel))
         (operands-as fail 3 ps at (car (sig-of n kernel)) (nth parts 1)))
        (else (with-kids at (k-form (align fail 3 ps (car (sig-of '%app kernel)) s -1
                                            (node-path at)))))))))
;; A list a macro's name heads at `at`, where a program's form is read by
;; its scopes (`scoped-on`; `Aligner::form`): pending; an application if
;; read so, or a use whole where a form is expanded (done, #t); else a use
;; by its signature (#f).
(define scoped-read! (->* (fails pvars int syn bool) bool)
  (lambda (fail ps at s defn)
    (let ((app (begin (pending! at defn) (addr-in? (node-path at) (get scoped-apps)))))
      (cond ((not (null? (given-path (node-path at) (get scoped-given))))
             (begin (use-whole! at defn) #t))
            ((not (scoped-head? (syn-symbol (car (split s))))) #f)
            ((and app defn) (begin (not-definition fail s definitions-said) #t))
            ((or app (misfit? fail s defn)) (let ((app-sig (car (sig-of '%app (kernel-sigs fail)))))
                   (begin (with-kids at (k-form (align fail 3 ps app-sig s -1 (node-path at))))
                          #t)))
            ((whole-use? s) (begin (use-whole! at defn) #t))
            (else #f)))))
;; A macro's use at `at`, where a form is expanded: its parts aligned no
;; further; where a definition is, defining nothing the form's walk sees.
(define use-whole! (->* (int bool) unit)
  (lambda (at defn)
    (begin (with-kids at (k-other)) (if defn (with-export at (bind-rib nil) at) #u))))
;; The operands `rest` of the form at `at`, aligned with its signature, in
;; `mode`.
(define operands-as (->* (fails int pvars int sty syn) unit)
  (lambda (fail mode ps at sig rest)
    (with-kids at (k-form (align fail mode ps sig rest -1 (path+ (node-path at) #f))))))
;; The expressions a quasiquote's datum `s`, at `path`, unquotes at `depth`
;; 1, each aligned, onto `kids` (the last first, given back first first):
;; a nested `quasiquote` deepens, an `unquote` or `unquote-splicing`
;; shallows, as R7RS counts (`macros.rs`'s `unquoted`).
(define unquoted (->* (fails pvars syn addr int (listof int acyclic)) (listof int acyclic))
  (lambda (fail ps s path depth kids)
    (the (listof int acyclic) (reverse (unquoted-onto fail ps s path depth kids)))))
(define unquoted-onto (->* (fails pvars syn addr int (listof int acyclic)) (listof int acyclic))
  (lambda (fail ps s path depth kids)
    (tagcase s
      (lst (items d a b x)
        (let ((head (if (and (not (null? items)) (syn-symbol? (car items)))
                        (syn-name (car items))
                        ""))
              (inner (path+ (path+ path #f) #t)))
          (cond ((and (= (len items) 2) (= depth 1)
                      (or (string=? head "unquote") (string=? head "unquote-splicing")))
                 (cons (align fail 3 ps (s-expr) (nth items 1) -1 inner) kids))
                ((and (= (len items) 2) (or (string=? head "unquote") (string=? head
                                                                        "unquote-splicing")))
                 (unquoted-onto fail ps (nth items 1) inner (- depth 1) kids))
                ((and (= (len items) 2) (string=? head "quasiquote"))
                 (unquoted-onto fail ps (nth items 1) inner (+ depth 1) kids))
                (else (unquoted-items fail ps items path depth kids)))))
      (dotted (items tail d a b x)
        (unquoted-onto fail ps tail (falses path (len items)) depth
                       (unquoted-items fail ps items path depth kids)))
      (vec (items d a b x)
        (begin (if (any-unquotes? items) (set unplaced (symbols-onto items (get unplaced))) #u)
          kids))
      (else y kids))))
(define unquoted-items (->* (fails pvars syns-a addr int (listof int acyclic)) (listof int acyclic))
  (lambda (fail ps items path depth kids)
    (if (null? items)
        kids
        (unquoted-items fail ps (cdr items) (path+ path #f) depth
                        (unquoted-onto fail ps (car items) (path+ path #t) depth kids)))))
(define falses (->* (addr int) addr)
  (lambda (path k) (if (= k 0) path (falses (path+ path #f) (- k 1)))))
;; A definition's form `s` at `at`, a template's (`mode` 1) or a program's
;; (3): its binding structure, a macro's that makes definitions by its
;; signature (`macros.rs`'s `Aligner::form`).
(define defn-form (->* (fails pvars int syn int) unit)
  (lambda (fail ps at s mode)
    (let* ((parts (split s)) (hd (car parts)) (items (proper-items s)) (program (= mode 3))
           (n (if (and (syn-symbol? hd) (not (pvar? (syn-symbol hd) ps)))
                  (syn-symbol hd)
                  (string->symbol "")))
           (defs (kernel-definitions fail)) (sdefs (if program (scope-definitions fail) nil))
           (macro (macro? n)))
      (cond ((and program (symbol=? n 'module-parameters) (= (len items) 2))
             (operands-as fail 3 ps at (parameters-sig (nth items 1)) (nth parts 1)))
            ;; `(define-syntax name [σ] transformer)` an expansion makes
            ;; (`define-syntax-sig`), a `syntax-rules` one in a template.
            ((and (symbol=? n 'define-syntax) (proper? s) (or (= (len items) 3) (= (len items) 4)))
             (let* ((t (nth items (- (len items) 1))) (ts (proper-items t)))
               (if (and (not program)
                        (not (and (pair? ts) (syn-symbol? (car ts))
                                  (string=? (syn-name (car ts)) "syntax-rules"))))
                   (fail-at fail rules-procedural t)
                   (operands-as fail mode ps at (define-syntax-sig (= (len items) 4))
                                (nth parts 1)))))
            ((and (not program) (symbol=? n 'define-generative) (= (len items) 3))
             (fail-at fail (string-append "a template's `define-generative` names its "
                                          "conversions, `#:seal` and `#:unseal`") s))
            ((and macro (makes-defns? n))
             (operands-as fail mode ps at (extract (car (macro-of n (get defined))) 1)
                          (nth parts 1)))
            ((and macro (makes-desc? n))
             (not-definition fail s "them by a macro that makes definitions, not a description's"))
            (macro
             (not-definition fail s "them by a macro that makes definitions, not an expression's"))
            ((not (null? (sig-of n defs))) (operands-as fail mode ps at (car (sig-of n defs))
                                                        (nth parts 1)))
            ((not (null? (sig-of n sdefs))) (operands-as fail mode ps at (car (sig-of n sdefs))
                                                         (nth parts 1)))
            (else (not-definition fail s definitions-said))))))
(define definitions-said string
  (string-append "`define`, `define*`, `define-rec`, a `begin` of them, or a use of another "
                 "such"))
(define not-definition (->* (fails syn string) unit)
  (lambda (fail s what)
    (fail-at fail (string-append "`" (show-syn s) "` is not a definition: a macro that makes "
                                 "definitions makes " what)
             s)))
;; The operands `rest` of the form at `at`, aligned with its signature.
(define operands (->* (fails pvars int sty syn) unit)
  (lambda (fail ps at sig rest)
    (with-kids at (k-form (align fail 1 ps sig rest -1 (path+ (node-path at) #f))))))

;;; ------------------------------------------------------------ descriptions

;; Description `s`, which a template writes, at node `at`, aligned name by name (`macros.rs`'s
;; `Aligner::desc`): each name referred to in the description namespace, the top level's if the
;; template does not bind it; but a word of descriptions written as it is, a pattern variable
;; placed, and what `poly`, `dlambda`, `mu` and `dletrec` bind in scope in what follows. Labels, a
;; `restrict`'s names and an `io` effect's kind are written as they are; `(globals g …)`'s names and
;; `(select m n)`'s module are values.
(define desc (->* (fails pvars int syn) unit)
  (lambda (fail ps at s)
    (tagcase s
      (lst (items d a b x) (if (null? items) #u (desc-list fail ps at s items)))
      (dotted (items tail d a b x) (fail-at fail "a description is a list, not a dotted one" s))
      (else y
        (if (syn-symbol? s)
            (let ((n (syn-symbol s)))
              (with-kids at (cond ((pvar? n ps) (k-pvar n))
                                  ((desc-word? (syn-name s) #f) (k-other))
                                  (else (k-ref n #t 1)))))
            #u)))))
(define desc-list (->* (fails pvars int syn syns-a) unit)
  (lambda (fail ps at s items)
    (if (and (syn-symbol? (car items)) (not (pvar? (syn-symbol (car items)) ps))
             (macro? (syn-symbol (car items))))
        (desc-use fail ps at s (syn-symbol (car items)))
        (desc-items fail ps at s items))))
;; A macro's use where a description is: its operands aligned with its
;; signature, if it makes a description; where a form is expanded, whole,
;; as in `scoped-read!`.
(define desc-use (->* (fails pvars int syn symbol) unit)
  (lambda (fail ps at s n)
    (cond
      ((and (get scoped-on) (get scoped-whole) (makes-desc? n))
       (begin (pending! at #f) (use-whole! at #f)))
      ((makes-desc? n)
       (with-kids at (k-form (align fail 1 ps (extract (car (macro-of n (get defined))) 1)
                                    (nth (split s) 1) -1 (path+ (node-path at) #f)))))
      (else
       (fail-at fail (string-append "`" (symbol->string n) "` makes "
                                    (if (makes-defns? n) "definitions" "an expression")
                                    ", not a description")
                s)))))
(define desc-items (->* (fails pvars int syn syns-a) unit)
  (lambda (fail ps at s items)
    (let* ((kids (desc-kids at items)) (h (car items))
           (head (if (and (syn-symbol? h) (not (pvar? (syn-symbol h) ps))) (syn-name h) "")))
      (cond
        ;; A program's `poly` of several descriptions after its binders.
        ((and (or (string=? head "poly") (string=? head "dlambda")) (get program-walk)
              (> (len items) 3))
         (desc-each-scoped fail ps (cdr (cdr kids)) (cdr (cdr items))
                           (desc-binders fail ps (kid kids 1) (nth items 1))))
        ((or (string=? head "poly") (string=? head "dlambda"))
         (if (= (len items) 3)
             (desc-scoped fail ps (kid kids 2) (nth items 2)
                          (desc-binders fail ps (kid kids 1) (nth items 1)))
             (fail-at fail (string-append "`(" head " ((name kind) …) description)`") s)))
        ((string=? head "mu")
         (if (= (len items) 3)
             (desc-scoped fail ps (kid kids 2) (nth items 2)
                          (list (desc-binder fail ps (kid kids 1) (nth items 1))))
             (fail-at fail "`(mu name type)`" s)))
        ((string=? head "dletrec")
         (if (= (len items) 3)
             (desc-dletrec fail ps kids items)
             (fail-at fail "`(dletrec ((name description) …) description)`" s)))
        ((or (string=? head "productof") (string=? head "sumof"))
         (desc-fields fail ps (cdr kids) (cdr items)))
        ((and (string=? head "restrict") (>= (len items) 2))
         (desc fail ps (kid kids 1) (nth items 1)))
        ((string=? head "io") #u)
        ;; Values: a global's name, written as it is, since no local can
        ;; shadow it; a module's, the top level's.
        ((string=? head "globals") (desc-values fail ps (cdr kids) 2))
        ((string=? head "select")
         (if (null? (cdr kids)) #u (select-path fail ps (kid kids 1) (nth items 1))))
        ;; A file's module type, given descriptions and module values, which
        ;; a name alone does not tell apart: the checker decides by what
        ;; binds it, so a program's walk leaves the names unplaced.
        ((and (get program-walk)
              (or (string=? head "load-moduleof") (string=? head "load-input-moduleof")))
         (set unplaced (symbols-onto (cdr (cdr items)) (get unplaced))))
        ((string=? head "moduleof")
         (desc-members fail ps (cdr kids) (cdr items) nil (not (get program-walk))))
        ((or (string=? head "subr") (string=? head "->") (string=? head "->*"))
         (desc-subr fail ps s items kids))
        ((and (not (string=? head "")) (desc-word? head #t))
         (desc-each fail ps (cdr kids) (cdr items)))
        ;; A description function applied, its name the head.
        (else (desc-each fail ps kids items))))))
(define desc-each (->* (fails pvars (listof int acyclic) syns-a) unit)
  (lambda (fail ps ks xs)
    (if (or (null? xs) (null? ks))
        #u
        (begin (desc fail ps (car ks) (car xs)) (desc-each fail ps (cdr ks) (cdr xs))))))
;; A node for each of `items`, the parts of the list at node `at`, at their
;; paths in it: `at`'s kids.
(define desc-kids (->* (int syns-a) (listof int acyclic))
  (lambda (at items)
    ;; `p ...` last: `p` repeated, the `...` no part of its own.
    (let* ((n (len items)) (again (and (>= n 2) (ellipsis? (nth items (- n 1)))))
           (kids (desc-kids-from (if again (the syns-a (reverse (cdr (reverse items)))) items)
                                 (node-path at) nil)))
      (begin
        (if (and again (not (null? kids)))
            (repeated! (car (the (listof int acyclic) (reverse kids))))
            #u)
        (with-kids at (k-desc kids))
        kids))))
(define desc-kids-from (->* (syns-a addr (listof int acyclic)) (listof int acyclic))
  (lambda (items path out)
    (if (null? items)
        (the (listof int acyclic) (reverse out))
        (let ((k (node-new (car items) (path+ path #t) (s-type))))
          (desc-kids-from (cdr items) (path+ path #f) (cons k out))))))
;; Description `s` at node `at`, in the scope of `as`.
(define desc-scoped (->* (fails pvars int syn atms) unit)
  (lambda (fail ps at s as) (begin (with-import at (bind-direct as) at) (desc fail ps at s))))
;; A description's binder `n`, at node `at`: a pattern variable (a `dvar`
;; the use gives), or a name the template binds; what it binds.
(define desc-binder (->* (fails pvars int syn) atm)
  (lambda (fail ps at n) (begin (with-core at (s-dvar)) (name-binder fail ps at n #t))))
;; A value's binder `n` a description writes (a procedure type's parameter
;; named, its result's name), at node `at`: a pattern variable (a `bvar` the
;; use gives), or a name the template binds; what it binds.
(define value-binder (->* (fails pvars int syn) atm)
  (lambda (fail ps at n) (begin (with-core at (s-bvar)) (name-binder fail ps at n #f))))
;; Binder `n` at node `at`, a description's if `d`, else a value's.
(define name-binder (->* (fails pvars int syn bool) atm)
  (lambda (fail ps at n d)
    (begin
      (cond ((and (syn-symbol? n) (pvar? (syn-symbol n) ps))
             (begin (with-kids at (k-pvar (syn-symbol n))) (atm-var (syn-symbol n) d 0)))
            ((and (syn-symbol? n)
                  (or (get program-walk)
                      (and (not (reserved-syn? n)) (not (desc-word? (syn-name n) #f)))))
             (begin (with-kids at (k-binder (syn-symbol n) d)) (atm-lit at d)))
            (else (begin (fail-at fail (string-append "`" (show-syn n) "` is not a name that may "
                                                      "be bound")
                                  n)
                         (atm-lit at d)))))))
;; `((name kind) …)` at node `at`, a binder's place or `distinct` third if
;; any, each in the scope of those before it: what they bind.
(define desc-binders (->* (fails pvars int syn) atms)
  (lambda (fail ps at bs)
    (let ((entries (proper-items bs)))
      (desc-binders-from fail ps (desc-kids at entries) entries nil))))
(define desc-binders-from (->* (fails pvars (listof int acyclic) syns-a atms) atms)
  (lambda (fail ps ks es out)
    (if (or (null? es) (null? ks))
        out
        (let* ((all (proper-items (car es)))
               ;; `(t type #:show "text")` (§359): its text binds nothing.
               (parts (if (and (= (len all) 4) (syn-keyword? (nth all 2)))
                          (the syns-a (list (car all) (nth all 1)))
                          all))
               (n (len parts)))
          (if (or (= n 2) (= n 3))
              (let* ((p (desc-kids (car ks) parts))
                     (a (desc-binder fail ps (car p) (car parts))))
                (begin
                  (if (= n 3) (desc-scoped fail ps (kid p 2) (nth parts 2) out) #u)
                  (desc-binders-from fail ps (cdr ks) (cdr es) (append out (the atms (list a))))))
              (begin (fail-at fail "a binder is `(name kind)`" (car es)) out))))))
;; `(dletrec ((name description) …) body)`'s parts: each name in scope in
;; each description and the body.
(define-type dparts (listof (tupleof atm int syn) acyclic))
(define desc-dletrec (->* (fails pvars (listof int acyclic) syns-a) unit)
  (lambda (fail ps kids items)
    (let* ((entries (proper-items (nth items 1)))
           (parts (dletrec-parts fail ps (desc-kids (kid kids 1) entries) entries))
           (as (dparts-atms parts)))
      (begin (dparts-each fail ps parts as) (desc-scoped fail ps (kid kids 2) (nth items 2) as)))))
(define dletrec-parts (->* (fails pvars (listof int acyclic) syns-a) dparts)
  (lambda (fail ps ks es)
    (if (or (null? es) (null? ks))
        nil
        (let ((parts (proper-items (car es))))
          (if (= (len parts) 2)
              (let* ((p (desc-kids (car ks) parts)) (a (desc-binder fail ps (car p) (car parts))))
                (cons (tuple a (kid p 1) (nth parts 1)) (dletrec-parts fail ps (cdr ks) (cdr es))))
              (begin (fail-at fail "`(name description)`" (car es)) (the dparts nil)))))))
(define dparts-atms (->* (dparts) atms)
  (lambda (ds) (if (null? ds) nil (cons (extract (car ds) 1) (dparts-atms (cdr ds))))))
(define dparts-each (->* (fails pvars dparts atms) unit)
  (lambda (fail ps ds as)
    (if (null? ds)
        #u
        (begin (desc-scoped fail ps (extract (car ds) 2) (extract (car ds) 3) as)
               (dparts-each fail ps (cdr ds) as)))))
;; `(label type)`s at nodes `ks`.
(define desc-fields (->* (fails pvars (listof int acyclic) syns-a) unit)
  (lambda (fail ps ks fs)
    (if (or (null? fs) (null? ks))
        #u
        (let ((parts (proper-items (car fs))))
          (if (= (len parts) 2)
              (let ((p (desc-kids (car ks) parts)))
                (begin
                  ;; A label a use gives, placed.
                  (if (and (syn-symbol? (car parts)) (pvar? (syn-symbol (car parts)) ps))
                      (begin (with-core (car p) (s-label))
                             (with-kids (car p) (k-pvar (syn-symbol (car parts)))))
                      #u)
                  (desc fail ps (kid p 1) (nth parts 1))
                  (desc-fields fail ps (cdr ks) (cdr fs))))
              ;; A program's flat sum's tag type, `(sumof u8 …)`.
              (if (get program-walk)
                  (begin (desc fail ps (car ks) (car fs)) (desc-fields fail ps (cdr ks) (cdr fs)))
                  (fail-at fail "`(label type)`" (car fs))))))))
;; Descriptions `xs` at nodes `ks`, each in the scope of `as`.
(define desc-each-scoped (->* (fails pvars (listof int acyclic) syns-a atms) unit)
  (lambda (fail ps ks xs as)
    (if (or (null? xs) (null? ks))
        #u
        (begin (desc-scoped fail ps (car ks) (car xs) as)
               (desc-each-scoped fail ps (cdr ks) (cdr xs) as)))))
;; A `moduleof`'s members `ms` at nodes `ks`: each's type in the scope of
;; `as`, the abstract and transparent types before it, a value's name a
;; label; an `abs`'s or `desc`'s label written as a keyword apart from its
;; binder after it, `(abs #:t u type)`, as a `template`'s are, or a name a
;; use gives (`macros.rs`'s, `typed-macros.md`).
(define desc-members (->* (fails pvars (listof int acyclic) syns-a atms bool) unit)
  (lambda (fail ps ks ms as template)
    (if (or (null? ms) (null? ks))
        #u
        (let* ((parts (proper-items (car ms)))
               (word (if (and (not (null? parts)) (syn-symbol? (car parts)))
                         (syn-name (car parts)) "")))
          (if (< (len parts) 2)
              (begin (desc fail ps (car ks) (car ms))
                     (desc-members fail ps (cdr ks) (cdr ms) as template))
              (let* ((p (desc-kids (car ks) parts)) (n (nth parts 1))
                     (binds (or (string=? word "abs") (string=? word "desc")))
                     (kw (syn-keyword? n))
                     (apart (and binds kw (= (len parts) 4) (syn-symbol? (nth parts 2))))
                     (given (and (syn-symbol? n) (pvar? (syn-symbol n) ps))))
                (begin
                  (cond ((or (not template) kw given) #u)
                        ((not (syn-symbol? n))
                         (fail-at fail "a list of names in a template's `moduleof`: not yet" n))
                        (binds (fail-at fail (string-append "a template's `abs` or `desc` writes "
                                                            "its label as a keyword, its binder "
                                                            "after it: `(abs #:t t type)`")
                                        n))
                        (else (fail-at fail (string-append "a template's `val` writes its label "
                                                           "as a keyword: `(val #:x type)`")
                                       n)))
                  ;; A value's label a use gives, placed.
                  (if (and given (not binds))
                      (begin (with-core (kid p 1) (s-label))
                             (with-kids (kid p 1) (k-pvar (syn-symbol n))))
                      #u)
                  ;; An `abs`'s last part is a kind, of words alone.
                  (if (string=? word "abs") #u
                      (desc-each-scoped fail ps (if apart (cdr (cdr (cdr p))) (cdr (cdr p)))
                                        (if apart (cdr (cdr (cdr parts))) (cdr (cdr parts))) as))
                  (desc-members fail ps (cdr ks) (cdr ms)
                                (cond (apart (append as (the atms (list (desc-binder fail ps
                                                                          (kid p 2)
                                                                          (nth parts 2))))))
                                      ((and binds (syn-symbol? n))
                                       (append as (the atms (list (desc-binder fail ps (kid p 1)
                                                                                n)))))
                                      (else as))
                                template))))))))
;; A procedure type, `(subr …)`, `(-> …)` or `(->* …)`, its parts `items` at nodes `kids`
;; (`macros.rs`'s `desc_subr`): each parameter named, `(x : T)`, a value's binder in scope in the
;; types after it, the result and the specification's clauses, and a repeated one's in its own type
;; only as the repetitions before it bound it, which a name cannot say; `(ensures r Q)`'s `r` in
;; scope in `Q`. A `(bool …)` result's propositions are written as they are.
(define desc-subr (->* (fails pvars syn syns-a (listof int acyclic)) unit)
  (lambda (fail ps s items kids)
    (let ((plain (- (len items) (clauses-at-end (reverse items)))))
      (if (or (< plain 3) (not (= (len-kids kids) (len items))))
          (fail-at fail (string-append "`(subr effect (param …) result)` or `(-> (param …) "
                                       "result)`, then a specification's clauses")
                   s)
          (desc-subr-parts fail ps kids items 0 (- plain 2) nil)))))
(define spec-clause? (->* (syn) bool)
  (lambda (c)
    (let ((parts (proper-items c)))
      (and (not (null? parts)) (syn-symbol? (car parts))
           (or (string=? (syn-name (car parts)) "requires")
               (string=? (syn-name (car parts)) "ensures"))))))
(define clauses-at-end (->* (syns-a) int)
  (lambda (rs)
    (if (and (not (null? rs)) (spec-clause? (car rs))) (+ 1 (clauses-at-end (cdr rs))) 0)))
;; The `i`th part on, the parameters the `pi`th; `as`, what the parameters
;; before bind.
(define desc-subr-parts (->* (fails pvars (listof int acyclic) syns-a int int atms) unit)
  (lambda (fail ps ks xs i pi as)
    (cond ((or (null? ks) (null? xs)) #u)
          ((= i pi)
           (desc-subr-parts fail ps (cdr ks) (cdr xs) (+ i 1) pi
                            (desc-params fail ps (car ks) (car xs))))
          (else
           (begin
             (cond ((= i 0) #u)
                   ((< i pi) (desc fail ps (car ks) (car xs)))
                   ((= i (+ pi 1)) (desc-result fail ps (car ks) (car xs) as))
                   (else (desc-clause fail ps (car ks) (car xs) as)))
             (desc-subr-parts fail ps (cdr ks) (cdr xs) (+ i 1) pi as))))))
(define desc-params (->* (fails pvars int syn) atms)
  (lambda (fail ps at s)
    (cond ((syn-nil? s) nil)
          ((null? (proper-items s))
           (begin (fail-at fail "a procedure type's parameters are a list" s) nil))
          (else (desc-params-from fail ps (desc-kids at (proper-items s)) (proper-items s) nil)))))
(define desc-params-from (->* (fails pvars (listof int acyclic) syns-a atms) atms)
  (lambda (fail ps ks xs as)
    (if (or (null? ks) (null? xs))
        as
        (let ((parts (proper-items (car xs))))
          (if (and (= (len parts) 3) (syn-symbol? (nth parts 1))
                   (string=? (syn-name (nth parts 1)) ":"))
              (let* ((q (desc-kids (car ks) parts)) (a (value-binder fail ps (car q) (car parts))))
                (begin
                  (with-import (kid q 2) (bind-direct as) (kid q 2))
                  (if (repeated? (car ks))
                      (with-import (kid q 2) (bind-earlier (list a)) (kid q 2))
                      #u)
                  (desc fail ps (kid q 2) (nth parts 2))
                  (desc-params-from fail ps (cdr ks) (cdr xs) (append as (the atms (list a))))))
              (begin (desc-scoped fail ps (car ks) (car xs) as)
                     (desc-params-from fail ps (cdr ks) (cdr xs) as)))))))
(define desc-result (->* (fails pvars int syn atms) unit)
  (lambda (fail ps at r as)
    (let ((parts (proper-items r)))
      (if (and (not (null? parts)) (syn-symbol? (car parts))
               (string=? (syn-name (car parts)) "bool")
               (not (pvar? (syn-symbol (car parts)) ps)))
          (let ((inside (pvar-inside r ps)))
            (if (null? inside)
                #u
                (fail-at fail (string-append "pattern variable `" (symbol->string (car inside))
                                             "` in a `(bool …)` result's propositions: not yet")
                         r)))
          (desc-scoped fail ps at r as)))))
(define desc-clause (->* (fails pvars int syn atms) unit)
  (lambda (fail ps at c as)
    (let* ((parts (proper-items c)) (q (desc-kids at parts)) (head (syn-name (car parts))))
      (cond ((and (string=? head "requires") (= (len-kids q) 2))
             (begin (with-import (kid q 1) (bind-direct as) (kid q 1))
                    (spec fail ps (kid q 1) (nth parts 1))))
            ((and (string=? head "ensures") (= (len-kids q) 3))
             (let ((a (value-binder fail ps (kid q 1) (nth parts 1))))
               (begin (with-import (kid q 2) (bind-direct (append as (the atms (list a))))
                                   (kid q 2))
                      (spec fail ps (kid q 2) (nth parts 2)))))
            (else (fail-at fail (string-append "a specification is `(requires proposition)`, "
                                               "then `(ensures name proposition)`")
                           c))))))
;; A specification's proposition or integer `s`, at node `at`
;; (`macros.rs`'s `spec`): each name a value's, a parameter's or the
;; result's, else the top level's (which the checkers refuse there); a
;; call's head a global procedure's, written as it is, as a `(globals …)`'s
;; names are; the logic's words, numbers, `#t` and `#f` as they are.
(define spec (->* (fails pvars int syn) unit)
  (lambda (fail ps at s)
    (tagcase s
      (lst (items d a b x)
        (if (null? items)
            #u
            (let ((kids (desc-kids at items)) (h (car items)))
              (begin
                (cond ((and (syn-symbol? h) (not (pvar? (syn-symbol h) ps))
                            (logic-word? (syn-name h)))
                       #u)
                      ((syn-symbol? h) (desc-values fail ps (list (car kids)) 2))
                      (else (fail-at fail "a specification's proposition or integer" s)))
                (spec-each fail ps (cdr kids) (cdr items))))))
      (dotted (items tail d a b x)
        (fail-at fail "a specification's proposition is a list, not a dotted one" s))
      (else y (if (syn-symbol? s) (desc-values fail ps (list at) 1) #u)))))
(define spec-each (->* (fails pvars (listof int acyclic) syns-a) unit)
  (lambda (fail ps ks xs)
    (if (or (null? ks) (null? xs))
        #u
        (begin (spec fail ps (car ks) (car xs)) (spec-each fail ps (cdr ks) (cdr xs))))))
;; Names of values at nodes `ks`, each the top level's if free (`free` 1)
;; or as written (2), or a pattern variable placed.
(define desc-values (->* (fails pvars (listof int acyclic) int) unit)
  (lambda (fail ps ks free)
    (if (null? ks)
        #u
        (let ((s (node-syn (car ks))))
          (if (syn-symbol? s)
              (begin
                (with-core (car ks) (s-id))
                (with-kids (car ks) (if (pvar? (syn-symbol s) ps)
                                        (k-pvar (syn-symbol s))
                                        (k-ref (syn-symbol s) #f free)))
                (desc-values fail ps (cdr ks) free))
              (fail-at fail "a name" s))))))
;; A `select`'s module at node `at`: a name, as `desc-values` reads one, or a
;; path to a module, `(with m x)`, its base `m` read as a `select`'s module
;; is and `x` the label of a value of it (`macros.rs`'s `select_path`).
(define select-path (->* (fails pvars int syn) unit)
  (lambda (fail ps at s)
    (if (syn-symbol? s)
        (desc-values fail ps (list at) 1)
        (let ((items (proper-items s)))
          (if (and (= (len items) 3) (syn-symbol? (car items)) (syn-symbol? (nth items 2))
                   (let ((h (syn-name (car items))))
                     (or (string=? h "with") (string=? h "#%fx::with"))))
              (select-path fail ps (kid (desc-kids at items) 1) (nth items 1))
              (fail-at fail "a module's name, or a path to one, `(with module name)`" s))))))
;; The binders of the `poly`s at the top of the description at node `at`,
;; outermost first (`Checker::bind_signature`'s).
(define poly-binders (->* (int pvars) atms)
  (lambda (at ps)
    (let ((items (proper-items (node-syn at))))
      (tagcase (node-kids at)
        (k-desc (kids)
          (if (and (= (len items) 3) (syn-symbol? (car items))
                   (string=? (syn-name (car items)) "poly")
                   (not (pvar? (syn-symbol (car items)) ps)))
              (append (entry-binders (tagcase (node-kids (kid kids 1))
                                       (k-desc (es) es)
                                       (else y (the (listof int acyclic) nil))))
                      (poly-binders (kid kids 2) ps))
              (the atms nil)))
        (else y (the atms nil))))))
(define entry-binders (->* ((listof int acyclic)) atms)
  (lambda (es)
    (if (null? es)
        nil
        (let ((rest (entry-binders (cdr es))))
          (tagcase (node-kids (car es))
            (k-desc (parts)
              (tagcase (node-kids (car parts))
                (k-pvar (n) (cons (atm-var n #t 0) rest))
                (k-binder (n d) (cons (atm-lit (car parts) #t) rest))
                (else y rest)))
            (else y rest))))))
